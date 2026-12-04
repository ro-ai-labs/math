#!/usr/bin/env python3
"""Five-point finite-field constraints with complete projective addition.

The Dickson circuit remains symbolic. cvc5-gpl supplies actual prime-field
reasoning; returned points are independently checked in the elliptic group.
This is an experimental solver, with explicit timeout outcomes.
"""
import argparse
import itertools
import json
import multiprocessing as mp
from pathlib import Path
import random
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
LOCAL_GPL = Path(__file__).resolve().parent / "vendor_gpl"
if LOCAL_GPL.exists():
    sys.path.insert(0, str(LOCAL_GPL))
import cvc5
from cvc5.pythonic import FiniteFieldElem, FiniteFieldSort, FiniteFieldVal, SolverFor, Or, And, sat, unsat
from secp256k1_mapping_lab import Curve
from new_research.orbit_relation_experiment import verify_add, verify_relation
from four_point_research.torus.torus_parameter_check import dickson_pair, torus_element, trace


def complete_add(left, right, multiply):
    """RCB complete projective addition specialized to a=0, b=7.

    Coordinates are x=X/Z, y=Y/Z. Source: EFD add-2015-rcb /
    Renes-Costello-Batina, Complete addition formulas for prime order curves.
    """
    x, y, z = left
    u, v, w = right
    xx, yy, zz = multiply(x, u), multiply(y, v), multiply(z, w)
    xy = multiply(x + y, u + v) - xx - yy
    xz = multiply(x + z, u + w) - xx - zz
    yz = multiply(y + z, v + w) - yy - zz
    minus, plus = yy - 21 * zz, yy + 21 * zz
    three_xx, twentyone_xz = 3 * xx, 21 * xz
    return (
        multiply(xy, minus) - multiply(yz, twentyone_xz),
        multiply(minus, plus) + multiply(three_xx, twentyone_xz),
        multiply(yz, plus) + multiply(xy, three_xx),
    )


def arithmetic_control():
    p = 211
    curve = Curve(p)
    points = [None] + curve.affine_points()
    checked = 0
    for i, left in enumerate(points):
        scale_l = 1 + i % (p - 1)
        lp = (0, scale_l, 0) if left is None else (
            left[0] * scale_l % p, left[1] * scale_l % p, scale_l)
        for j, right in enumerate(points):
            scale_r = 1 + j % (p - 1)
            rp = (0, scale_r, 0) if right is None else (
                right[0] * scale_r % p, right[1] * scale_r % p, scale_r)
            out = tuple(v % p for v in complete_add(lp, rp, lambda a, b: a * b % p))
            assert out != (0, 0, 0)
            if out[2] == 0:
                assert out[0] == 0 and out[1] != 0
                affine = None
            else:
                inverse = pow(out[2], -1, p)
                affine = out[0] * inverse % p, out[1] * inverse % p
            assert affine == verify_add(left, right, p)
            checked += 1
    return {"p": p, "group_order": len(points), "scaled_projective_pairs": checked,
            "errors": 0}


class ConstraintBuilder:
    def __init__(self, p, backend, timeout_ms):
        self.p = p
        self.field = FiniteFieldSort(p)
        self.solver = SolverFor("QF_FF")
        self.solver.set("produce-models", True)
        self.solver.set("tlimit-per", timeout_ms)
        if backend != "default":
            self.solver.set("ff-solver", backend)
        self.variables = 0
        self.equations = 0
        self.products = 0

    def var(self, label="v"):
        value = FiniteFieldElem(f"{label}_{self.variables}", self.field)
        self.variables += 1
        return value

    def val(self, integer):
        return FiniteFieldVal(integer % self.p, self.field)

    def assert_equal(self, left, right):
        self.solver.add(left == right)
        self.equations += 1

    def mul(self, left, right):
        value = self.var("mul")
        self.assert_equal(value, left * right)
        self.products += 1
        return value

    def nonzero(self, value):
        inverse = self.var("inverse")
        self.assert_equal(value * inverse, self.val(1))

    def dickson(self, x, d):
        a, b = self.val(2), x
        for bit in bin(d)[2:]:
            product = self.mul(a, b) - x
            if bit == "0":
                a, b = self.mul(a, a) - 2, product
            else:
                a, b = product, self.mul(b, b) - 2
        return a

    def point(self, d, constants, xs, encoding, allowed_points=None):
        x, y = self.var("x"), self.var("y")
        x_squared = self.mul(x, x)
        self.assert_equal(y * y, x * x_squared + 7)
        if encoding == "explicit_coordinates":
            self.solver.add(Or(*[x == self.val(v) for v in xs]))
        elif encoding == "explicit_points":
            self.solver.add(Or(*[And(x == self.val(px), y == self.val(py))
                                 for px, py in allowed_points]))
        elif encoding == "binary_circuit":
            value = self.dickson(x, d)
            factors = [value - self.val(c) for c in constants]
            while len(factors) > 1:
                factors = [self.mul(factors[i], factors[i + 1])
                           if i + 1 < len(factors) else factors[i]
                           for i in range(0, len(factors), 2)]
            self.assert_equal(factors[0], self.val(0))
        else:
            raise ValueError(encoding)
        return x, y, self.val(1)


def solve_worker(conn, spec, target, encoding, backend, timeout):
    try:
        started = perf_counter()
        builder = ConstraintBuilder(spec["p"], backend, max(1, int(timeout * 1000)))
        points = [builder.point(spec["d"], spec["constants"],
                                spec["valid_x"], encoding, spec["points"]) for _ in range(5)]
        if "fixed_witness_control" in spec:
            for symbolic, concrete in zip(points, spec["fixed_witness_control"]):
                builder.assert_equal(symbolic[0], builder.val(concrete[0]))
                builder.assert_equal(symbolic[1], builder.val(concrete[1]))
        left = complete_add(points[0], points[1], builder.mul)
        right = complete_add(points[2], points[3], builder.mul)
        four = complete_add(left, right, builder.mul)
        total = complete_add(four, points[4], builder.mul)
        if target is None:
            builder.assert_equal(total[0], builder.val(0))
            builder.assert_equal(total[2], builder.val(0))
            builder.nonzero(total[1])
        else:
            builder.assert_equal(total[0], target[0] * total[2])
            builder.assert_equal(total[1], target[1] * total[2])
            builder.nonzero(total[2])
        built = perf_counter()
        status = builder.solver.check()
        checked = perf_counter()
        result = {"status": str(status), "encoding": encoding, "backend": backend,
                  "variables": builder.variables, "equations": builder.equations,
                  "named_products": builder.products,
                  "build_seconds": built - started,
                  "solve_seconds": checked - built,
                  "total_seconds": checked - started}
        result["fixed_witness_control"] = "fixed_witness_control" in spec
        if status == sat:
            model = builder.solver.model()
            witness = [(model[x].as_long() % spec["p"], model[y].as_long() % spec["p"])
                       for x, y, z in points]
            assert all(tuple(P) in {tuple(Q) for Q in spec["points"]} for P in witness)
            assert verify_relation(witness, target, spec["p"])
            result["witness"] = witness
            result["witness_verified"] = True
        conn.send(result)
    except Exception as error:
        conn.send({"status": "error", "error": repr(error)})
    finally:
        conn.close()


def solve(spec, target, encoding="binary_circuit", backend="default", timeout=5.0):
    # External cap also covers native operations which do not promptly inspect
    # the solver's internal time limit. A timeout is not an unsat result.
    read, write = mp.Pipe(duplex=False)
    process = mp.Process(target=solve_worker,
                         args=(write, spec, target, encoding, backend, timeout))
    start = perf_counter()
    process.start()
    write.close()
    process.join(timeout + 0.5)
    if process.is_alive():
        process.terminate()
        process.join()
        out = {"status": "timeout", "timeout_seconds": timeout,
               "external_cap_seconds": timeout + 0.5}
    elif read.poll():
        out = read.recv()
    else:
        out = {"status": "worker_exit", "exitcode": process.exitcode}
    read.close()
    return {**out, "wall_seconds": perf_counter() - start,
            "encoding": encoding, "backend": backend, "target": target}


def tiny_spec(p=211, d=4, parameters=(2,)):
    constants = sorted({dickson_pair(trace(torus_element(s, p), p), d, p)[0]
                        for s in parameters})
    assert all(c not in (2, p - 2) for c in constants)
    curve = Curve(p)
    points = [P for P in curve.affine_points() if dickson_pair(P[0], d, p)[0] in constants]
    return {"p": p, "d": d, "constants": constants, "points": points,
            "valid_x": sorted({P[0] for P in points})}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=float, default=5.0)
    parser.add_argument("--output", default="smt_five_sum_results.json")
    args = parser.parse_args()
    result = {"cvc5_version": cvc5.__version__,
              "backend_distribution": "cvc5-gpl with CoCoA",
              "arithmetic_control": arithmetic_control(), "cases": []}
    spec = tiny_spec()
    reachable = {}
    for witness in itertools.combinations_with_replacement(spec["points"], 5):
        total = None
        for P in witness:
            total = verify_add(total, P, spec["p"])
        reachable.setdefault(total, witness)
    curve = Curve(spec["p"])
    rng = random.Random(2026120411)
    positive = rng.choice(sorted(R for R in reachable if R is not None))
    negative = rng.choice([P for P in curve.affine_points() if P not in reachable])
    for target, label in ((positive, "uniform_positive"), (negative, "uniform_negative")):
        for encoding in ("binary_circuit", "explicit_coordinates"):
            for backend in ("default", "split"):
                row = solve(spec, target, encoding, backend, args.timeout)
                if row["status"] in ("sat", "unsat"):
                    assert (row["status"] == "sat") == (target in reachable)
                result["cases"].append({"spec": spec, "target_label": label,
                                        "ground_truth_exists": target in reachable, **row})
                path = Path(__file__).with_name(args.output)
                path.write_text(json.dumps(result, indent=2) + "\n")
                print(json.dumps({k: v for k, v in row.items() if k != "witness"}), flush=True)


if __name__ == "__main__":
    main()
