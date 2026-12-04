#!/usr/bin/env python3
"""Native finite-field backend for the four-parameter conic equations.

This solves point-decomposition systems, not private-scalar recovery. It reads
portable equations generated independently by zero_fixed_conic.py. No witness
parameters or selected endpoint values are supplied to the solver. Targets
labelled selected_positive are positive controls, not unbiased measurements.
"""
import argparse
import json
import multiprocessing as mp
from pathlib import Path
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
GPL = ROOT / "five_point_research" / "vendor_gpl"
if GPL.exists():
    sys.path.insert(0, str(GPL))
import cvc5
from cvc5.pythonic import FiniteFieldElem, FiniteFieldSort, FiniteFieldVal, SolverFor, sat
from new_research.orbit_relation_experiment import verify_relation


def evaluate(poly, values, p):
    answer = 0
    for term in poly:
        value = term["coefficient"]
        for x, exponent in zip(values, term["exponents"]):
            value = value * pow(x, exponent, p) % p
        answer = (answer + value) % p
    return answer


def eval_x(coefficients, x, p):
    answer = 0
    for coefficient in reversed(coefficients):
        answer = (answer * x + coefficient) % p
    return answer


def extract_witness(system, parameters):
    p = system["p"]
    assert all(evaluate(f, parameters, p) == 0 for f in system["equations"])
    aa = [evaluate(f, parameters, p) for f in system["a_coefficients"]]
    cc = [evaluate(f, parameters, p) for f in system["quintic_coefficients"]]
    assert cc[-1] == 1
    roots = [x for x in system["x_values"] if eval_x(cc, x, p) == 0]
    assert len(roots) == 5
    s, t = parameters[2:]
    points = []
    for x in roots:
        denominator = (s * x + t) % p
        assert denominator
        y = -eval_x(aa, x, p) * pow(denominator, -1, p) % p
        assert (y * y - x * x * x - 7) % p == 0
        points.append((x, y))
    assert verify_relation(points, tuple(system["target"]), p)
    return points, cc


def worker(connection, system, backend, timeout):
    try:
        started = perf_counter()
        p = system["p"]
        field = FiniteFieldSort(p)
        variables = [FiniteFieldElem(name, field) for name in system["variables"]]
        value = lambda k: FiniteFieldVal(k % p, field)
        solver = SolverFor("QF_FF")
        solver.set("produce-models", True)
        solver.set("tlimit-per", max(1, int(timeout * 1000)))
        if backend != "default":
            solver.set("ff-solver", backend)
        for polynomial in system["equations"]:
            expression = value(0)
            for term in polynomial:
                product = value(term["coefficient"])
                for variable, exponent in zip(variables, term["exponents"]):
                    for _ in range(exponent):
                        product = product * variable
                expression = expression + product
            solver.add(expression == value(0))
        built = perf_counter()
        status = solver.check()
        solved = perf_counter()
        result = {"status": str(status), "variables": len(variables),
                  "equations": len(system["equations"]),
                  "input_total_degree": system["input_total_degree"],
                  "formation_included": False, "witness_hints": False,
                  "build_seconds": built - started,
                  "solve_seconds": solved - built}
        if status == sat:
            model = solver.model()
            parameters = [model[variable].as_long() % p for variable in variables]
            points, coefficients = extract_witness(system, parameters)
            result.update(parameters=parameters, witness=points,
                          quintic_coefficients=coefficients, witness_verified=True)
        result["extraction_verification_seconds"] = perf_counter() - solved
        result["total_seconds"] = perf_counter() - started
        connection.send(result)
    except Exception as error:
        connection.send({"status": "error", "error": repr(error)})
    finally:
        connection.close()


def solve(system, backend="default", timeout=3.0):
    read, write = mp.Pipe(duplex=False)
    process = mp.Process(target=worker, args=(write, system, backend, timeout))
    started = perf_counter()
    process.start()
    write.close()
    process.join(timeout + 0.5)
    if process.is_alive():
        process.terminate()
        process.join()
        result = {"status": "timeout", "timeout_seconds": timeout,
                  "external_cap_seconds": timeout + 0.5}
    elif read.poll():
        result = read.recv()
    else:
        result = {"status": "worker_exit", "exitcode": process.exitcode}
    read.close()
    return {**result, "backend": backend, "wall_seconds": perf_counter() - started}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=float, default=3.0)
    parser.add_argument("--input", type=Path, default=ROOT / "five_point_research/divisor/zero_fixed_systems.json")
    parser.add_argument("--output", type=Path, default=ROOT / "five_point_research/native_conic_results.json")
    args = parser.parse_args()
    records = json.loads(args.input.read_text())
    results = {"cvc5_version": cvc5.__version__, "distribution": "cvc5-gpl",
               "method": "four-parameter global conic, expanded toy equations",
               "primary_domain": "finite target outside base x coordinates; five distinct summand x coordinates",
               "equation_formation": "previously generated independent SymPy systems, excluded from native timing",
               "target_selection": "unchanged targets in the input artifact; uniform cases and selected-positive controls remain separately labelled",
               "scalar_extraction": "not attempted", "cases": []}
    for record in records:
        system = record["system"]
        for backend in ("default", "split"):
            outcome = solve(system, backend, args.timeout)
            row = {"label": record["label"], "kind": record["kind"],
                   "p": system["p"], "target": system["target"],
                   "base_x_count": len(system["x_values"]), **outcome}
            for key in ("index", "formation_seconds", "encoding_seconds",
                        "expected_primary_status", "expected_complete_success",
                        "baseline", "baseline_setup_seconds"):
                if key in record:
                    row[key] = record[key]
            if "expected_primary_status" in record and row["status"] in ("sat", "unsat"):
                assert row["status"] == record["expected_primary_status"]
                row["matches_independent_primary_oracle"] = True
            if "formation_seconds" in record:
                row["formation_encoding_wall_seconds"] = (
                    record["formation_seconds"] + record["encoding_seconds"] + row["wall_seconds"])
            results["cases"].append(row)
            args.output.write_text(json.dumps(results, indent=2) + "\n")
            print(json.dumps({k: row[k] for k in ("p", "kind", "backend", "status", "wall_seconds")}), flush=True)


if __name__ == "__main__":
    main()
