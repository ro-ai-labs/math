#!/usr/bin/env python3
"""Fixed point-decomposition corpus for compact quotient-circuit solvers.

No private-scalar recovery is performed. Existing target streams are copied
unchanged. Expected statuses and baseline witnesses are test-only metadata;
the solver's input is only p, target, d, and the fiber constants.
"""
import itertools
import json
import math
from pathlib import Path
import sys
from time import perf_counter
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from secp256k1_mapping_lab import Curve
from new_research.orbit_relation_experiment import verify_relation
from five_point_research.baseline.five_sum_baseline import FiveSumIndex, dickson


def make_base(metadata):
    p = metadata["p"]
    curve = Curve(p)
    points = [tuple(point) for point in metadata["points"]]
    return SimpleNamespace(p=p, n=metadata["n"], G=tuple(metadata["G"]),
                           curve=curve, points=points, pointset=set(points),
                           negative_points=[curve.neg(point) for point in points])


def exact_distinct_x_support(base, watched_targets):
    by_x = {}
    for point in base.points:
        by_x.setdefault(point[0], []).append(point)
    support = set()
    witnesses = {}
    count = 0
    for xs in itertools.combinations(sorted(by_x), 5):
        for points in itertools.product(*(by_x[x] for x in xs)):
            target = None
            for point in points:
                target = base.curve.add(target, point)
            support.add(target)
            if target in watched_targets:
                witnesses.setdefault(target, points)
            count += 1
    assert count == math.comb(len(by_x), 5) * 32
    return support, witnesses, count


def source_cases():
    earlier = json.loads((ROOT / "five_point_research/divisor/native_conic_benchmark_inputs.json").read_text())
    corpora = json.loads((ROOT / "five_point_research/baseline/five_sum_corpus.json").read_text())
    by_p = {record["base"]["fixture"]["p"]: record for record in corpora}
    cases = []
    for p in (823, 433, 8467, 131371):
        if p in (823, 433):
            old_rows = [row for row in earlier if row["system"]["p"] == p]
            old_base = old_rows[0]["base"]
            metadata = dict(old_base)
            if p == 433:
                metadata.update(d=7, constants=[94],
                                raw_roots=[x for x in range(p) if dickson(x, 7, p) == 94])
            else:
                original = by_p[p]["base"]
                metadata.update(d=original["d"], constants=original["constants"],
                                raw_roots=original["coordinate_roots"])
            rows = [{"kind": row["kind"], "index": row["index"], "target": row["system"]["target"],
                     "previous_expected_primary_status": row["expected_primary_status"],
                     "source": "five_point_research/divisor/native_conic_benchmark_inputs.json"}
                    for row in old_rows]
        else:
            original = by_p[p]["base"]
            fixture = original["fixture"]
            metadata = {"p": p, "n": fixture["n"], "G": fixture["G"],
                        "points": original["points"], "d": original["d"],
                        "constants": original["constants"], "raw_roots": original["coordinate_roots"]}
            rows = [{"kind": "uniform", "index": index, "target": target,
                     "source": "five_point_research/baseline/five_sum_corpus.json"}
                    for index, target in enumerate(by_p[p]["targets"][:4])]
        cases.append((metadata, rows))
    return cases


def prepare_case(metadata, target_rows):
    began = perf_counter()
    base = make_base(metadata)
    p, d, constants = base.p, metadata["d"], metadata["constants"]
    xs = sorted({point[0] for point in base.points})
    raw_roots = sorted(metadata["raw_roots"])
    assert len(raw_roots) == d * len(constants)
    assert len(set(raw_roots)) == len(raw_roots)
    assert all(dickson(x, d, p) in constants for x in raw_roots)
    assert all(base.curve.contains(point) for point in base.points)
    assert all(base.curve.neg(point) in base.pointset for point in base.points)
    assert set(xs) <= set(raw_roots)
    # Verify that no actual curve coordinate from a raw fiber was dropped.
    lifting_roots = {x for x in raw_roots if pow((x**3 + 7) % p, (p-1)//2, p) in (0, 1)}
    assert lifting_roots == set(xs)
    assert len(base.points) == 2 * len(xs)  # odd prime-order fixtures, no affine 2-torsion
    input_seconds = perf_counter() - began
    targets = {tuple(row["target"]) for row in target_rows}
    start = perf_counter()
    support, primary_witnesses, tuple_count = exact_distinct_x_support(base, targets)
    oracle_seconds = perf_counter() - start
    primary_support = {target for target in support if target is not None and target[0] not in raw_roots}
    indexes = {}
    index_stats = {}
    for mode in ("pair_table", "triple_table"):
        start = perf_counter()
        index = FiveSumIndex(base, mode)
        index_stats[mode] = {"setup_seconds": perf_counter() - start,
                             "pair_entries": len(index.pair_table),
                             "triple_entries": 0 if index.triple_table is None else len(index.triple_table),
                             "retained_object_graph_bytes": index.retained_graph_bytes()}
        indexes[mode] = index
    rows = []
    for source_row in target_rows:
        target = tuple(source_row["target"])
        assert base.curve.contains(target)
        value = dickson(target[0], d, p)
        h_at_r = math.prod((value - constant) % p for constant in constants) % p
        guard = h_at_r != 0
        baseline_results = {}
        for mode, index in indexes.items():
            start = perf_counter()
            witness, stats = index.query(target)
            elapsed = perf_counter() - start
            start = perf_counter()
            if witness is not None:
                assert all(point in base.pointset for point in witness)
                assert verify_relation(witness, target, p)
            baseline_results[mode] = {"complete_success": witness is not None,
                                      "query_seconds": elapsed,
                                      "verification_seconds": perf_counter() - start,
                                      "stats": stats, "witness": witness}
        assert len({result["complete_success"] for result in baseline_results.values()}) == 1
        expected = ("sat" if target in primary_support else "unsat") if guard else "excluded_guard"
        if "previous_expected_primary_status" in source_row:
            assert expected == source_row["previous_expected_primary_status"]
        primary_witness = primary_witnesses.get(target) if expected == "sat" else None
        if primary_witness is not None:
            assert len({point[0] for point in primary_witness}) == 5
            assert verify_relation(primary_witness, target, p)
        suffix = str(source_row["index"]) if source_row["index"] is not None else "control"
        rows.append({**source_row, "id": f"p{p}_{source_row['kind']}_{suffix}",
                     "primary_guard": {"H_at_target_x": h_at_r, "eligible": guard,
                                       "condition": "finite R and H(x(R)) != 0"},
                     "expected_primary_status": expected,
                     "expected_complete_success": baseline_results["pair_table"]["complete_success"],
                     "test_only_primary_witness": primary_witness,
                     "baseline": baseline_results})
    return {"id": f"p{p}_d{d}_fibers{len(constants)}", "p": p, "n": base.n,
            "G": base.G, "d": d, "constants": constants, "points": base.points,
            "valid_x": xs, "raw_roots": raw_roots, "M": len(base.points),
            "implicit_membership_degree": d * len(constants),
            "source_base_selection": "unchanged prior target-independent base; no scalar generation",
            "input_validation_seconds": input_seconds,
            "targets": rows, "baseline_setup": index_stats,
            "oracle": {"method": "exhaustive distinct-x five-tuple group sums",
                       "tuple_count": tuple_count, "unrestricted_distinct_x_support_size": len(support),
                       "generic_primary_support_size": len(primary_support), "seconds": oracle_seconds,
                       "test_only": True, "not_passed_to_solver": True},
            "memory_note": "Retained Python table object graph; not peak process RSS."}


def main():
    start = perf_counter()
    result = {"schema_version": 1,
              "scope": "Mathematical point decomposition only; no scalar recovery",
              "target_policy": "All14 previous native targets, including two labelled selected positives, plus unchanged first4 uniform targets for each added fixture",
              "solver_input_policy": "Pass only {p,target,d,constants}. All remaining fields are verifier/benchmark metadata.",
              "cases": []}
    for metadata, target_rows in source_cases():
        case = prepare_case(metadata, target_rows)
        result["cases"].append(case)
        print(json.dumps({"p": case["p"], "M": case["M"], "targets": len(case["targets"]),
                          "primary_statuses": [row["expected_primary_status"] for row in case["targets"]],
                          "oracle_tuples": case["oracle"]["tuple_count"],
                          "oracle_seconds": case["oracle"]["seconds"]}), flush=True)
    result["elapsed_seconds"] = perf_counter() - start
    output = Path(__file__).resolve().parent / "compact_solver_corpus.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print("Saved " + str(output), flush=True)


if __name__ == "__main__":
    main()
