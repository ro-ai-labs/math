#!/usr/bin/env python3
"""Bounded reproducibility checks for the five-point mathematical experiments.

Checks complete toy point sums, independently solves two tiny conic systems,
and replays the saved compact circuits, including a known full-field witness.
No scalar-extraction procedure is called.
"""
import json
import os
from pathlib import Path
import platform
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
os.environ.setdefault("SYMPY_GROUND_TYPES", "python")


def main():
    started = perf_counter()
    import sympy
    import flint
    import cvc5
    from five_point_research.baseline.five_sum_baseline import (
        FiveBase, load_fixtures, exhaustive_control)
    from five_point_research.native_conic_solver import solve
    from five_point_research.quintic.quintic_circuit import (
        build_quintic_circuit, evaluate_circuit, scalar_poly, eval_poly)
    from new_research.orbit_relation_experiment import verify_relation

    result = {"python": platform.python_version(), "sympy": sympy.__version__,
              "python_flint": flint.__version__, "cvc5": cvc5.__version__,
              "scope": "point decomposition and known-assignment circuit checks only"}
    print("Checking both complete baselines on every point of the 829-point group.", flush=True)
    base = FiveBase.auto(load_fixtures()[10])
    result["complete_baseline"] = exhaustive_control(base)

    print("Solving an unhinted negative and an unhinted positive toy conic system.", flush=True)
    systems = json.loads((ROOT / "five_point_research/divisor/zero_fixed_systems.json").read_text())
    native = []
    for index, expected in ((0, "unsat"), (2, "sat")):
        record = systems[index]
        outcome = solve(record["system"], backend="split", timeout=3.0)
        assert outcome["status"] == expected, outcome
        native.append({"p": record["system"]["p"], "target": record["system"]["target"],
                       **outcome})
    result["native_conic"] = native

    print("Replaying six compact circuits, including the planted full-field assignment.", flush=True)
    saved = json.loads((ROOT / "five_point_research/quintic/quintic_circuit_results.json").read_text())
    controls = []
    for case in saved["cases"]:
        p = case["p"]
        target = tuple(case["target_sum"])
        points = [tuple(point) for point in case["points"]]
        circuit = build_quintic_circuit(p, target, case["d"], case["fiber_constants"])
        output, _ = evaluate_circuit(circuit, case["parameters"])
        assert output["membership_remainder"] == [0] * 5
        assert output["norm_linear_division_remainder"] == 0
        assert output["quintic"] == scalar_poly([point[0] for point in points], p)
        assert eval_poly(output["quintic"], target[0], p) != 0
        assert verify_relation(points, target, p)
        invalid, _ = evaluate_circuit(circuit, case["negative_control"]["parameters"])
        assert invalid["norm_linear_division_remainder"] == 0
        assert any(invalid["membership_remainder"])
        stats = circuit["dag"].stats()
        assert stats["quadratic_gate_equations"] == case["graph_stats"]["quadratic_gate_equations"]
        controls.append({"field_bits": p.bit_length(), "positive_verified": True,
                         "perturbed_assignment_rejected": True,
                         "nonlinear_product_gates": stats["quadratic_gate_equations"]})
    result["known_assignment_circuits"] = controls
    result["elapsed_seconds"] = perf_counter() - started
    destination = ROOT / "reproduction_results.json"
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    print("Saved " + str(destination))


if __name__ == "__main__":
    main()
