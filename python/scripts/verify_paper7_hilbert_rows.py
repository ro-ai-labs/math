"""Replay the Hilbert class field GP calculation and compare all binary data.

This checks the transfer of data among the scripts, manuscript and Lean.
The arithmetic producing the rows is outside the Lean formalization.
"""

import ast
import os
from itertools import permutations
from pathlib import Path
import re
import subprocess

from verify_paper7_hilbert_heights import ABSCISSA
import verify_paper7_sextic_selmer as sextic


HERE = Path(__file__).resolve().parent
PAPER = (HERE.parents[1] / "preprints" / "explicit-class-field-theory"
         / "07-modular-curve-reciprocity-tower")
GP = HERE / "verify_paper7_hilbert_selmer.gp"


def same(actual, expected, label):
    if actual != expected:
        raise ArithmeticError(f"Inconsistent {label}")


def check_polynomial():
    gp = GP.read_text().split("my(g = Polrev(", 1)[1].split(")", 1)[0]
    same(ast.literal_eval(gp), ABSCISSA, "GP abscissa polynomial")
    manuscript = (PAPER / "hilbert_bsd.tex").read_text()
    block = manuscript.split("coefficients in ascending order", 1)[1].split(r"\end{aligned}", 1)[0]
    same(list(map(int, re.findall(r"-?\d+", block))), ABSCISSA, "printed abscissa polynomial")


def sextic_rows():
    classes, points, constraints = [], [], []
    for order in permutations(range(3)):
        a, b, c = sextic.dyadic_matrices(order)
        classes.extend(a)
        points.extend(b)
        constraints.extend(c)
    return {"squareclasses": classes, "pointImages": points, "dyadic": constraints,
            "constraints": [sextic.ramified_constraint()]}


def hilbert_rows():
    run = subprocess.run(["gp", "-fq", "-s", "64M", str(GP)], check=True,
                         env=dict(os.environ, PAPER7_BINARY_ROWS="1"),
                         text=True, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
    rows = {}
    for line in run.stdout.splitlines():
        if line.startswith(("Restrictions [", "Equations [")):
            name, masks = line.split(" ", 1)
            rows["relative"+name] = ast.literal_eval(masks)
        else:
            print(line)
    same(run.stdout.strip().splitlines()[-1], "Paper 07 Hilbert descent and index verified.",
         "GP completion status")
    same(set(rows), {"relativeRestrictions", "relativeEquations"}, "GP matrix names")
    for name in rows:
        same(len(rows[name]), 84, name)
    return rows


def main():
    check_polynomial()
    lean = (PAPER / "lean/scripts/SexticDescent.lean").read_text()
    matrices = {**sextic_rows(), **hilbert_rows()}
    for name, rows in matrices.items():
        literal = lean.split("def "+name+" : List ℕ :=", 1)[1].split("]", 1)[0]
        same([int(v, 16) for v in re.findall(r"0x[0-9a-fA-F]+", literal)], rows, name)
    print(f"All {sum(map(len, matrices.values()))} binary rows match the Lean inputs.")


if __name__ == "__main__":
    main()
