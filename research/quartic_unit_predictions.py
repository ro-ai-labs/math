"""Predictions from the proposed quartic units, independent of higher-cutoff lifts.

Run from any directory with Python 3. No moment data are loaded. The signs
and old M=12 residues below are the four retrospective rows in Paper 17.
"""
from itertools import product
from pathlib import Path
from runpy import run_path

PAPER = Path(__file__).resolve().parents[1] / "preprints" / "explicit-class-field-theory"
VERIFIER = PAPER / "17-sl4-overconvergent-quartic-class-fields" / "verify_paper17.py"
BENCHMARKS = {
    "D16448": (1, (279354, 312921, 258126, 132237)),
    "D99584": (-1, (327450, 416700, 236124, 105159)),
    "D80672": (1, (501498, 108477, 120087, 490653)),
    "D50432": (-1, (36747, 383787, 329832, 285069)),
}
ONE = (1, 0, 0, 0)


def predict(field, cfg, sign, precision):
    # Dividing the numerator by 3 costs one digit.
    high = field(cfg["poly"], precision + 1)
    out = field(cfg["poly"], precision)
    root = next(r for r in product(range(3), repeat=4)
                if tuple(x % 3 for x in high.mul(r, r)) == (2, 0, 0, 0))
    for _ in range(precision.bit_length() + 1):
        err = high.add(high.mul(root, root), ONE)
        root = high.sub(root, high.mul(err, high.inv(high.scale(2, root))))
    if high.mul(root, root) != high.scale(-1, ONE):
        raise ArithmeticError("Square root of minus one did not lift")
    bi = high.mul(cfg["B_u"], root)
    num = high.add(cfg["A_u"], bi)
    den = high.sub(cfg["A_u"], bi)
    if high.v3_elem(num) < high.v3_elem(den):
        num, den = den, num
    if (high.v3_elem(num), high.v3_elem(den)) != (1, 0):
        raise ArithmeticError("Unexpected unit orientation")
    unit = out.mul(tuple(x // 3 for x in num), out.inv(tuple(x % out.MOD for x in den)))
    log = out.log3(unit)
    target = out.scale(8 * sign, out.sub(log, out.frob(log)))
    if out.trace(target) != 0:
        raise ArithmeticError("Nonzero trace")
    return target


def main():
    source = run_path(str(VERIFIER))
    fields = {cfg["tag"]: cfg for cfg in source["BENCHMARK_FIELDS"]}
    for tag, (sign, old) in BENCHMARKS.items():
        low, high = (predict(source["ExactQ81"], fields[tag], sign, k) for k in (10, 14))
        if tuple(x % (3**10) for x in high) != low:
            raise ArithmeticError(f"{tag} has inconsistent reductions")
        diff = tuple(a-b for a, b in zip(low, old))
        if any(x % (3**9) for x in diff):
            raise ArithmeticError(f"{tag} disagrees with the nine-digit comparison")
        correction = tuple(x // (3**9) % 3 for x in diff)
        print(tag, low, correction)


if __name__ == "__main__":
    main()
