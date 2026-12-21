"""Replay Paper 07, Corollary 7.3 on a finite sample with Paper 20's second evaluator."""
from pathlib import Path
import sys

PAPERS = Path(__file__).resolve().parents[2] / "preprints/explicit-class-field-theory"
sys.path.insert(0, str(PAPERS / "20-sharp-gaussian-extremality-maximizer-classification"))

from verify_paper20 import (  # noqa: E402
    IndepGaussianEngine, _indep_centered_square_residues, _indep_s5_tags, require,
)


def sample():
    """Include the size threshold, both sides of 4R = 3B, and the coordinate axes."""
    for r in range(-105, 106, 2):
        for s in range(-104, 105, 2):
            n = r*r + s*s
            if not (8100 <= n <= 11100 and n % 5 and (r-s-1) % 4 == 0):
                continue
            x, y = abs(r-1), abs(s)
            if n <= 8181 or abs(4*x-3*y) <= 4 or y <= 2 or x == 0 or x == y:
                yield r, s
    yield from [(121, 120), (-119, -120), (157, 0), (141, -80), (-99, 160)]


def main():
    engine = IndepGaussianEngine()
    moduli = classes = 0
    offsets = set()
    for c in sample():
        r, s = c
        n = r*r + s*s
        require(n >= 8100 and n % 5 != 0 and (r-s-1) % 4 == 0, f"Bad modulus {c}")
        moduli += 1
        t = pow(5, -1, n)
        four = [(1, 2), (1, -2), (t, -2*t), (t, 2*t)]
        candidates = [20*abs(engine.eval_k_plus_full_matrix(k, c)) for k in four]
        predicted = max(5*(abs(s) + s % 4), *candidates)
        observed = 0
        for k in _indep_centered_square_residues(r, s):
            if _indep_s5_tags(k, c):
                continue
            value = engine.eval_k_plus_full_matrix(k, c)
            if value is not None:
                classes += 1
                observed = max(observed, 20*abs(value))
        require(observed == predicted, f"Maximum mismatch at {c}: {observed} vs {predicted}")
        offset = observed - max(4*abs(r-1) + 2*abs(s), 5*abs(s))
        require(abs(offset) <= 16, f"Directional bound failed at {c}")
        offsets.add(offset)
    require({-16, 16} <= offsets, "Missing a sharp endpoint")
    print(f"Verified {moduli} moduli, {classes:,} invertible classes outside S5 and both endpoints.")


if __name__ == "__main__":
    main()
