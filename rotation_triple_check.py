"""Replay a coprimality test on triples of *known* secp256k1 labels.

Run with PYTHONPATH=.pylibs python3 rotation_triple_check.py
The default input contains 4096 independent triples drawn before testing.
Supply --draw with a fresh path to generate another sample of the same size.
"""
import argparse
import gzip
from pathlib import Path
import secrets

from cryptography.hazmat.primitives.asymmetric import ec
from flint import fmpz_mod_poly_ctx

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LABELS = (N - 1) // 2
TRIALS = 4096
SAMPLE = Path(__file__).with_name("rotation_triple_labels.bin.gz")
OMEGA = pow(2, (P - 1) // 3, P)
assert (OMEGA**2 + OMEGA + 1) % P == 0
RING = fmpz_mod_poly_ctx(N)
Z = RING.gen()


def squared_shape(k):
    x = ec.derive_private_key(k, ec.SECP256K1()).public_key().public_numbers().x
    y = (OMEGA * x) % P
    return ((Z + x)**64 + (Z + y)**64)**2


def inconclusive(labels, shapes):
    # A common scale and shift imply k0² Gi² - ki² G0² = 0 at the same shift.
    # A nonconstant gcd only means this trial fails to exclude a common fit.
    k, l, m = labels
    f, g, h = shapes
    return (k*k*g - l*l*f).gcd(k*k*h - m*m*f).degree() != 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draw", type=Path)
    parser.add_argument("--sample", type=Path, default=SAMPLE)
    args = parser.parse_args()
    if args.draw:
        # Store the complete sample before evaluating any trial.
        with args.draw.open("xb") as raw, gzip.GzipFile(fileobj=raw, mode="wb") as out:
            for _ in range(3 * TRIALS):
                out.write((1 + secrets.randbelow(LABELS)).to_bytes(32, "big"))
    fixed_labels = (1, 2, 3)
    assert inconclusive(fixed_labels, tuple((Z+k)**2 for k in fixed_labels))
    assert not inconclusive(fixed_labels, (RING.one(), Z, Z+7))
    with gzip.open(args.draw or args.sample, "rb") as stream:
        sample = stream.read()
    assert len(sample) == 3 * TRIALS * 32
    count = 0
    for start in range(0, len(sample), 96):
        labels = tuple(int.from_bytes(sample[i:i+32], "big") for i in range(start, start+96, 32))
        assert all(1 <= k <= LABELS for k in labels)
        count += inconclusive(labels, tuple(squared_shape(k) for k in labels))
    print(f"{TRIALS} triples; {count} inconclusive; {TRIALS-count} certified incompatible")


if __name__ == "__main__":
    main()
