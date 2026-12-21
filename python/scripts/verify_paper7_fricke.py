"""Test Theorem 4.5 and recompute the two rank tables and orders in Paper 07."""

from pathlib import Path

from sympy import divisors, primerange, totient

from ecdlp_barriers.cubic_central import central_bounds
from ecdlp_barriers.cubic_winding import cubic_rank
from ecdlp_barriers.fricke_orders import certify_derivatives, negative_sign_counts
from ecdlp_barriers.fricke_products import product_ranks
from ecdlp_barriers.fricke_rank import rank_row
from ecdlp_barriers.modular_jet_bound import jet_bound
from ecdlp_barriers.prime_winding import prime_row


PAPER = (Path(__file__).resolve().parents[2] / "preprints/explicit-class-field-theory"
         / "07-modular-curve-reciprocity-tower/modular_curve_reciprocity_tower.tex")


def signed_products():
    """Include prime and composite auxiliary levels with nonzero old spaces."""
    examples = {
        23: (1, 5, 7, 11, 17, 19, 37, 43, 55, 187),
        47: (1, 11, 13, 19, 23, 29, 31),
        59: (2, 22),
        71: (1, 11, 17, 23, 31),
        103: (15, 33),
        107: (10,),
        127: (15,),
        139: (6,),
        167: (17, 23),
        191: (29,),
        283: (30,),
    }
    tests = [product_ranks(p, m) for p, levels in examples.items() for m in levels]
    signs = sum(test["signs"] for test in tests)
    doubled = sum(test["signs"] for test in tests if test["M"] % 2)
    print(f"Checked {len(tests)} pairs and {signs} signed products, {doubled} with doubling.",
          flush=True)


def printed_rows(source):
    start = source.index("% BEGIN FRICKE RANKS") + len("% BEGIN FRICKE RANKS")
    stop = source.index("% END FRICKE RANKS", start)
    return [[int(value) for value in line.strip().rstrip("\\").split("&")]
            for line in source[start:stop].strip().splitlines()]


def prove_row(p, cubic):
    """Return one exact row, rejecting any gap between the two bounds."""
    data = rank_row(p, verify=True)
    jets = jet_bound(p, compact=True, memory_mib=1200)
    d, c = data["r"], data["correction"]
    if data["s1_upper"] != d:
        raise ArithmeticError(f"Unresolved weight-one dimension at {p}")
    zp, zn = data["z_p"], data["z_new"]
    z0 = zp + zn
    possible = [b for b in divisors((p-1)//2)
                if b > 1 and totient(b) <= jets["deficit_upper"] - z0]
    extra = 0
    if possible:
        if possible != [3]:
            raise ArithmeticError(f"Unresolved characters at {p}: {possible}")
        low, high = cubic_rank(p), cubic_rank(2*p)
        cubic.extend([low, high])
        if low["target"] != low["winding_rank"]:
            raise ArithmeticError(f"Unresolved old cubic block at {p}")
        extra = high["target"] - high["winding_rank"]
    # Only the trivial part of the correction has been computed. An
    # additional target can raise its rank by at most min(extra, d-c).
    z = z0 + extra
    min_deficit = d + z - min(d, c + extra)
    max_deficit = d + z - c
    if min_deficit != max_deficit or min_deficit != jets["deficit_upper"]:
        raise ArithmeticError(f"All-character bounds did not meet at {p}")
    return [p, d, zp, zn, data["plus"], data["minus"], data["new_zero"],
            c, z, jets["rank_lower"]]


def main():
    signed_products()
    source = PAPER.read_text(encoding="utf-8")
    rows = printed_rows(source)
    if [r[0] for r in rows] != [p for p in primerange(7, 264) if p % 4 == 3]:
        raise ArithmeticError("Incomplete or repeated prime rows")
    cubic = []
    for expected in rows:
        row = prove_row(expected[0], cubic)
        if row != expected:
            raise ArithmeticError(f"Computed {row}, manuscript gives {expected}")
        print(*row, flush=True)
    keys = ("level", "sturm_bound", "genus", "target", "winding_rank")
    table = source.split(" N&103&", 1)[1].split(r"\end{array}", 1)[0]
    lines = (" N&103&" + table).strip().splitlines()
    for key, line in zip(keys, lines, strict=True):
        expected = [int(x.split("\\", 1)[0]) for x in line.split("&")[1:]]
        if [row[key] for row in cubic] != expected:
            raise ArithmeticError(f"Cubic table mismatch in {key}")
    if [row["level"] for row in cubic if row["target"] != row["winding_rank"]] != [326]:
        raise ArithmeticError("Unexpected cubic central zeros")
    central_bounds()
    forced = 0
    for p, _, zp, zn, *_ in rows:
        dims = prime_row(p)
        first, second = negative_sign_counts(p, dims["gp"], dims["g2p"])
        if (first, second) != (zp, zn - int(p == 223)):
            raise ArithmeticError(f"Unexpected even-sign zero at {p}")
        forced += first + second
    if forced != 147 or sum(row[-2] for row in rows) != 150:
        raise ArithmeticError("Incorrect zero counts")
    odd, even = certify_derivatives()
    print(f"Minimum derivative bounds and levels: {odd}, {even}.")
    print(f"Verified {len(rows)} all-character rows, {len(cubic)} cubic ranks and both local signs.")


if __name__ == "__main__":
    main()
