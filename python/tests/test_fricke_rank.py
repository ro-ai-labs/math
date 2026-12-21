"""Small independent checks of the rank certificates in Paper 07 sections 4.6–4.7."""

import pytest

from ecdlp_barriers.cubic_central import central_bounds
from ecdlp_barriers.cubic_winding import cubic_rank
from ecdlp_barriers.fricke_orders import derivative_bounds, negative_sign_counts
from ecdlp_barriers.fricke_products import _saturate, product_ranks
from ecdlp_barriers.fricke_rank import prime_cusp_rows, rank_row, reduced_forms, theta
from ecdlp_barriers.modular_jet_bound import jet_bound, jet_matrix
from ecdlp_barriers.modular_jets import expansion_matrix
from ecdlp_barriers.prime_winding import prime_row


def test_reduced_theta_and_prime_periods():
    assert list(reduced_forms(59)) == [(1, 1, 15), (3, -1, 5), (3, 1, 5)]
    assert theta((1, 1, 15), 6) == [1, 2, 0, 0, 2, 0, 0]
    assert theta((3, -1, 5), 6) == [1, 0, 0, 2, 0, 2, 0]
    # The unique normalized cusp form of level 11 is eta(z)^2 eta(11z)^2.
    rows = prime_cusp_rows(11, 1)
    assert any(u[0] for u in rows)
    for u in rows:
        assert u == [u[0]*x for x in (1, -2, -1, 2, 1, 2)]


@pytest.mark.parametrize("p, expected", [
    (7, (0, 0, 0, 0, 0)),
    (59, (1, 1, 1, 1, 1)),
    (71, (3, 1, 2, 1, 1)),
    (103, (2, 0, 2, 0, 0)),
    (131, (2, 2, 2, 2, 2)),
    (223, (3, 1, 3, 2, 2)),
])
def test_theta_projections(p, expected):
    data = rank_row(p, verify=True)
    assert data["s1_upper"] == data["r"]
    assert tuple(data[k] for k in ("r", "plus", "minus", "new_zero", "correction")) == expected


@pytest.mark.parametrize("p, M, d, old, signs, doubled", [
    (23, 1, 1, 0, 1, 2),
    (23, 11, 1, 1, 2, 2),
    (103, 15, 2, 1, 4, 4),
    (59, 2, 1, 0, 2, None),
])
def test_fricke_products(p, M, d, old, signs, doubled):
    data = product_ranks(p, M)
    assert data["old_dimension"] == old and data["signs"] == signs
    assert data["rank"] == data["rank_mod2"] == d
    assert data["doubled_rank"] == data["doubled_mod2"] == doubled


def test_fricke_lattice_and_level_conditions():
    # Individually primitive rows can still lose rank together modulo two.
    (a, b, c), (d, e, f) = _saturate([[1, 1, 2], [1, -1, 0]])
    assert (c, f) == (a + b, d + e)
    assert abs(a*e - b*d) == 1
    for p, M in [(23, 2), (23, 121), (23, 23), (23, 0), (15, 1)]:
        with pytest.raises(ValueError):
            product_ranks(p, M)


def test_level_103_independent_bounds():
    assert prime_row(103)["z_triv"] == 2
    for level, rank in ((103, 16), (206, 48)):
        data = cubic_rank(level)
        assert data["winding_rank"] == data["target"] == rank
    assert jet_bound(103, compact=True, modulus=1009)["deficit_upper"] == 4


def test_cubic_exception_and_derivative():
    assert prime_row(163)["z_triv"] == 8
    for level, target, rank in ((163, 24, 24), (326, 78, 76)):
        data = cubic_rank(level)
        assert (data["target"], data["winding_rank"]) == (target, rank)
    results = central_bounds()
    assert [row[0] for row in results] == [1, -1]
    for _, lower, upper in results:
        assert (lower - upper) * 25 > 6


def test_compact_minor_is_reduction_of_integral_jets():
    p, modulus = 31, 1009
    full = expansion_matrix(p)
    small = jet_matrix(p, modulus=modulus, compact=True)
    h = (p-1)//2
    indices = [i for i in range(full.nrows()) if (2*h-1)*i % full.nrows() < small.nrows()]
    assert len(indices) == small.nrows() < full.nrows()
    for i, j in enumerate(indices):
        assert all(int(small[i,k]) == int(full[j,k]) % modulus for k in range(small.ncols()))
    assert small.rank() == full.rank() == 79
    with pytest.raises(MemoryError):
        jet_matrix(263, memory_mib=1)
    with pytest.raises(ValueError):
        jet_matrix(31, modulus=91)
    with pytest.raises(ValueError):
        rank_row(13)


def test_root_numbers_and_mellin_bounds():
    dim = prime_row(223)
    assert negative_sign_counts(223, dim["gp"], dim["g2p"]) == (6, 2)
    assert (dim["z_p"], dim["z_new"]) == (6, 3)
    for level in (11, 12, 14, 223, 446, 525, 526):
        first, second = derivative_bounds(level)
        assert 1000*first > 94 and 1000*second > 62
