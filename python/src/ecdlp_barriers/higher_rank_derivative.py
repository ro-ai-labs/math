"""Enclose the first derivative for the conductor-19 character in Paper 06.

The inputs are the exact Dirichlet coefficients. The proof uses the primitive
Hecke functional equation and the exact central vanishing proved in the paper.
No numerical zero test or precomputed root number is used.
"""
from __future__ import annotations

from math import factorial

from flint import acb, arb, ctx

_CUTOFF = 8000
_BITS = 224
_STEP_DENOMINATOR = 8
_LAST = 256
_SCALE = 10**6


def _integral_error(A, h):
    """Uniform absolute error for the two vertical integrals, excluding rounding."""
    pi = arb.pi()

    def bound(c, theta):
        # Rotate the gamma integral by ±theta. For k=1,2 we have
        # |F(c+iy)/(c+iy)^k| <= bound(c, theta) exp(-3 theta |y|).
        # The coefficient majorant uses zeta(3/2)^6 <= 3^6.
        return 3**6 * A**c * (factorial(c) / theta.cos()**(1+c))**3 / c

    # Shift just the omitted Dirichlet series from Re u=2 to Re u=11.
    theta = arb(1) / 5
    omitted = bound(11, theta) / (_CUTOFF**10 * 3*pi*theta)

    # Poisson summation on the retained series. Shift the nonzero Fourier
    # modes to Re u=1 or Re u=3, then sum the two geometric series.
    theta = arb(1) / 2
    trapezoid = (bound(1, theta) + bound(3, theta)) / (
        3*pi*theta * ((2*pi/h).exp() - 1)
    )
    ratio = (-3*theta*h).exp()
    vertical = h * bound(2, theta) * ratio**(_LAST + 1) / (pi * (1 - ratio))
    return omitted + trapezoid + vertical


def _integrals(coefficients, A, h):
    """Evaluate the two finite trapezoidal sums by Horner's rule."""
    omega = acb(-1, arb(3).sqrt()) / 2
    weights = []
    for j in range(_LAST, 0, -1):
        u = acb(2, j*h)
        weight = (1 + u).gamma()**3 / u
        weights.append((weight, weight/u))

    first = second = acb(0)
    for n, (a, b) in enumerate(coefficients[1:], 1):
        if not (a or b):
            continue
        phase = acb(0, h * (A/n).log()).exp()
        p = q = acb(0)
        for w1, w2 in weights:
            p = (p + w1) * phase
            q = (q + w2) * phase
        # The scalar kernels at ±j are conjugate before multiplication by
        # a+b*omega. At j=0 the gamma factors contribute Gamma(3)^3=8.
        coefficient = (a + b*omega) / n**3
        first += coefficient * (4 + 2*p.real)
        second += coefficient * (2 + 2*q.real)
    scale = A**2 * h / (2*arb.pi())
    return scale*first, scale*second


def _interval(value):
    """Round outwards to integer numerators with denominator _SCALE."""
    scaled = value * _SCALE
    return [int(scaled.lower().floor().unique_fmpz()),
            int(scaled.upper().ceil().unique_fmpz())]


def _rectangle(value):
    return {"real": _interval(value.real), "imag": _interval(value.imag)}


def certify_e19_derivative(coefficients: list[list[int]]) -> dict:
    """Enclose L'(1) given c_n = a_n + b_n*omega for 0 <= n <= 8000.

    The convention is omega = (-1 + i sqrt(3))/2 and c_0 = 0. Coefficient
    generation and the proof of L(1) = 0 are separate from this calculation.
    """
    if (len(coefficients) != _CUTOFF + 1
            or any(len(row) != 2 or not all(isinstance(z, int) for z in row)
                   for row in coefficients)
            or coefficients[:2] != [[0, 0], [1, 0]]):
        raise ValueError("Expected the indexed Eisenstein coefficients through 8000")

    with ctx.workprec(_BITS):
        A = arb(27 * 3577 * 19).sqrt() / (2*arb.pi())**3
        h = arb(1) / _STEP_DENOMINATOR
        first, second = _integrals(coefficients, A, h)
        error = _integral_error(A, h)
        if not error < arb(56)/10**8:
            raise AssertionError("Mellin integral error exceeds the stated bound")
        padding = arb(0, error.upper())
        first += acb(padding, padding)
        second += acb(padding, padding)
        if not abs(first) > 0:
            raise AssertionError("The first integral does not determine the root number")

        # Contour shifts give 0 = I_1 + W*conj(I_1) and
        # L'(1) = I_2 - W*conj(I_2) using the known exact central zero.
        root_number = -first / first.conjugate()
        derivative = second - root_number * second.conjugate()
        if not abs(derivative) > 0:
            raise AssertionError("The derivative enclosure does not exclude zero")
        return {
            "analytic_rank": 1,
            "interval_denominator": _SCALE,
            "I1_numerators": _rectangle(first),
            "I2_numerators": _rectangle(second),
            "root_number_numerators": _rectangle(root_number),
            "derivative_numerators": _rectangle(derivative),
            "abs_derivative_numerators": _interval(abs(derivative)),
            "coefficient_cutoff": _CUTOFF,
            "precision_bits": _BITS,
            "step_denominator": _STEP_DENOMINATOR,
            "last_positive_node": _LAST,
        }
