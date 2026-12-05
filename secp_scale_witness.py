"""Certify one of two point-count-derived orders for a scaled genus-two curve.

For C: y^2 = (7 + x^3)(7 + c*x^3) with c nonsquare over an odd prime
field, let I be the degree-two place at infinity. A degree-two Mumford pair
(u,v) represents the divisor cut out by u(x)=0, y=v(x), minus I. The pair
(1,0) represents zero. An effective divisor of degree two on a genus-two
curve is unique in its class unless it is a hyperelliptic fiber; cancellation
of such fibers is part of Cantor composition. In particular P-Q is represented
by P plus the hyperelliptic conjugate of Q, minus I.

For an exhaustive candidate list, a nonzero N*D excludes N by Lagrange's
theorem. The certificate records both multiples for replay. Coefficients in
the JSON polynomial arrays run from constant to leading, with [] for zero.
"""

import argparse
from itertools import product


ONE = (1,)
ZERO_CLASS = (ONE, ())


def _trim(poly):
    n = len(poly)
    while n and poly[n - 1] == 0:
        n -= 1
    return tuple(poly[:n])


class _FieldPolys:
    def __init__(self, p):
        self.p = p

    def linear(self, a, b, sign=1):
        result = list(a) + [0] * max(0, len(b) - len(a))
        for i, x in enumerate(b):
            result[i] = (result[i] + sign * x) % self.p
        return _trim(result)

    def scale(self, a, k):
        return _trim([(k * x) % self.p for x in a])

    def mul(self, a, b):
        if not a or not b:
            return ()
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return tuple(v % self.p for v in out)

    def divide(self, a, b):
        if not b:
            raise ZeroDivisionError('zero polynomial divisor')
        rem = list(a)
        quo = [0] * max(0, len(a) - len(b) + 1)
        inv = pow(b[-1], -1, self.p)
        for k in reversed(range(len(quo))):
            coeff = rem.pop() * inv % self.p
            quo[k] = coeff
            for i, x in enumerate(b[:-1]):
                rem[k + i] = (rem[k + i] - coeff * x) % self.p
        return _trim(quo), _trim(rem)

    def exact(self, a, b):
        q, r = self.divide(a, b)
        if r:
            raise ArithmeticError('inexact polynomial quotient in Cantor composition')
        return q

    def bezout(self, a, b):
        """Return monic d, s, t satisfying s*a+t*b=d."""
        s, t, next_s, next_t = ONE, (), (), ONE
        while b:
            q, r = self.divide(a, b)
            a, b = b, r
            s, next_s = next_s, self.linear(s, self.mul(q, next_s), -1)
            t, next_t = next_t, self.linear(t, self.mul(q, next_t), -1)
        inv = pow(a[-1], -1, self.p)
        return self.scale(a, inv), self.scale(s, inv), self.scale(t, inv)


class _ScaledJacobian:
    def __init__(self, p, c):
        if p <= 3 or p % 2 == 0 or p == 7:
            raise ValueError('requires an odd prime other than 3 or 7')
        c %= p
        if pow(c, (p - 1) // 2, p) != p - 1:
            raise ValueError('the leading coefficient must be a nonsquare')
        self.p, self.c = p, c
        self.f = (49 % p, 0, 0, 7 * (1 + c) % p, 0, 0, c)
        self.poly = _FieldPolys(p)

    def rhs(self, x):
        x3 = pow(x, 3, self.p)
        return (7 + x3) * (7 + self.c * x3) % self.p

    def difference(self, point, other):
        p = self.p
        x, y = point
        z, w = other
        if x == z or any(not 0 <= t < p for t in (x, y, z, w)):
            raise ValueError('distinct canonical abscissae required')
        if y*y % p != self.rhs(x) or w*w % p != self.rhs(z):
            raise ValueError('witness point is off the curve')
        slope = (y + w) * pow(x - z, -1, p) % p
        return ((x*z % p, (-x-z) % p, 1), _trim(((y - slope*x) % p, slope)))

    def add(self, left, right):
        if left == ZERO_CLASS:
            return right
        if right == ZERO_CLASS:
            return left
        u1, v1 = left
        u2, v2 = right
        poly = self.poly
        g, a, b = poly.bezout(u1, u2)
        d, h, k = poly.bezout(g, poly.linear(v1, v2))
        u = poly.exact(poly.mul(u1, u2), poly.mul(d, d))
        if u == ONE:
            return ZERO_CLASS
        # h*a*u1 + h*b*u2 + k*(v1+v2) = d. This formula includes
        # tangent interpolation, common abscissae and ramified points.
        first = poly.mul(poly.mul(a, u1), v2)
        second = poly.mul(poly.mul(b, u2), v1)
        last = poly.mul(k, poly.linear(self.f, poly.mul(v1, v2)))
        numerator = poly.linear(poly.mul(h, poly.linear(first, second)), last)
        v = poly.divide(poly.exact(numerator, d), u)[1]
        if len(u) == 5:
            # f-v^2 has degree six since the leading coefficient of f is
            # nonsquare. The complementary divisor has degree two.
            q = poly.exact(poly.linear(self.f, poly.mul(v, v), -1), u)
            u = poly.scale(q, pow(q[-1], -1, self.p))
            v = poly.divide(poly.scale(v, -1), u)[1]
        if len(u) != 3 or poly.divide(poly.linear(self.f, poly.mul(v, v), -1), u)[1]:
            raise ArithmeticError('invalid reduced Mumford pair')
        return u, v

    def multiple(self, n, divisor):
        result = ZERO_CLASS
        for bit in bin(n)[2:]:
            result = self.add(result, result)
            if bit == '1':
                result = self.add(result, divisor)
        return result

    def root(self, a):
        """Tonelli-Shanks, using the given nonsquare c. Choose the smaller root."""
        p = self.p
        if not a:
            return 0
        if pow(a, (p - 1) // 2, p) != 1:
            return None
        odd, e = p - 1, 0
        while odd % 2 == 0:
            odd //= 2
            e += 1
        t, r = pow(a, odd, p), pow(a, (odd + 1) // 2, p)
        z = pow(self.c, odd, p)
        while t != 1:
            i, t2 = 0, t
            while t2 != 1:
                i += 1
                t2 = t2 * t2 % p
            b = pow(z, 1 << (e - i - 1), p)
            z = b*b % p
            t, r, e = t*z % p, r*b % p, i
        return min(r, p-r)


def _orders(orders):
    orders = tuple(orders)
    if len(orders) != 2 or any(type(n) is not int or n <= 0 for n in orders):
        raise ValueError('expected two positive candidate orders')
    return orders


def _evaluate(curve, orders, points):
    divisor = curve.difference(*points)
    multiples = [curve.multiple(n, divisor) for n in orders]
    zeros = [i for i, multiple in enumerate(multiples) if multiple == ZERO_CLASS]
    status = ('inconsistent', 'certified', 'inconclusive')[len(zeros)]
    return {
        'status': status,
        'order': orders[zeros[0]] if len(zeros) == 1 else None,
        'points': [list(point) for point in points],
        'candidate_orders': list(orders),
        'multiples': [[list(u), list(v)] for u, v in multiples],
    }


def certify_orders(p, c, orders, *, max_x=128, max_points=8):
    """Distinguish two candidate orders by bounded deterministic point search.

    Checks at most max_points differences with the fixed point (0,7 mod p),
    using both ordinates of the first abscissae with a square right side.
    `inconsistent` means that one witness excludes both supplied candidates.
    `inconclusive` means that the search did not separate the given orders.
    """
    orders = _orders(orders)
    curve = _ScaledJacobian(p, c)
    if min(max_x, max_points) < 0:
        raise ValueError('search bounds must be nonnegative')
    tried = 0
    if orders[0] != orders[1]:
        for x in range(1, min(p, max_x + 1)):
            y = curve.root(curve.rhs(x))
            if y is None:
                continue
            for ordinate in ((y, p - y) if y else (0,)):
                if tried >= max_points:
                    break
                result = _evaluate(curve, orders, ((0, 7 % p), (x, ordinate)))
                tried += 1
                if result['status'] != 'inconclusive':
                    result['tried'] = tried
                    return result
            if tried >= max_points:
                break
    return {'status': 'inconclusive', 'order': None,
            'candidate_orders': list(orders), 'tried': tried}


def verify_certificate(p, c, orders, certificate):
    """Replay a successful certificate including the nonzero reduced pair."""
    if certificate.get('status') != 'certified':
        return False
    try:
        replay = _evaluate(_ScaledJacobian(p, c), _orders(orders), certificate['points'])
        return all(certificate.get(key) == value for key, value in replay.items())
    except (ValueError, KeyError, TypeError, ArithmeticError):
        return False


def _enumerated_counts(p, c):
    """Count the curve over F_p and F_p^2 using the norm character over F_p."""
    def chi(a):
        v = pow(a % p, (p-1)//2, p)
        return -1 if v == p-1 else v

    # Write x=a+b*s with s^2=c. Then x^3=real+imag*s.
    n1 = p + sum(chi((7+x**3)*(7+c*x**3)) for x in range(p))
    n2 = p*p + 2  # both points at infinity are rational over the extension
    for a, b in product(range(p), repeat=2):
        real, imag = a**3 + 3*a*b*b*c, 3*a*a*b + b**3*c
        norm1 = (7+real)**2 - c*imag**2
        norm2 = (7+c*real)**2 - c*(c*imag)**2
        n2 += chi(norm1*norm2)
    return n1, n2, (n1*n1+n2)//2-p


def self_test():
    """Check every reduced class on two tiny Jacobians, then certify twist pairs."""
    for c in (2, 3):
        p = 5
        curve = _ScaledJacobian(p, c)
        _, _, order = _enumerated_counts(p, c)
        classes = {ZERO_CLASS}
        poly = curve.poly
        for a, b, d, e in product(range(p), repeat=4):
            u, v = (a, b, 1), _trim((d, e))
            if not poly.divide(poly.linear(curve.f, poly.mul(v, v), -1), u)[1]:
                classes.add((u, v))
        assert len(classes) == order
        for a in classes:
            assert curve.multiple(order, a) == ZERO_CLASS
            assert curve.add(a, (a[0], poly.scale(a[1], -1))) == ZERO_CLASS
            assert {curve.add(a, b) for b in classes} == classes
    for p, c in ((13, 7), (19, 2), (19, 3), (31, 6), (43, 2), (61, 2)):
        n1, _, order = _enumerated_counts(p, c)
        twist_order = order + 2*(p+1-n1)*(p+1)
        orders = (twist_order, order)
        result = certify_orders(p, c, orders, max_x=p-1, max_points=2*p)
        assert result['status'] == 'certified' and result['order'] == order, (p,c,result)
        assert verify_certificate(p, c, orders, result)
        assert not verify_certificate(p, c, orders, dict(result, order=twist_order))
        assert certify_orders(p, c, orders, max_points=0)['status'] == 'inconclusive'
        assert certify_orders(p, c, (order, order))['status'] == 'inconclusive'
    # Over F_13 this alternative is four times the true order, so neither
    # candidate can be excluded by an element of this Jacobian.
    assert _enumerated_counts(13, 6)[2] == 84
    assert certify_orders(13, 6, (84, 336))['status'] == 'inconclusive'
    assert certify_orders(19, 2, (1, 2))['status'] == 'inconsistent'
    print('Passed two exhaustive tiny Jacobians, six twist-order checks, and inconclusive cases.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true', required=True)
    parser.parse_args()
    self_test()
