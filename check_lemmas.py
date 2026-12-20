"""Check auxiliary bounds used in Proof.md against a local upstream tree.

Run python check_lemmas.py upstream --mode-limit 24 --package .
"""

import argparse
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys


def cutoff(j, m, exponent):
    assert m % 2 == 0 and m > 2 * j + 2
    s = m // 2 - j - 1
    ratio = F(6, (s + 1) ** 2) * F(m + 2, m) ** (j + 2)
    total = F(
        21 * 3 * 1000 * (j + 1) * (j + 2) * 2 * 6**s * m ** (j + 2), factorial(s) ** 2
    )
    assert ratio < F(1, 2) and total < F(1, 2**exponent)
    print(f"J={j}, M={m} radial cutoff below 2^-{exponent}")


def products(n):
    # Independent check of the even Gaunt formula by integer polynomials.
    # leg[l] = 2^l * P_l in ordinary monomials.
    leg = [[1], [0, 2]]
    for l in range(2, 4 * n + 1):
        p = [0] + leg[-1]
        q = leg[-2] + [0, 0]
        row = [2 * (2 * l - 1) * x - 4 * (l - 1) * y for x, y in zip(p, q)]
        assert all(m % l == 0 for m in row)
        leg.append([m // l for m in row])
    fact = [factorial(i) for i in range(8 * n + 2)]
    count = 0
    for a in range(0, 2 * n + 1, 2):
        for b in range(0, a + 1, 2):
            target = [0] * (a + b + 1)
            for i, x in enumerate(leg[a]):
                for j, y in enumerate(leg[b]):
                    target[i + j] += x * y
            got = [F(0)] * len(target)
            for c in range(a - b, a + b + 1, 2):
                s = (a + b + c) // 2
                coef = F(
                    (2 * c + 1)
                    * fact[s] ** 2
                    * fact[2 * s - 2 * a]
                    * fact[2 * s - 2 * b]
                    * fact[2 * s - 2 * c],
                    fact[s - a] ** 2
                    * fact[s - b] ** 2
                    * fact[s - c] ** 2
                    * fact[2 * s + 1],
                )
                for i, x in enumerate(leg[c]):
                    if x:
                        got[i] += x * (2 ** (a + b - c)) * coef
            assert got == target
            count += 1
    print(f"{count} exact even Legendre products checked through input degree {2 * n}")


def green(path):
    sys.path.insert(0, str(path.resolve()))
    from kernel import check
    from flint import arb as A, ctx

    ctx.prec = 192
    # Rigorous Frobenius tail bounds from the original audit.
    assert F(202, 10 * 66 * 61) < F(1, 100)
    assert F(2 * 80**2 * 501, 100 * 2**85) < F(1, 2**60)
    limits = [
        ["1.38", "3.14", "2.62", ".64", "1.28"],
        ["1.21", "2.46", "1.99", ".556", "1.37"],
    ]
    for i, limit in enumerate(limits):
        l = 2 * i
        f, d, v, x = check(l, 4096)
        L = A(l * (l + 1))
        row = [d * (1 + L / 3).sqrt(), v, f, x, x * L.sqrt().max(A(2))]
        assert all(a < A(b) for a, b in zip(row, limit))
        print(f"Green row l={l} bounded by", *limit)


def monomial_velocity(n=12, package=None):
    """Expand the multiplier in X=mu^2 using direct differentiation and a secant series."""
    from math import comb
    from flint import arb as A, arb_poly as P, ctx
    from prefix import build

    rows = build(n)
    ctx.prec = 320
    # Rodrigues' formula for P_{2l}(mu) as a polynomial in X.
    legs = [
        P(
            [
                A((-1) ** (l - j) * comb(2 * l, l - j) * comb(2 * l + 2 * j, 2 * l))
                / 2 ** (2 * l)
                for j in range(l + 1)
            ]
        )
        for l in range(n + 1)
    ]
    h = [P()] + [sum((v * legs[i] for i, v in enumerate(row)), P()) for row in rows]
    dh = [p.derivative() for p in h]
    oneZ = [P([1])]
    for k in range(1, n + 1):
        sq = sum((dh[i] * dh[k - i] for i in range(1, k)), P())
        oneZ.append(P([0, 4, -4]) * sq)
    sec = [A(1)]
    for j in range(1, n + 1):
        sec.append(
            -sum(
                ((-1) ** m * sec[j - m] / factorial(2 * m) for m in range(1, j + 1)),
                A(0),
            )
        )
    # Direct Taylor expansion of exp((2j-2)h) using powers of h.
    powers = [[P([1])] + [P() for _ in range(n)]]
    for _ in range(n):
        prev = powers[-1]
        powers.append(
            [
                sum((prev[k - i] * h[i] for i in range(1, k + 1)), P())
                for k in range(n + 1)
            ]
        )
    f = [P() for _ in range(n + 1)]
    for j in range(n + 1):
        for k in range(n - j + 1):
            t = sum(
                (
                    A((2 * j - 2) ** p) / factorial(p) * powers[p][k]
                    for p in range(k + 1)
                ),
                P(),
            )
            f[j + k] += t.left_shift(j) * sec[j]
    norms = [[], []]
    for k in range(n + 1):
        p = sum((oneZ[i] * f[k - i] for i in range(k + 1)), P())
        assert p.length() <= k + 1
        # Exact projection by integrating monomials over [-1,1].
        coeff = []
        for l in range(k + 1):
            pol = p * legs[l]
            value = (4 * l + 1) * sum(
                (x / (2 * i + 1) for i, x in enumerate(pol.coeffs())), A(0)
            )
            assert value.is_finite() and value.rad() < A(2) ** -150
            coeff.append(value)
        norms[0].append(sum((abs(x) for x in coeff), A(0)))
        norms[1].append(
            sum(
                (abs(x) * A(2 * i * (2 * i + 1)).sqrt() for i, x in enumerate(coeff)),
                A(0),
            )
        )
    if package is not None:
        compare_columns(n, h, oneZ, powers, norms, package)
    return norms


def compare_columns(n, h, oneZ, powers, norms, package, mode_count=8):
    """Compare projected signed columns against the packaged angular routine."""
    sys.path.insert(0, str(package.resolve()))
    from math import comb
    from flint import arb as A, arb_poly as P, ctx
    from verify import parts, times, velocity

    hh, ee, zz = parts(n)
    v = velocity(n)
    for r, s in zip(v, norms):
        assert len(r) == len(s) == n + 1
        for a, b in zip(r, s):
            assert a.overlaps(b)
    print(f"All {2 * (n + 1)} multiplier norm enclosures overlap")
    ctx.prec = 320
    legs = [
        P(
            [
                A((-1) ** (l - j) * comb(2 * l, l - j) * comb(2 * l + 2 * j, 2 * l))
                / 2 ** (2 * l)
                for j in range(l + 1)
            ]
        )
        for l in range(n + mode_count)
    ]
    e = [
        sum((A(2**p) / factorial(p) * powers[p][k] for p in range(k + 1)), P())
        for k in range(n + 1)
    ]
    count = 0
    for i in range(mode_count):
        pin = [A(0)] * i + [A(1)]
        for k in range(1, n + 1):
            for src, ref in [(h, hh), (e, ee), (oneZ, zz)]:
                aa = times(ref[k], pin)
                assert len(aa) == i + k + 1
                for j, a in enumerate(aa):
                    p = src[k] * legs[i] * legs[j]
                    b = (4 * j + 1) * sum(
                        (x / (2 * r + 1) for r, x in enumerate(p.coeffs())), A(0)
                    )
                    assert (
                        a.overlaps(b)
                        and a.rad() < A(2) ** -125
                        and b.rad() < A(2) ** -125
                    )
                    count += 1
    print(f"All {count} signed projected angular entries overlap")


def velocity_checks(package):
    from flint import arb as A

    norms = monomial_velocity(package=package)
    for i, row in enumerate(norms):
        v = sum((x * (A(3) / 4) ** j for j, x in enumerate(row)), A(0))
        print(f"Multiplier prefix, angular norm {i}, t=3/4", v.str(24))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--mode-limit", type=int, default=16)
    parser.add_argument(
        "--package",
        type=Path,
        help="directory with the final verify.py for signed coefficient comparison",
    )
    args = parser.parse_args()
    cutoff(5, 80, 101)
    cutoff(14, 150, 248)
    cutoff(22, 190, 295)
    products(args.mode_limit)
    green(args.upstream)
    velocity_checks(args.package)
