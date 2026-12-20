"""Arb verification of the PC-90467 bound T = 3/4.
Subscripts i, k, l are half angular degrees except in rad(l).
The only floats used in the original search were used to choose test
weights. This verifier takes those weights as explicit integers.
"""

import sys
from inputs import HERE, setup

setup()
from rebuild import guards
from kernel import check
from prefix import root
from flint import arb as A, arb_series as P, ctx
from math import factorial as fac


def poly(coeff, t):
    result = A(0)
    for x in reversed(coeff):
        result = result * t + x
    return result


def rad(l):
    if l < 4:
        return tuple(map(A, ["1.38", "3.14", "2.62", ".64", "1.37"]))
    L = A(l * (l + 1))
    beta = (
        A("20.2") / (L - 2) * (A(2) / (l + 1)) ** (A(2) / (l - 1)) * (l - 1) / (l + 1)
    )
    d = (2 * L - 1) / ((2 * l + 1) * (L - 2))
    return (
        d * (1 + L / 3).sqrt() / (1 - beta),
        1 + (d + L / (L - 2)) / (1 - beta),
        beta / (1 - beta),
        1 / ((l + 2) * (1 - beta)),
        L.sqrt() / ((l + 2) * (1 - beta)),
    )


def factors(h, d, q, t):
    e = (2 * h).exp()
    x = (t * e).sqrt()
    z = d * d / A(2).sqrt()
    eta = 2 * d + (1 + d) * x * x.tan()
    g = eta + A(2).sqrt() * d * q / (1 + z)
    pc = e / x.cos() * (1 + z)
    return pc, pc * g, g, z, e, e**2 * x.sinh() / (2 * x)


from functools import lru_cache
import json
from prefix import build

from fractions import Fraction


def plusL(i):
    return 2 * i * (2 * i + 1)


def ps(l):
    return [A(0) for i in range(l)]


@lru_cache(None)
def gaunt(i, j, k):
    a, b, c = 2 * i, 2 * j, 2 * k
    s = i + j + k
    if not abs(i - j) <= k <= i + j:
        return A(0)
    return A(
        (2 * c + 1)
        * fac(s) ** 2
        * fac(2 * s - 2 * a)
        * fac(2 * s - 2 * b)
        * fac(2 * s - 2 * c)
    ) / (fac(s - a) ** 2 * fac(s - b) ** 2 * fac(s - c) ** 2 * fac(2 * s + 1))


def times(f, h, grad=False):
    a = ps(len(f) + len(h) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(h):
            for k in range(abs(i - j), i + j + 1):
                a[k] += (
                    x
                    * y
                    * gaunt(i, j, k)
                    * ((plusL(i) + plusL(j) - plusL(k)) // 2 if grad else 1)
                )
    return a


def total(N, seq):
    z = ps(N + 1)
    for row in seq:
        for i, x in enumerate(row):
            z[i] += x
    return z


def parts(D, bits=192):
    h = [[A(0)]] + build(D)
    ctx.prec = bits
    e = [[A(1)]]
    z = [[A(0)]]
    for m in range(1, D + 1):
        ep = total(
            m, ([2 * j * x / m for x in times(h[j], e[m - j])] for j in range(1, m + 1))
        )
        e.append(ep)
        z.append(total(m, (times(h[j], h[m - j], True) for j in range(1, m))))
    return h, e, z


def row(i):
    if i == 0:
        return list(map(A, ["1.38", "3.14", "2.62", ".64", "1.28"]))
    if i == 1:
        return list(map(A, ["1.21", "2.46", "1.99", ".556", "1.37"]))
    if i >= 40:
        return list(map(A, [".590", "2.025", ".0033", ".0125", "1"]))
    return rad(2 * i)


def exact(i, h, e, z):
    p = [A(0)] * i + [A(1)]
    a, b, c, _, _ = row(i)
    v = a / (1 + A(plusL(i)) / 3).sqrt()
    return [
        v * abs(plusL(k) - plusL(i)) * abs(x) + b * abs(y) + c * abs(r)
        for k, (x, y, r) in enumerate(zip(times(h, p), times(z, p), times(e, p)))
    ]


def inputs(N, D, J=22, I=8):
    ctx.prec = 192
    h = [
        [A(y) / 10**26 for y in row]
        for row in json.load(open(HERE / "data" / ("h%d.json" % N)))
    ]
    a = [
        [[A(y) / 10**26 for y in x] for x in row]
        for row in json.load(open(HERE / "data" / "w22.json"))
    ][: J + 1]
    w = [[], [], [], [], []]
    for row0 in a:
        L = [A(plusL(i)) for i in range(len(row0))]
        for k, r in enumerate(
            [
                sum((1 + l / 3).sqrt() * v[1] for l, v in zip(L, row0)),
                sum(v[2] for v in row0),
                sum(v[0] for v in row0),
                sum(v[3] for v in row0),
                sum(l.sqrt().max(A(2)) * v[3] for l, v in zip(L, row0)),
            ]
        ):
            w[k].append(r)
    hh, ee, zz = parts(D)
    costs = [[exact(i, hh[k], ee[k], zz[k]) for k in range(1, D + 1)] for i in range(I)]
    return h, a, w, costs


def base(data, gs):
    h, a, w, costs = data
    I = len(costs)
    D = len(costs[0])
    N = len(h[0]) - 1
    J = len(a) - 1
    ctx.cap = N
    hP, dP, qP = map(P, h)
    zP = dP * dP / A(2).sqrt()
    eP = (2 * hP).exp()
    g = [A(g) / 1000 for g in gs]
    assert (
        len(gs) <= I
        and gs[-1] == 1000
        and all(gs[k] >= gs[k + 1] for k in range(len(gs) - 1))
    )
    gmax = g[0]

    def G(i):
        return g[min(i, len(g) - 1)]

    L0 = A(0)
    Lc = A(0)
    for i in range(I + 1):
        x, y = row(i)[3:] if i < I else (A(".061"), A(1))
        L0 = L0.max(x / G(i))
        Lc = Lc.max(y / G(i))
    L0 *= gmax
    Lc *= gmax
    x = P([0, 1])
    # Taylor expansion of the nonnegative majorant through order N-1.
    U, V, Bf, _, _ = map(P, w)
    raw = (
        eP**2 * sum((x * eP) ** j / A(fac(2 * j + 1)) for j in range(N)) / 2
        + qP * U
        + zP * V
        + (eP - 1) * Bf
    )
    cut = P(raw.coeffs()[: J + 1])
    Rc = gmax * (A("1.38") * qP + A("3.14") * zP + A("2.62") * (eP - 1))
    Dlt = ps(D + 1)
    for k in range(1, D + 1):
        aa, bb, cc = map(A, [".665", "2.18", ".082"])
        r = (aa * qP[k] + bb * zP[k] + cc * eP[k]) * G(max(0, I - k))
        for i in range(I):
            r = r.max(sum(G(u) * v for u, v in enumerate(costs[i][k - 1])) / G(i))
        Dlt[k] = Rc[k] - r
    R = Rc - P(Dlt)
    E = (raw - cut) / (1 - R)
    tr0 = P(w[3]) + L0 * E
    trc = P(w[4]) + Lc * E
    y = x * eP
    co = sum((-y) ** j / A(fac(2 * j)) for j in range(N))
    si = sum((-y) ** j / A(fac(2 * j + 1)) for j in range(N))
    eta = 2 * dP + (1 + dP) * y * si / co
    V = eP / co * ((1 + zP) * (trc + eta * tr0) + A(2).sqrt() * dP * qP * tr0)
    return cut.coeffs(), V.coeffs(), Dlt, L0, Lc, gmax


def evalbase(data, m, t):
    h, a, w, costs = data
    cut, vel, Dlt, L0, Lc, gmax = m
    H, d, q = [poly(u, t) for u in h]
    W = [poly(u, t) for u in w]
    U, V, F, Tr, Trc = W
    c0, a0, g0, z0, e0, S0 = factors(H, d, q, t)
    R = gmax * (A("1.38") * q + A("3.14") * z0 + A("2.62") * (e0 - 1)) - poly(Dlt, t)
    assert R < 1
    raw = S0 + q * U + z0 * V + (e0 - 1) * F
    E = (raw - poly(cut, t)) / (1 - R)
    Vtail = t * (c0 * (Trc + Lc * E) + a0 * (Tr + L0 * E) - poly(vel, t))
    return Vtail, R, E * gmax, Tr + L0 * E, Trc + Lc * E


def velocity_coeffs(D, bits=192):
    h, e, z = parts(D, bits)
    u = [[A(1)]]
    x = [A(1) / 3, A(2) / 3]
    for j in range(1, D + 1):
        u.append(times(x, u[-1]))
    co = [[A(1)]]
    a = [[A(1)]]
    ctx.cap = D + 1
    for m in range(1, D + 1):
        p = ps(m + 1)
        for j in range(m + 1):
            # precompute exp((2+2j)h)
            if j == 0:
                exp2 = [e]
            if j > 0:
                exp2.append([[A(1)]])
                for i in range(1, m - j + 1):
                    exp2[j].append(
                        total(
                            i,
                            (
                                [
                                    2 * k * (j + 1) * x / i
                                    for x in times(h[k], exp2[j][i - k])
                                ]
                                for k in range(1, i + 1)
                            ),
                        )
                    )
            for k, y in enumerate(times(u[j], exp2[j][m - j])):
                p[k] += (-1) ** j * y / fac(2 * j)
        co.append(p)
        w = total(m, (times(co[j], a[m - j]) for j in range(1, m + 1)))
        a.append([x - y for x, y in zip(z[m], w)])
    return a


def velocity(D):
    a = velocity_coeffs(D)
    return [
        [sum(abs(x) * [1, A(plusL(k)).sqrt()][j] for k, x in enumerate(r)) for r in a]
        for j in range(2)
    ]


def adjust(data, D):
    a = velocity(D)
    H, d, q = map(P, data[0])
    e = (2 * H).exp()
    y = P([0, 1]) * e
    z = d * d / A(2).sqrt()
    co = sum((-y) ** j / A(fac(2 * j)) for j in range(D + 1))
    si = sum((-y) ** j / A(fac(2 * j + 1)) for j in range(D + 1))
    eta = 2 * d + (1 + d) * y * si / co
    return (e / co * (1 + z) - P(a[0])).coeffs()[: D + 1], (
        e / co * ((1 + z) * eta + A(2).sqrt() * d * q) - P(a[1])
    ).coeffs()[: D + 1]


WEIGHTS = [
    1427963,
    838446,
    429564,
    262471,
    213229,
    213229,
    213229,
    213229,
    213229,
    206029,
    200124,
    195365,
    191593,
    188625,
    186375,
    184666,
    183347,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
    183071,
]


def design(h, a, w, costs, t, dp, g, B):
    D = len(costs[0])
    I = len(costs)
    H, d, q = map(P, h)
    z = d * d / A(2).sqrt()
    e = (2 * H).exp() - 1
    C = [ps(B + 1) for i in range(B + 1)]
    tc = []
    high = [tot - poly(o.coeffs()[: D + 1], t) for tot, o in zip(dp, [q, z, e])]
    assert all(v >= 0 for v in high)
    for i, arr in enumerate(C):
        u, v, f, x, y = row(i)
        tc.append(y + g * x)
        arr[0] += sum(j * k for j, k in zip([u, v, f], high))
        for m in range(1, D + 1):
            if i < I:
                for j, k in enumerate(costs[i][m - 1]):
                    arr[min(B, j)] += k * t**m
            else:
                arr[max(0, i - m)] += (u * q[m] + v * z[m] + f * e[m]) * t**m

    assert len(WEIGHTS) == B + 1 and WEIGHTS[-1] > 0
    assert all(WEIGHTS[i] >= WEIGHTS[i + 1] for i in range(B))
    r = [A(x) / 100000 for x in WEIGHTS]
    assert all(
        c + sum(w * z for z, w in zip(arr, r)) < v for c, arr, v in zip(tc, C, r)
    )
    return r, C, tc


def test(data, m, t, b, refine, B=40):
    h, a, w, costs = data
    I = len(costs)
    D = len(costs[0])
    N = len(h[0]) - 1
    J = len(a) - 1
    tv, R, E, X0, Xc = evalbase(data, m, t)
    H, d, q = [poly(u, t) for u in h]
    U, V, F, Tr, Trc = [poly(u, t) for u in w]
    h1, d1, q1 = b / (2 * N + 2), b / (N + 1), b * (2 + A(1) / (2 * N + 2))
    Hp, dp, qp = H + h1, d + d1, q + q1
    c0, a0, g0, z0, e0, S0 = factors(H, d, q, t)
    c1, a1, g, z, e, S = factors(Hp, dp, qp, t)
    assert qp < A(".620") and Hp < A(".105") and dp < A(".227") and t * e < 2
    assert (
        b > 0
        and t > 0
        and t < 1
        and CUTOFF == 12
        and I == 8
        and B == 40
        and J == 22
        and D == 12
        and N == 80
    )
    assert t * (2 * (Hp + A("1e-13"))).exp() < 2
    assert R < A(".876")
    wc, wa = refine
    c1 -= poly(wc, t)
    a1 -= poly(wa, t)
    g = a1 / c1
    assert c1 > 0 and a1 > 0
    W = design(h, a, w, costs, t, [qp, z, e - 1], g, B)
    r, C, tc = W

    # changes by secant
    def var(h, d, q):
        c, a, _, z, e, S = factors(h, d, q, t)
        return (
            c * Xc
            + a * X0
            + c1
            * r[0]
            * (S + z * V + e * F + E * (A("1.38") * q + A("3.14") * z + A("2.62") * e))
        )

    delta = A("1e-13")
    f = var(Hp, dp, qp)
    Dh, Dd, Dq = [
        (var(Hp + x, dp + y, qp + z) - f) / delta
        for x, y, z in [(delta, 0, 0), (0, delta, 0), (0, 0, delta)]
    ]
    assert all(x > 0 for x in (Dh, Dd, Dq))
    allc = [Dh / (2 * N + 2)]
    lossrows = [(allc[0], ps(B + 1))]
    for k in range(1, max(N + 1, B + J + 1) + 1):
        L = A(plusL(k))
        loss = sum(
            t**j
            * sum(
                (L + 2 * plusL(l)).sqrt() * v[1] * r[min(B, max(0, k - l))]
                for l, v in enumerate(row)
            )
            for j, row in enumerate(a)
        )
        bucket = ps(B + 1)
        for j, am in enumerate(a):
            for l, v in enumerate(am):
                bucket[min(B, max(0, k - l))] += (
                    t**j * (L + 2 * plusL(l)).sqrt() * v[1] * c1 / max(N + 1, k)
                )
        lossrows.append(((Dh / L.sqrt() + Dd + Dq * L.sqrt()) / max(N + 1, k), bucket))
        allc.append((c1 * loss + Dh / L.sqrt() + Dd + Dq * L.sqrt()) / max(N + 1, k))
    mx = A(0)
    for val in allc:
        mx = mx.max(val)
    rat = tv / b + t * mx
    assert rat < A(".979")
    small = poly(m[1], t)
    full = small + tv / t
    gap = min(
        (v - c - sum(w * z for z, w in zip(arr, r))).lower()
        for c, arr, v in zip(tc, C, r)
    )
    for label, val in zip(
        (
            "Rhat",
            "norm of prefix forcing remainder",
            "H",
            "d",
            "q",
            "C*",
            "A*",
            "DH",
            "Dd",
            "Dq",
            "adjoint slack",
            "V(T)",
            "V[<N](T)",
            "T times prefix remainder",
            "max charge",
            "tail ratio",
            "weighted tail",
        ),
        (R, E, Hp, dp, qp, c1, a1, Dh, Dd, Dq, gap, full, small, tv, mx, rat, rat * b),
    ):
        print(label, val.str(23))
    assert len(lossrows) == 82 and mx < A("1.30")
    assert all(
        (u + sum(x * y for x, y in zip(row, r))).overlaps(v)
        for (u, row), v in zip(lossrows, allc)
    )
    return list(zip(tc, C)), lossrows, full, small


CUTOFF = 12
SCALE = 10**12


def up(x):
    assert x.is_finite()
    return int((x * SCALE).upper().ceil().unique_fmpz())


def emit(op, loss, full, small):
    # All coefficients are upper rounded. The only lower rounding is the
    # subtracted velocity prefix. Binary floating point never enters.
    weights = [x * (SCALE // 100000) for x in WEIGHTS]

    def lines(rs):
        return [(up(v), [up(x) for x in row]) for v, row in rs]

    trace, charges = lines(op), lines(loss)
    for (a, row), cap in list(zip(trace, weights)) + [
        (r, 13 * SCALE // 10) for r in charges
    ]:
        assert len(row) == 41 and min(row) >= 0 and a >= 0
        assert SCALE * a + sum(x * y for x, y in zip(row, weights)) < SCALE * cap
    assert (up(full) + up(-small)) < 13 * 10**6

    def pairs(table):
        return "[\n  " + ",\n  ".join(f"({a}, {l})" for a, l in table) + "]"

    return f"""-- Generated from outward-rounded intervals by verify.py
namespace StandingWave.Numeric
def scale : Nat := {SCALE}
def weights : List Nat := {weights}
def traceRows : List (Nat × List Nat) := {pairs(trace)}
def chargeRows : List (Nat × List Nat) := {pairs(charges)}
def upperV : Nat := {up(full)}
def lowerP : Nat := {-up(-small)}
end StandingWave.Numeric
"""


def radial():
    ctx.prec = 192
    guards()
    K = root()
    assert K > A("4.4934") and K < A("4.49341") and K * K > 20 and K * K < A("20.2")
    assert K**2 < A("5.188543") ** 2 * 3 / 4
    print("K", K.str(24), "K/sqrt(T)", (2 * K / A(3).sqrt()).str(24))
    assert Fraction(202, 10 * 66 * 61) < Fraction(1, 100)
    assert Fraction(2 * 80**2 * 501, 100 * 2**85) < Fraction(1, 2**60)
    for i in [0, 1]:
        a, d, v, x = check(2 * i, 4096)
        L = A(plusL(i))
        observed = [d * (1 + L / 3).sqrt(), v, a, x, x * L.sqrt().max(A(2))]
        assert all(z < bound for z, bound in zip(observed, row(i)))
        print("Green", 2 * i, *(y.str(12) for y in observed))
    for i in range(2, 40):
        assert all(
            z < bound
            for z, bound in zip(row(i), map(A, ["1.38", "3.14", "2.62", ".64", "1.37"]))
        )
        if i >= 8:
            assert all(
                z < bound
                for z, bound in zip(
                    row(i), map(A, [".665", "2.18", ".082", ".061", "1"])
                )
            )
    # Rational sufficient constants in the terminal row, l>=80.
    assert Fraction(202, 10 * 6478) < Fraction(32, 10**4)
    h = Fraction(10000, 9968)
    assert h * Fraction(582 * 1001, 10**6) < Fraction(59, 100)
    assert 1 + h * (Fraction(1001, 80000) + Fraction(6480, 6478)) < Fraction(2025, 1000)
    assert h - 1 < Fraction(33, 10000) and h / 82 < Fraction(125, 10000)


if __name__ == "__main__":
    radial()
    ctx.prec = 192
    t = A(3) / 4
    b = A(9) / 10000
    data = inputs(80, CUTOFF)
    assert all(len(p) == 81 and p[0] == 0 for p in data[0])
    assert len(data[1]) == 23 and all(len(r) == j + 2 for j, r in enumerate(data[1]))
    refine = adjust(data, CUTOFF)
    m = base(data, [3872, 2153, 1124, 1000])
    result = test(data, m, t, b, refine)
    text = emit(*result)
    path = HERE / "lean" / "Tables.lean"
    if sys.argv[1:] == ["--write-tables"]:
        path.write_text(text)
    assert text == path.read_text()
    print(
        "PASS: radial bounds, analytic majorants, 41 transfer and 82 angular rows, Lean table match"
    )
