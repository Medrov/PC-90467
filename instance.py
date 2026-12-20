"""Numerical cross-check of the signed velocity and rigorous example radii."""

import json
from verify import A, ctx, total, times, velocity_coeffs, build, root, HERE
from rebuild import field_module


def motion():
    # A finite consistency test of the two triangular algorithms, independent
    # of the induction. Include the same uniform omitted radial-mode error.
    field = field_module()["field"](22)
    err = A(0, A(2) ** -218)
    tr = [[field[j, i].derivative()(1) + err for i in range(j + 2)] for j in range(23)]
    h = build(23)
    mult = velocity_coeffs(22, 440)
    count = 0
    worst = A(0)
    for m in range(23):
        v = total(m + 1, (times(mult[j], tr[m - j]) for j in range(m + 1)))
        for x, y in zip(v, h[m]):
            res = x + (m + 1) * y
            assert res.contains(0) and res.abs_upper() < A("1e-24")
            worst = worst.max(res.abs_upper())
            count += 1
    print(
        "Velocity identities checked:",
        count,
        "largest absolute residual bound",
        worst.str(8),
    )


def examples():
    # The first 30 orders suffice for an enclosure. Bound 31 to 80 using
    # the given absolute sums, then use the analytic estimate above 80.
    p = build(30)
    ctx.prec = 192
    K = root()
    a0 = json.loads((HERE / "data" / "h80.json").read_text())[0]
    for n in ("5.188543", "6.87"):
        t = (K / A(n)) ** 2
        assert t < A(3) / 4
        err = (
            sum(A(a0[m]) / 10**26 * t**m for m in range(31, 81))
            + A(9) / (10000 * 162) * (4 * t / 3) ** 81
        )
        print("n", n, "t", t.str(17), "log-radius error", err.str(12))
        for mu in (0, 1):
            leg = [A(1), A(mu)]
            for j in range(2, 61):
                leg.append(((2 * j - 1) * mu * leg[-1] - (j - 1) * leg[-2]) / j)
            v = sum(
                t**m * sum(c * leg[2 * i] for i, c in enumerate(row))
                for m, row in enumerate(p, 1)
            )
            radius = t.sqrt() * (v + A(0, err.upper())).exp()
            print("  mu", mu, "radius", radius.str(13))


if __name__ == "__main__":
    motion()
    examples()
