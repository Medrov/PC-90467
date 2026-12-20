"""Recompute the majorant input tables, including all 80 shape orders."""

import json
from fractions import Fraction as F
from math import factorial as fac
from inputs import HERE, DIR, setup

setup()
from prefix import build
from flint import arb as A, ctx


def guards():
    J, M = 22, 190
    s = M // 2 - J - 1
    assert F(
        21 * 3 * 1000 * (J + 1) * (J + 2) * 2 * 6**s * M ** (J + 2), fac(s) ** 2
    ) < F(1, 2**218)
    assert F(6, (s + 1) ** 2) * F(M + 2, M) ** (J + 2) < F(1, 2)


def scale(x):
    if x == 0:
        return 0
    assert x.is_finite() and x.rad() < A(2) ** -105
    return int((10**26 * x).upper().ceil().unique_fmpz())


def shape():
    p = build(80)
    ctx.prec = 192
    return [
        [0]
        + [
            scale(
                sum(
                    abs(x) * [1, A(2 * i * (2 * i + 1)).sqrt(), 2 * i * (2 * i + 1)][j]
                    for i, x in enumerate(r)
                )
            )
            for r in p
        ]
        for j in range(3)
    ]


def field_module():
    guards()
    src = (DIR / "field.py").read_text()
    for before, after, count in [
        ("J<=5", "J<=22", 1),
        ("M=80", "M=190", 1),
        ("ctx.prec=192", "ctx.prec=620", 1),
        ("**-95", "**-218", 2),
    ]:
        assert src.count(before) == count
        src = src.replace(before, after)
    ns = {"__name__": "field22"}
    exec(compile(src, "field22.py", "exec"), ns)
    return ns


def field():
    ns = field_module()
    z = ns["sizes"](22, 1024)
    return [[[scale(k) for k in z[j, i]] for i in range(j + 2)] for j in range(23)]


def verify(name, observed):
    table = json.loads((HERE / "data" / name).read_text())
    assert observed == table, f"Could not reproduce {name} exactly"
    print("Reproduced", name, flush=True)


if __name__ == "__main__":
    verify("w22.json", field())
    verify("h80.json", shape())
