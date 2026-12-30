#!/usr/bin/env python3
"""
Standalone 384-bit python-flint (Arb) verifier for the unconditional
three-tier Robin and Lagarias certificates (34-free, 45-free, 53-free).

Audits from scratch (all checks enforced via explicit exceptions, safe under -O):
  - Primality of x0 = 29,996,208,012,611 via a deterministic Lucas chain
  - Repaired Buthe range [1427, 10^19] (sieve through 10^7 + Buthe Lemma 1 ranges)
  - Published constants C, D_HSW(3e12), D_all = D_HSW(3000175332800), FKS Q_62
  - Tier 1 (34-free): cert_34free_compact.json and cert_34free_frozen.json
  - Tier 2 (45-free, direct Mellin + symmetry): cert_45free_mellin_sym.json
    (plus pure 43-free check without simultaneous loss)
  - Tier 3 (53-free, direct Mellin + mollified Jensen + simultaneous loss):
    cert_53free_mellin_jensen.json
  - Six hostile negative controls plus strict JSON/type/bound self-tests

All 202 FKS table entries are transcribed directly from Fiori, Kadiri, and
Swidinsky (2023), arXiv:2206.12557v2 (Tables 2 and 3, pp. 16-17).
"""
import argparse
import copy
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import tempfile
import time
from flint import arb, ctx

ctx.prec = 384

X0 = 29996208012611
H_PT = 3000175332800
T0_HSW = 3000000000000

EXPECTED_SHA256 = {
    "cert_34free_compact.json": "39b9fd1999ba6a49a43af30524f7e22210db8618fd9b7a0b0e33b9700f511b69",
    "cert_34free_frozen.json": "9e042559a46c9858015e5a84d18c75ce03318e22bc9c1bb8571181176043032f",
    "cert_45free_mellin_sym.json": "63d4a1c4e97524484bbf19235ac862be5527ac91a34c582edcf0e7de27f74286",
    "cert_53free_mellin_jensen.json": "1b8754061b9aee53dd33cf0a9c64589e4591fba138042583d24583db7cca3568",
}

TIER1_TOP_KEYS = frozenset({"B_log", "u_cap", "t_free", "M_cutoff", "cells"})
EXTENDED_TOP_KEYS = frozenset({"method", "u_cap", "t_free", "M_cutoff", "cells"})
CELL_KEYS = frozenset({"u_lo", "u_hi", "K_A", "d", "r0", "bins"})
BIN_KEYS = frozenset({"lo", "hi", "c"})

NON_FINITE_TOKENS = frozenset(
    {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}
)


def _require(cond, msg=""):
    if not cond:
        raise ValueError(msg or "Verification check failed")


def _require_int(val, name="value", *, min_val=None, max_val=None):
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be a non-boolean int, got {type(val).__name__}: {val!r}")
    if min_val is not None and val < min_val:
        raise ValueError(f"{name}={val} must be >= {min_val}")
    if max_val is not None and val > max_val:
        raise ValueError(f"{name}={val} must be <= {max_val}")
    return val


def _require_finite_arb(val, name="arb value"):
    if not isinstance(val, arb):
        raise ValueError(f"{name} must be an arb instance, got {type(val).__name__}")
    if not val.is_finite():
        raise ValueError(f"Non-finite/indeterminate {name}: {val}")
    return val


def _reject_json_constant(token):
    raise ValueError(f"Non-standard JSON constant not allowed: {token!r}")


def _parse_json_float(token):
    try:
        val = float(token)
    except ValueError as exc:
        raise ValueError(f"Invalid JSON float token: {token!r}") from exc
    if not math.isfinite(val):
        raise ValueError(f"Non-finite JSON float overflow: {token!r}")
    raise ValueError(f"Inexact JSON float not allowed in exact rational certificate: {token!r}")


def _reject_duplicate_keys(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key not allowed: {key!r}")
        obj[key] = value
    return obj


def loads_json_strict(text):
    _require(isinstance(text, str), "JSON input must be a string")
    return json.loads(
        text,
        parse_constant=_reject_json_constant,
        parse_float=_parse_json_float,
        object_pairs_hook=_reject_duplicate_keys,
    )


def load_json_strict(path):
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(
            fh,
            parse_constant=_reject_json_constant,
            parse_float=_parse_json_float,
            object_pairs_hook=_reject_duplicate_keys,
        )


def A(val):
    if isinstance(val, bool):
        raise ValueError(f"Boolean not allowed in A(): {val!r}")
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Non-finite float not allowed in A(): {val!r}")
    elif isinstance(val, str):
        stripped = val.strip()
        if not stripped or stripped.lower() in NON_FINITE_TOKENS:
            raise ValueError(f"Invalid or non-finite string in A(): {val!r}")
    elif not isinstance(val, (int, arb)):
        raise ValueError(f"Unsupported type for A(): {type(val).__name__}")
    r = arb(val)
    if not r.is_finite():
        raise ValueError(f"Non-finite arb from {val!r}")
    return r


def Q_frac(pair, name="rational"):
    """Validate and parse an exact rational from a non-boolean int or [num, den] pair."""
    if isinstance(pair, bool):
        raise ValueError(f"{name} cannot be bool: {pair!r}")
    if isinstance(pair, int):
        return Fraction(pair, 1)
    if not isinstance(pair, (list, tuple)) or len(pair) != 2:
        raise ValueError(f"{name} must be a non-boolean int or [num, den] pair, got {pair!r}")
    num, den = pair
    _require_int(num, f"{name}.num")
    _require_int(den, f"{name}.den", min_val=1)
    return Fraction(num, den)


def Q(pair, name="rational"):
    """Exact rational from [num, den] or non-boolean integer as finite Arb."""
    frac = Q_frac(pair, name=name)
    if frac.denominator == 1:
        return A(frac.numerator)
    return _require_finite_arb(A(frac.numerator) / A(frac.denominator), name=name)


def arb_lo(x):
    """Strict finite lower endpoint of arb ball."""
    _require_finite_arb(x, "arb")
    return x.lower()


def arb_hi(x):
    """Strict finite upper endpoint of arb ball."""
    _require_finite_arb(x, "arb")
    return x.upper()


class RejectedInequality(ValueError):
    """An interval proves a violation, as distinct from an inconclusive test."""

    def __init__(self, condition, difference):
        self.condition = condition
        super().__init__(f"{condition}: diff={difference}")


def assert_gt(a, b, msg=""):
    _require_finite_arb(a, f"{msg} lhs" if msg else "lhs")
    _require_finite_arb(b, f"{msg} rhs" if msg else "rhs")
    d = a - b
    if d.is_finite() and d <= 0:
        raise RejectedInequality(msg, d)
    _require(d.is_finite() and d > 0, f"FAILED strict inequality ({msg}): diff={d}")


def assert_ge(a, b, msg=""):
    _require_finite_arb(a, f"{msg} lhs" if msg else "lhs")
    _require_finite_arb(b, f"{msg} rhs" if msg else "rhs")
    d = a - b
    if d.is_finite() and d < 0:
        raise RejectedInequality(msg, d)
    _require(d.is_finite() and arb_lo(d) >= 0, f"FAILED >= inequality ({msg}): diff={d}")


def assert_lt(a, b, msg=""):
    assert_gt(b, a, msg)


def assert_le(a, b, msg=""):
    assert_ge(b, a, msg)


# ============================================================
# FKS (2023) Tables 2 and 3 (arXiv:2206.12557v2, pp. 16-17)
# ============================================================
FKS_ROWS = [
    (58, "2.8393e-11"), (59, "1.8161e-11"), (60, "1.1945e-11"),
    (61, "8.1662e-12"), (62, "5.8684e-12"), (63, "4.4689e-12"),
    (64, "3.6145e-12"), (65, "3.0909e-12"), (66, "2.7682e-12"),
    (67, "2.5675e-12"), (68, "2.4410e-12"), (69, "2.3597e-12"),
    (70, "2.3059e-12"), (71, "2.2690e-12"), (72, "2.2425e-12"),
    (73, "2.2224e-12"), (74, "2.2063e-12"), (75, "2.1928e-12"),
    (76, "2.1809e-12"), (77, "2.1702e-12"), (78, "2.1602e-12"),
    (79, "2.1508e-12"), (80, "2.1419e-12"), (81, "2.1333e-12"),
    (82, "2.1251e-12"), (83, "2.1171e-12"), (84, "2.1093e-12"),
    (85, "2.1018e-12"), (86, "2.0945e-12"), (87, "2.0874e-12"),
    (88, "2.0805e-12"), (89, "2.0738e-12"), (90, "2.0672e-12"),
    (91, "2.0608e-12"), (92, "2.0546e-12"), (93, "2.0485e-12"),
    (94, "2.0425e-12"), (95, "2.0367e-12"), (96, "2.0311e-12"),
    (97, "2.0256e-12"), (98, "2.0202e-12"), (99, "2.0149e-12"),
    (100, "2.0097e-12"), (110, "1.9639e-12"), (120, "1.9264e-12"),
    (130, "1.8952e-12"), (140, "1.8688e-12"), (150, "1.8461e-12"),
    (160, "1.8264e-12"), (170, "1.8092e-12"), (180, "1.7940e-12"),
    (190, "1.7805e-12"), (200, "1.7684e-12"), (210, "1.7575e-12"),
    (220, "1.7476e-12"), (230, "1.7386e-12"), (240, "1.7304e-12"),
    (250, "1.7229e-12"), (260, "1.7160e-12"), (270, "1.7095e-12"),
    (280, "1.7036e-12"), (290, "1.6981e-12"), (300, "1.6930e-12"),
    (310, "1.6882e-12"), (320, "1.6837e-12"), (330, "1.6795e-12"),
    (340, "1.6755e-12"), (350, "1.6718e-12"), (360, "1.6683e-12"),
    (370, "1.6650e-12"), (380, "1.6618e-12"), (390, "1.6588e-12"),
    (400, "1.6560e-12"), (425, "1.6495e-12"), (450, "1.6438e-12"),
    (475, "1.6387e-12"), (500, "1.6341e-12"), (525, "1.6299e-12"),
    (550, "1.6261e-12"), (575, "1.6227e-12"), (600, "1.6195e-12"),
    (625, "1.6166e-12"), (650, "1.6140e-12"), (675, "1.6115e-12"),
    (700, "1.6092e-12"), (725, "1.6071e-12"), (750, "1.6051e-12"),
    (775, "1.6032e-12"), (800, "1.6015e-12"), (825, "1.5998e-12"),
    (850, "1.5983e-12"), (875, "1.5968e-12"), (900, "1.5955e-12"),
    (925, "1.5942e-12"), (950, "1.5929e-12"), (975, "1.5918e-12"),
    (1000, "1.5907e-12"), (1025, "1.5896e-12"), (1050, "1.5886e-12"),
    (1075, "1.5877e-12"), (1100, "1.5867e-12"), (1125, "1.5859e-12"),
    (1150, "1.5850e-12"), (1175, "1.5843e-12"), (1200, "1.5835e-12"),
    (1225, "1.5828e-12"), (1250, "1.5821e-12"), (1275, "1.5814e-12"),
    (1300, "1.5807e-12"), (1325, "1.5801e-12"), (1350, "1.5795e-12"),
    (1375, "1.5789e-12"), (1400, "1.5784e-12"), (1425, "1.5778e-12"),
    (1450, "1.5773e-12"), (1475, "1.5768e-12"), (1500, "1.5763e-12"),
    (1525, "1.5759e-12"), (1550, "1.5754e-12"), (1575, "1.5750e-12"),
    (1600, "1.5745e-12"), (1625, "1.5741e-12"), (1650, "1.5737e-12"),
    (1675, "1.5733e-12"), (1700, "1.5730e-12"), (1725, "1.5726e-12"),
    (1750, "1.5722e-12"), (1775, "1.5719e-12"), (1800, "1.5716e-12"),
    (1825, "1.5712e-12"), (1850, "1.5709e-12"), (1875, "1.5706e-12"),
    (1900, "1.5703e-12"), (1925, "1.5700e-12"), (1950, "1.5697e-12"),
    (1975, "1.5695e-12"), (2000, "1.5692e-12"), (2025, "1.5689e-12"),
    (2050, "1.5687e-12"), (2075, "1.5485e-12"), (2100, "1.3246e-12"),
    (2125, "1.1333e-12"), (2150, "9.6943e-13"), (2175, "8.2952e-13"),
    (2200, "7.0974e-13"), (2225, "6.0730e-13"), (2250, "5.1965e-13"),
    (2275, "4.4472e-13"), (2300, "3.8058e-13"), (2325, "3.2572e-13"),
    (2350, "2.7879e-13"), (2375, "2.3863e-13"), (2400, "2.0426e-13"),
    (2425, "1.7484e-13"), (2450, "1.4967e-13"), (2475, "1.2814e-13"),
    (2500, "1.0972e-13"), (2525, "9.3932e-14"), (2550, "8.0424e-14"),
    (2575, "6.8870e-14"), (2600, "5.8977e-14"), (2625, "5.0505e-14"),
    (2650, "4.3255e-14"), (2675, "3.7045e-14"), (2700, "3.1729e-14"),
    (2725, "2.7178e-14"), (2750, "2.3282e-14"), (2775, "1.9945e-14"),
    (2800, "1.7087e-14"), (2825, "1.4639e-14"), (2850, "1.2543e-14"),
    (2875, "1.0748e-14"), (2900, "9.2090e-15"), (2925, "7.8910e-15"),
    (2950, "6.7624e-15"), (2975, "5.7958e-15"), (3000, "4.9678e-15"),
    (3100, "2.6823e-15"), (3200, "1.4496e-15"), (3300, "7.8431e-16"),
    (3400, "4.2480e-16"), (3500, "2.3037e-16"), (3600, "1.2507e-16"),
    (3700, "6.7993e-17"), (3800, "3.7015e-17"), (3900, "2.0181e-17"),
    (4000, "1.1021e-17"), (4100, "6.0283e-18"), (4200, "3.3037e-18"),
    (4300, "1.8141e-18"), (4400, "9.9819e-19"), (4500, "5.5050e-19"),
    (4600, "3.0433e-19"), (4700, "1.6899e-19"), (4800, "9.4381e-20"),
    (4900, "5.3014e-20"), (5000, "2.9942e-20"), (6000, "1.2976e-22"),
    (7000, "8.5161e-25"), (8000, "7.7852e-27"), (9000, "9.2215e-29"),
    (10000, "1.3680e-30"),
]


# ============================================================
# 1. Primality check of x0
# ============================================================
def check_primality_x0():
    _require_int(X0, "X0", min_val=3)

    def is_prime_small(p):
        _require_int(p, "small prime candidate", min_val=0)
        if p < 2:
            return False
        d = 2
        while d * d <= p:
            if p % d == 0:
                return False
            d += 1
        return True

    def verify_lucas(n, root, factors):
        _require_int(n, "lucas n", min_val=3)
        _require_int(root, "lucas root", min_val=2)
        _require(isinstance(factors, (list, tuple)) and len(factors) > 0, "lucas factors required")
        m = n - 1
        for q in factors:
            _require_int(q, "lucas factor", min_val=2)
            _require(m % q == 0, f"Factor {q} does not divide {n - 1}")
            while m % q == 0:
                m //= q
        _require(m == 1, f"Unfactored cofactor {m}")
        _require(pow(root, n - 1, n) == 1, f"Fermat check failed for n={n}, root={root}")
        for q in factors:
            _require(
                pow(root, (n - 1) // q, n) != 1,
                f"Primitive root order check failed for n={n}, q={q}",
            )
        return True

    _require(is_prime_small(311), "311 must be prime")
    _require(is_prime_small(1867), "1867 must be prime")
    _require(is_prime_small(32191), "32191 must be prime")
    _require(verify_lucas(601005971, 2, [2, 5, 1867, 32191]), "Lucas check failed for 601005971")
    _require(verify_lucas(X0, 6, [2, 5, 7, 23, 31, 601005971]), "Lucas check failed for X0")
    print(f"[PASS] x0 = {X0} certified prime via deterministic Lucas chain")


# ============================================================
# 2. Repaired Buthe range [1427, 10^19]
# ============================================================
def validate_buthe_summary(res):
    _require(isinstance(res, dict), "Buthe summary must be a dict")
    _require(
        set(res.keys()) == {"pi_1e7", "regression", "min_post", "max_pre"},
        f"Unexpected Buthe summary keys: {sorted(res.keys())}",
    )
    pi_1e7 = _require_int(res["pi_1e7"], "pi_1e7", min_val=1)
    _require(pi_1e7 == 664579, f"Unexpected pi(10^7)={pi_1e7}")
    regression = _require_finite_arb(res["regression"], "Buthe regression")
    min_post = _require_finite_arb(res["min_post"], "Buthe min_post")
    max_pre = _require_finite_arb(res["max_pre"], "Buthe max_pre")
    assert_gt(regression, A("1.95"), "Buthe regression > 1.95")
    assert_gt(regression, A("1.961047"), "Buthe regression lower")
    assert_lt(regression, A("1.961048"), "Buthe regression upper")
    assert_gt(min_post, A("0.05"), "Buthe min_post > 0.05")
    assert_gt(min_post, A("0.407864"), "Buthe min_post lower")
    assert_lt(min_post, A("0.407865"), "Buthe min_post upper")
    assert_le(max_pre, A("1.95"), "Buthe max_pre <= 1.95")
    assert_gt(max_pre, A("1.937220"), "Buthe max_pre lower")
    assert_lt(max_pre, A("1.937221"), "Buthe max_pre upper")
    return res


def check_buthe(lower_endpoint=1427):
    _require_int(lower_endpoint, "lower_endpoint", min_val=2)
    N = 10_000_000
    sieve = bytearray(b"\x01") * (N + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, math.isqrt(N) + 1):
        if sieve[p]:
            sieve[p * p : N + 1 : p] = bytearray(len(range(p * p, N + 1, p)))
    primes = [i for i, v in enumerate(sieve) if v]
    _require(len(primes) == 664579, f"Unexpected pi(10^7)={len(primes)}")

    theta = A(0)
    lower, upper = A("0.05"), A("1.95")
    min_post = max_pre = regression = None
    for p in primes:
        x = A(p)
        root = x.sqrt()
        if p == 1427:
            # No intervening jump occurs between 1426.9 and this left limit.
            y = A("1426.9")
            regression = (y - theta) / y.sqrt()
            assert_gt(regression, upper, "Buthe counterexample at 1426.9")
            assert_gt(regression, A("1.961047"), "Buthe regression lower")
            assert_lt(regression, A("1.961048"), "Buthe regression upper")
        if p > lower_endpoint:
            pre = (x - theta) / root
            assert_le(pre, upper, f"Buthe upper before p={p}")
            max_pre = pre if max_pre is None else max_arb(max_pre, pre)
        theta += x.log()
        post = (x - theta) / root
        assert_gt(post, lower, f"Buthe lower at p={p}")
        min_post = post if min_post is None else min_arb(min_post, post)

    assert_le((A(N) - theta) / A(N).sqrt(), upper, "Buthe terminal 10^7")
    _require(regression is not None, "Buthe regression at 1426.9 not evaluated")
    _require(min_post is not None and max_pre is not None, "Buthe extrema not evaluated")

    ranges = [
        (10**7, "0.81"),
        (5 * 10**8, "0.88"),
        (32 * 10**12, "0.94"),
    ]
    for y0, D_str in ranges:
        y = A(y0)
        D = A(D_str)
        lo_b = A(1) - D * (A(1) + y ** (A(-1) / A(4)))
        hi_b = (
            A(1)
            + D * (A(1) + y ** (A(-1) / A(4)))
            + A("1.03883")
            * (
                y ** (A(-1) / A(6))
                + y ** (A(-3) / A(10))
                + A(2) * y.log() * y ** (A(-11) / A(26))
            )
        )
        assert_gt(lo_b, A("0.05"), f"Buthe range {y0} lo")
        assert_lt(hi_b, A("1.95"), f"Buthe range {y0} hi")

    summary = validate_buthe_summary(
        {
            "pi_1e7": len(primes),
            "regression": regression,
            "min_post": min_post,
            "max_pre": max_pre,
        }
    )
    print(f"[PASS] Buthe regression at x=1426.9: {regression} > 1.95")
    print(
        f"[PASS] Repaired Buthe [1427, 10^19]: pi(10^7)={len(primes)}, "
        f"min_post={min_post}, max_pre={max_pre}"
    )
    return summary


# ============================================================
# 3. Core analytic functions in 384-bit Arb
# ============================================================
u0 = A(X0).log()
h_star = A(19) * A(10).log()
PI = arb.pi()
GAMMA_E = arb.const_euler()
LOG2 = A(2).log()
LOG10 = A(10).log()


def S(a):
    _require_finite_arb(a, "S(a) arg")
    return _require_finite_arb((a / A(2)).exp(), "S(a)")


def ell(y):
    _require_finite_arb(y, "ell(y) arg")
    return _require_finite_arb(-(A(1) - A(1) / y).log(), "ell(y)")


def K_HSW(v):
    _require_finite_arb(v, "K_HSW(v) arg")
    return _require_finite_arb(
        A("0.1038") * v.log() + A("0.2573") * v.log().log() + A("9.3675") + A("0.2") / v,
        "K_HSW(v)",
    )


def D_HSW(T):
    _require_finite_arb(T, "D_HSW(T) arg")
    return _require_finite_arb(
        ((T / (A(2) * PI)).log() + A(1)) / (PI * T)
        + (A(4) + A(1) / T.log()) * K_HSW(T) / (T * T),
        "D_HSW(T)",
    )


C_CONST = _require_finite_arb(
    A(2) + GAMMA_E - (A(4) * PI).log() + (A(2) * PI).log() / A(X0).sqrt(),
    "C_CONST",
)
D0_CONST = D_HSW(A(T0_HSW))
D_ALL_CONST = D_HSW(A(H_PT))


def max_arb(x, y):
    _require_finite_arb(x, "max_arb x")
    _require_finite_arb(y, "max_arb y")
    if x > y:
        return x
    if y > x:
        return y
    return _require_finite_arb(x.union(y), "max_arb union")


def min_arb(x, y):
    _require_finite_arb(x, "min_arb x")
    _require_finite_arb(y, "min_arb y")
    if x < y:
        return x
    if y < x:
        return y
    return _require_finite_arb(x.union(y), "min_arb union")


def eps_bound(a):
    _require_finite_arb(a, "eps_bound arg")
    e1 = A("1.95") / S(a)
    z = a if a > h_star else h_star
    assert_lt(A(58).exp(), A("2.169e25"), "e^58 < 2.169e25")
    e2 = (z * z) / (A(8) * PI * S(z))
    e3 = A("2.8393e-11")
    return max_arb(max_arb(e1, e2), e3)


def h_neg(eps, a):
    _require_finite_arb(eps, "h_neg eps")
    _require_finite_arb(a, "h_neg a")
    assert_lt(eps, A(1) - (-a).exp(), "eps < 1 - e^-a")
    return _require_finite_arb(-eps / a - (A(1) + (A(1) - eps).log() / a).log(), "h_neg")


def compute_Q_k(k):
    _require_int(k, "FKS knot k", min_val=58, max_val=10000)
    rows = [(j, A(val)) for j, val in FKS_ROWS if j >= k]
    _require(len(rows) >= 2 and rows[0][0] == k and rows[-1][0] == 10000, f"Invalid FKS knot k={k}")
    tot = A(0)
    for idx in range(len(rows) - 1):
        j, eta = rows[idx]
        jp = rows[idx + 1][0]
        _require(jp > j, f"FKS rows not strictly increasing at {j}")
        tot += eta * ((A(jp) / A(j)).log() + A(1) / A(j) - A(1) / A(jp))
    R_fks = A("5.5666305")
    w = A(2) * (A(10000) / R_fks).sqrt()
    tail = (
        (A("121.0961") / A(4))
        * (A(1) + A(1) / A(10000))
        * (w * w + A(2) * w + A(2))
        * (-w).exp()
    )
    res = _require_finite_arb(tot + tail, f"Q_{k}")
    assert_gt(res, A(0), f"Q_{k} > 0")
    return res


def G_fn(v):
    _require_finite_arb(v, "G_fn arg")
    return _require_finite_arb(
        (-v / A(2)).exp() * (A(2) / v - A(2) / (v * v) + A(8) / (v**3)),
        "G_fn",
    )


def R_fn(v):
    _require_finite_arb(v, "R_fn arg")
    return _require_finite_arb(
        (-v / A(2)).exp() * (A(4) / v - A(2) / (v * v) + A(12) / (v**3)),
        "R_fn",
    )


def H2_fn(v):
    _require_finite_arb(v, "H2_fn arg")
    return _require_finite_arb(A(2) * v.log() - A(3) / v - A(1) / (v * v), "H2_fn")


def U_fn(v, D0=D0_CONST):
    _require_finite_arb(v, "U_fn v")
    _require_finite_arb(D0, "U_fn D0")
    return _require_finite_arb((C_CONST / S(v) + D0) * (A(1) + A(1) / v) / v, "U_fn")


def I_m_fn(m, v):
    _require_int(m, "I_m_fn m", min_val=2)
    _require_finite_arb(v, "I_m_fn v")
    qm = A(1) - A(1) / A(m)
    return _require_finite_arb((-qm * v).exp() / (qm * v), "I_m_fn")


def E_k_frozen(k, a, Qk, D0=D0_CONST):
    _require_int(k, "E_k_frozen k", min_val=58, max_val=10000)
    _require_finite_arb(a, "E_k_frozen a")
    _require_finite_arb(Qk, "E_k_frozen Qk")
    _require_finite_arb(D0, "E_k_frozen D0")
    kv = A(k)
    eta_rows = [A(val) for j, val in FKS_ROWS if j == k]
    _require(len(eta_rows) == 1, f"Missing FKS row for k={k}")
    eta_k = eta_rows[0]
    tail_val = h_neg(eta_k, kv) + Qk
    bm = [(3, A(1)), (4, A("0.95")), (5, A(1)), (6, kv / LOG2)]
    mid_val = (
        h_neg(eps_bound(a), a)
        + G_fn(a)
        - G_fn(kv)
        + sum(b * (I_m_fn(m, a) - I_m_fn(m, kv)) for m, b in bm)
        + U_fn(a, D0)
        + U_fn(kv, D0)
        + C_CONST * (R_fn(a) - R_fn(kv))
        + D0 * (H2_fn(kv) - H2_fn(a))
        + Qk
    )
    return max_arb(tail_val, mid_val)


def Z_k_frozen(k, a, v, Qk, D0=D0_CONST):
    _require_int(k, "Z_k_frozen k", min_val=58, max_val=10000)
    _require_finite_arb(a, "Z_k_frozen a")
    _require_finite_arb(v, "Z_k_frozen v")
    _require_finite_arb(Qk, "Z_k_frozen Qk")
    _require_finite_arb(D0, "Z_k_frozen D0")
    assert_lt(v, h_star, "Z_k requires v < h_*")
    kv = A(k)
    bm = [(3, A(1)), (4, A("0.95")), (5, A(1)), (6, kv / LOG2)]
    term_pow = sum(
        b / (A(1) - A(1) / A(m)) * (-(A(1) - A(1) / A(m) - A(1) / A(2)) * a).exp()
        for m, b in bm
    )
    return _require_finite_arb(
        A(2)
        - A(2) / v
        + A(8) / (v * v)
        + term_pow
        + C_CONST * (A(5) - A(1) / v + A(12) / (v * v))
        - a * S(a) * (G_fn(kv) + C_CONST * R_fn(kv))
        + v
        * S(v)
        * (
            h_neg(A("1.95") / S(a), a)
            + U_fn(kv, D0)
            + D0 * (H2_fn(kv) - H2_fn(a))
            + Qk
            + D0 * (A(1) + A(1) / a) / a
        ),
        "Z_k_frozen",
    )


# ============================================================
# 4. Bin check (Lemma 4) + Derivative check (1)
# ============================================================
def verify_cell_bins(cell, a, b, below_hstar):
    _require(isinstance(cell, dict), "cell must be a dict")
    _require(set(cell.keys()) == CELL_KEYS, f"Unexpected cell keys: {sorted(cell.keys())}")
    _require(isinstance(below_hstar, bool), "below_hstar must be bool")
    _require_finite_arb(a, "cell a")
    _require_finite_arb(b, "cell b")

    d = Q(cell["d"], "cell.d")
    r0_frac = Q_frac(cell["r0"], "cell.r0")
    r0 = Q(cell["r0"], "cell.r0")
    K_A = Q(cell["K_A"], "cell.K_A")
    bins = cell["bins"]
    _require(isinstance(bins, list) and len(bins) > 0, "cell.bins must be a non-empty list")

    assert_gt(d, A(0), "d > 0")
    assert_lt(d, A(1), "d < 1")
    assert_gt(K_A, A(0), "K_A > 0")
    assert_ge(r0, A(1), "r0 >= 1")

    sup_delta = A(0) if below_hstar else eps_bound(a)
    lam = K_A / S(a) + sup_delta
    lhs_deriv = d * (A(1) + lam) * (A(1) + (A(1) + lam).log() / a)
    assert_le(lhs_deriv, A(1), f"deriv (1) failed: {lhs_deriv}")

    def g_a(t):
        return A(1) / A(2) + t.log() / a

    assert_le(d * r0 * r0 * g_a(r0), A(1), "r0 start condition")
    assert_ge(r0 * S(a), A(1427), "r0*S(a) >= 1427")
    assert_gt((A(1) - d) * (r0 * S(a)).sqrt(), A("1.95"), "Buthe d lower")

    prev_hi = r0
    prev_hi_frac = r0_frac
    prev_c = d * r0 * r0
    L = d * d * r0
    for idx, bn in enumerate(bins):
        _require(isinstance(bn, dict), f"bin[{idx}] must be a dict")
        _require(set(bn.keys()) == BIN_KEYS, f"bin[{idx}] unexpected keys: {sorted(bn.keys())}")
        lo_frac = Q_frac(bn["lo"], f"bin[{idx}].lo")
        hi_frac = Q_frac(bn["hi"], f"bin[{idx}].hi")
        if idx == 0:
            _require(lo_frac == r0_frac, "bin[0].lo != r0")
        else:
            _require(lo_frac == prev_hi_frac, f"bin[{idx}] discontinuity")
        e_lo = Q(bn["lo"], f"bin[{idx}].lo")
        e_hi = Q(bn["hi"], f"bin[{idx}].hi")
        c_i = Q(bn["c"], f"bin[{idx}].c")
        assert_lt(e_lo, e_hi, f"bin {idx} e_lo < e_hi")
        assert_gt(c_i, A(0), f"bin {idx} c_i > 0")
        assert_le(c_i, prev_c, f"bin {idx} c_i nonincreasing")
        assert_le(c_i, d * e_lo * e_lo, f"bin {idx} c_i <= d e_lo^2")
        assert_le(c_i * g_a(e_hi), A(1), f"bin {idx} c_i g_a(e_hi) <= 1")
        L += d * c_i * (A(1) / e_lo - A(1) / e_hi)
        prev_hi = e_hi
        prev_hi_frac = hi_frac
        prev_c = c_i

    b_mesh = prev_hi
    assert_le(A(2) * b_mesh, S(a), "2 b_mesh <= S(a)")
    assert_le(b_mesh * S(b), A(10**19), "b_mesh * S(b) <= 10^19")
    L_star = min_arb(L, d * K_A)
    return L_star, len(bins)


# ============================================================
# 5. Tier 1 Verification (Frozen)
# ============================================================
def validate_tier1_summary(res, expected=None):
    _require(isinstance(res, dict), "Tier 1 summary must be a dict")
    expected_keys = {"cells", "bins", "u_cap", "M_cutoff", "t_free", "min_margin", "T_thresh", "llN"}
    _require(set(res.keys()) == expected_keys, f"Unexpected Tier 1 summary keys: {sorted(res.keys())}")
    cells = _require_int(res["cells"], "Tier 1 cells", min_val=1)
    bins = _require_int(res["bins"], "Tier 1 bins", min_val=1)
    _require(isinstance(res["u_cap"], Fraction), "Tier 1 u_cap must be Fraction")
    M_cutoff = _require_int(res["M_cutoff"], "Tier 1 M_cutoff", min_val=1)
    t_free = _require_int(res["t_free"], "Tier 1 t_free", min_val=1)
    min_margin = _require_finite_arb(res["min_margin"], "Tier 1 min_margin")
    T_thresh = _require_finite_arb(res["T_thresh"], "Tier 1 T_thresh")
    llN = _require_finite_arb(res["llN"], "Tier 1 llN")
    assert_gt(min_margin, A(0), "Tier 1 min_margin > 0")
    assert_ge(A(M_cutoff), A(2**t_free), "Tier 1 M_cutoff >= 2^t_free")
    assert_lt(A(M_cutoff), T_thresh, "Tier 1 M_cutoff < T_thresh")
    assert_gt(llN, A(0), "Tier 1 llN > 0")
    if expected is not None:
        _require(cells == expected["cells"], f"Tier 1 cells={cells} != {expected['cells']}")
        _require(bins == expected["bins"], f"Tier 1 bins={bins} != {expected['bins']}")
        _require(res["u_cap"] == expected["u_cap"], f"Tier 1 u_cap={res['u_cap']} != {expected['u_cap']}")
        _require(M_cutoff == expected["M_cutoff"], f"Tier 1 M_cutoff={M_cutoff} != {expected['M_cutoff']}")
        _require(t_free == expected["t_free"], f"Tier 1 t_free={t_free} != {expected['t_free']}")
        assert_gt(llN, A(expected["llN_lower"]), "Tier 1 reported llN lower bound")
    return res


def verify_tier1(path, M_override=None, D0_override=None):
    data = load_json_strict(path)
    _require(isinstance(data, dict), "Tier 1 certificate root must be a JSON object")
    _require(set(data.keys()) == TIER1_TOP_KEYS, f"Unexpected Tier 1 keys: {sorted(data.keys())}")

    k = _require_int(data["B_log"], "B_log", min_val=58, max_val=10000)
    u_cap_frac = Q_frac(data["u_cap"], "u_cap")
    u_cap = Q(data["u_cap"], "u_cap")
    M_cert = _require_int(data["M_cutoff"], "M_cutoff", min_val=1)
    M = _require_int(M_override, "M_override", min_val=1) if M_override is not None else M_cert
    t_free = _require_int(data["t_free"], "t_free", min_val=1)
    D0 = _require_finite_arb(D0_override, "D0_override") if D0_override is not None else D0_CONST
    assert_gt(D0, A(0), "D0 > 0")
    Qk = compute_Q_k(k)

    assert_ge(A(M), A(2**t_free), "M >= 2^t_free")
    assert_lt(u_cap, h_star, "u_cap < h_*")

    cells = data["cells"]
    _require(isinstance(cells, list) and len(cells) > 0, "Tier 1 cells must be a non-empty list")
    min_margin = None
    total_bins = 0
    prev_u_hi_frac = None
    for idx, cell in enumerate(cells):
        _require(isinstance(cell, dict), f"Tier 1 cell {idx} must be a dict")
        _require(set(cell.keys()) == CELL_KEYS, f"Tier 1 cell {idx} unexpected keys")
        if idx == 0:
            _require(cell["u_lo"] == "u0", "Tier 1 cell 0 u_lo must be 'u0'")
            a = u0
        else:
            _require(cell["u_lo"] != "u0", f"Tier 1 cell {idx} unexpected 'u0'")
            u_lo_frac = Q_frac(cell["u_lo"], f"cell[{idx}].u_lo")
            _require(u_lo_frac == prev_u_hi_frac, f"cell {idx} gap")
            a = Q(cell["u_lo"], f"cell[{idx}].u_lo")
        b_frac = Q_frac(cell["u_hi"], f"cell[{idx}].u_hi")
        b = Q(cell["u_hi"], f"cell[{idx}].u_hi")
        assert_lt(a, b, f"cell {idx} a < b")
        L_star, nbins = verify_cell_bins(cell, a, b, below_hstar=True)
        total_bins += nbins
        Z = Z_k_frozen(k, a, b, Qk, D0)
        margin = L_star - Z
        assert_gt(margin, A(0), f"Tier 1 cell {idx} margin <= 0: {margin}")
        min_margin = margin if min_margin is None else min_arb(min_margin, margin)
        prev_u_hi_frac = b_frac
    _require(prev_u_hi_frac == u_cap_frac, "last cell u_hi != u_cap")
    _require(min_margin is not None, "No cells verified in Tier 1")

    Ek = E_k_frozen(k, u_cap, Qk, D0)
    T_thresh = _require_finite_arb(
        A(1) / (A(1) - (A(1) - A(1) / A(X0)) * (-Ek).exp()),
        "T_thresh",
    )
    assert_lt(A(M), T_thresh, f"Tier 1 M={M} < T_thresh")

    eps_c = A("1.95") / S(u_cap)
    llN = _require_finite_arb((u_cap + (A(1) - eps_c).log() - LOG10.log()) / LOG10, "llN")
    return validate_tier1_summary(
        {
            "cells": len(cells),
            "bins": total_bins,
            "u_cap": u_cap_frac,
            "M_cutoff": M,
            "t_free": t_free,
            "min_margin": min_margin,
            "T_thresh": T_thresh,
            "llN": llN,
        }
    )


# ============================================================
# 6. Tier 2 and Tier 3 Core (Lemmas 12-15, 16-22)
# ============================================================
def A_u(u):
    _require_finite_arb(u, "A_u arg")
    return _require_finite_arb((A(1) + A(1) / u) / u, "A_u")


def B_ab(a, b=None):
    _require_finite_arb(a, "B_ab a")
    if b is None:
        sq_poly = A(2)
    else:
        _require_finite_arb(b, "B_ab b")
        sq_poly = A(2) - A(2) / b + A(8) / (b * b)
    return _require_finite_arb(
        A("1.000001") * sq_poly
        + A("2.1") * (-a / A(6)).exp()
        + (A("1.4") / LOG2) * (A(4) / A(3)) * (a + A(1) + A(4) / A(3)) * (-a / A(4)).exp()
        + (C_CONST + A("0.000001")) * (A(1) + A(1) / a),
        "B_ab",
    )


def W_sym(a, D_all=D_ALL_CONST):
    _require_finite_arb(a, "W_sym a")
    _require_finite_arb(D_all, "W_sym D_all")
    return _require_finite_arb((A(1) + (-a).exp()) * D_all / A(2), "W_sym")


def compute_jensen_D_k(H_val=H_PT, D_all=D_ALL_CONST):
    """Implementation of Lemmas 16-20 in 384-bit Arb."""
    _require_int(H_val, "H_val", min_val=1)
    _require_finite_arb(D_all, "D_all")
    H = A(H_val)
    assert_gt(H / A(2) - A("1.35"), A("0.49") * H, "Lemma 16 lower imag")
    assert_lt(
        (A("3.35") ** 2 + (A("2.5") * H + A("1.35")) ** 2).sqrt(),
        A(3) * H,
        "Lemma 16 |z| < 3V",
    )
    assert_lt(A(100) / A(49) + A(1) / A(2) + PI / A(3), A(20), "Lemma 16 constant < 20")

    def P_poly(z):
        return A(1) + A(3) * z + A(3) / A(2) * z * z + z * z * z / A(6)

    def P1_poly(z):
        return A(3) + A(3) * z + z * z / A(2)

    def P2_poly(z):
        return A(3) + z

    L_star_tbl = {}
    for j in range(6, 12):
        m = A(10**j)
        assert_le(m, H, "m <= H")
        l_m = m.log()
        Y = H * m
        logY = Y.log()
        center_pen = -(A(1) - A("1.65") / m).log()
        running_min = None
        for i in range(650, 991):
            a = A(i) / A(1000)
            q = A(2) * a - A(1)
            assert_lt(A(3) / logY, q, f"Lemma 19 failed at i={i}, j={j}")

            D_diag = (
                A(2)
                * a
                * (m ** (-q))
                * (P_poly(l_m) / q + P1_poly(l_m) / (q**2) + P2_poly(l_m) / (q**3) + A(1) / (q**4))
            )
            D_near = (A(12) / H) * P_poly(logY) * (Y ** (A(1) - q)) / (A(1) - q)
            D_far = (A(9) / (H * H)) * (((Y ** (A(1) - a)) / ((A(1) - a) ** 2)) ** 2)
            D_rem = A(20) * (H ** (-a)) * (m ** (A(1) - a)) / (A(1) - a)

            norm_l2 = (A(1) + D_diag + D_near + D_far).sqrt() + D_rem
            L_ij = _require_finite_arb((norm_l2 * norm_l2 - A(1)) / A(2) + center_pen, "L_ij")
            running_min = L_ij if running_min is None else min_arb(running_min, L_ij)
            L_star_tbl[(i, j)] = running_min

    s_r = [0]
    for r in range(1, 128):
        val = A(1000) * (A(1) - (PI * A(r) / A(128)).cos())
        lo_f = float(arb_lo(val))
        _require(math.isfinite(lo_f), f"Non-finite s_{r} floor approximation")
        sr = int(math.floor(lo_f))
        while not (arb_lo(val - A(sr)) >= 0):
            sr -= 1
        _require_int(sr, f"s_{r}", min_val=0)
        assert_le(A(sr), val, f"s_{r} lower bound")
        s_r.append(sr)

    D_k = {}
    for k in range(800, 1000):
        b = A(k) / A(1000)
        best = D_all
        i_start = max(650, k - 125)
        for i in range(i_start, min(k, 991), 3):
            a = A(i) / A(1000)
            R = A(2) - a
            w = (R * R - (A(2) - b) ** 2).sqrt()
            assert_gt(w, A(0), "w > 0")
            assert_lt(w, A(2), "w < 2")
            assert_gt(A(1) / A(2) - w / H, A("0.49"), "density >= 0.49/V")
            mu = A("0.49") * A(2) * (w**3) / (A(3) * R * R)
            for j in range(6, 12):
                C_ij = sum(L_star_tbl[(min(990, i + s_r[r]), j)] for r in range(128)) / A(128)
                bound = A(4) * C_ij / (mu * H)
                best = min_arb(best, bound)
        D_k[k] = _require_finite_arb(best, f"D_k[{k}]")
    return D_k


def W_jensen(a, D_k, D_all=D_ALL_CONST):
    _require_finite_arb(a, "W_jensen a")
    _require_finite_arb(D_all, "W_jensen D_all")
    w = {k: (-A(1000 - k) * a / A(1000)).exp() for k in range(800, 1001)}
    tot = w[800] * D_all
    for k in range(800, 1000):
        tot += (w[k + 1] - w[k]) * _require_finite_arb(D_k[k], f"D_k[{k}]")
    return _require_finite_arb(tot, "W_jensen")


def validate_jensen_ratios(ratio_644, ratio_72):
    r644 = _require_finite_arb(ratio_644, "Jensen ratio at 64.4")
    r72 = _require_finite_arb(ratio_72, "Jensen ratio at 72")
    assert_gt(r644, A("196.5"), "Jensen ratio at 64.4 lower")
    assert_lt(r644, A("196.6"), "Jensen ratio at 64.4 upper")
    assert_gt(r72, A("275.8"), "Jensen ratio at 72 lower")
    assert_lt(r72, A("275.9"), "Jensen ratio at 72 upper")
    return r644, r72


def validate_extended_summary(res, expected=None):
    _require(isinstance(res, dict), "Extended summary must be a dict")
    expected_keys = {
        "method",
        "cells",
        "bins",
        "u_cap",
        "M_cutoff",
        "t_free",
        "min_sup_margin",
        "max_joint_paren",
        "far_paren_72",
        "M_max",
        "llN",
    }
    _require(
        set(res.keys()) == expected_keys,
        f"Unexpected extended summary keys: {sorted(res.keys())}",
    )
    _require(
        isinstance(res["method"], str) and res["method"] in {"symmetry", "jensen"},
        f"Invalid extended method: {res['method']!r}",
    )
    cells = _require_int(res["cells"], "Extended cells", min_val=1)
    bins = _require_int(res["bins"], "Extended bins", min_val=1)
    _require(isinstance(res["u_cap"], Fraction), "Extended u_cap must be Fraction")
    M_cutoff = _require_int(res["M_cutoff"], "Extended M_cutoff", min_val=1)
    t_free = _require_int(res["t_free"], "Extended t_free", min_val=1)
    min_sup_margin = _require_finite_arb(res["min_sup_margin"], "Extended min_sup_margin")
    max_joint_paren = _require_finite_arb(res["max_joint_paren"], "Extended max_joint_paren")
    far_paren_72 = _require_finite_arb(res["far_paren_72"], "Extended far_paren_72")
    M_max = _require_finite_arb(res["M_max"], "Extended M_max")
    llN = _require_finite_arb(res["llN"], "Extended llN")
    assert_gt(min_sup_margin, A(0), "Extended min_sup_margin > 0")
    assert_gt(max_joint_paren, A(0), "Extended max_joint_paren > 0")
    assert_gt(far_paren_72, A(0), "Extended far_paren_72 > 0")
    assert_ge(A(M_cutoff), A(2**t_free), "Extended M_cutoff >= 2^t_free")
    assert_lt(A(M_cutoff), M_max, "Extended M_cutoff < M_max")
    assert_gt(llN, A(0), "Extended llN > 0")
    if expected is not None:
        _require(res["method"] == expected["method"], f"Extended method={res['method']} != {expected['method']}")
        _require(cells == expected["cells"], f"Extended cells={cells} != {expected['cells']}")
        _require(bins == expected["bins"], f"Extended bins={bins} != {expected['bins']}")
        _require(res["u_cap"] == expected["u_cap"], f"Extended u_cap={res['u_cap']} != {expected['u_cap']}")
        _require(M_cutoff == expected["M_cutoff"], f"Extended M_cutoff={M_cutoff} != {expected['M_cutoff']}")
        _require(t_free == expected["t_free"], f"Extended t_free={t_free} != {expected['t_free']}")
        assert_gt(llN, A(expected["llN_lower"]), "Extended reported llN lower bound")
    return res


def verify_extended(path, W_fn, M_override=None, tamper_bin_c=False, expected_method=None):
    _require(isinstance(tamper_bin_c, bool), "tamper_bin_c must be bool")
    data = load_json_strict(path)
    _require(isinstance(data, dict), "Extended certificate root must be a JSON object")
    _require(set(data.keys()) == EXTENDED_TOP_KEYS, f"Unexpected extended keys: {sorted(data.keys())}")

    method = data["method"]
    _require(
        isinstance(method, str) and method in {"symmetry", "jensen"},
        f"Invalid extended method: {method!r}",
    )
    if expected_method is not None:
        _require(method == expected_method, f"Expected method {expected_method!r}, got {method!r}")

    u_cap_frac = Q_frac(data["u_cap"], "u_cap")
    u_cap = Q(data["u_cap"], "u_cap")
    M_cert = _require_int(data["M_cutoff"], "M_cutoff", min_val=1)
    M = _require_int(M_override, "M_override", min_val=1) if M_override is not None else M_cert
    t_free = _require_int(data["t_free"], "t_free", min_val=1)
    assert_ge(A(M), A(2**t_free), "M >= 2^t_free")
    assert_lt(A(M), u_cap.exp(), "M < e^{u_cap}")

    cells = data["cells"]
    _require(isinstance(cells, list) and len(cells) > 0, "Extended cells must be a non-empty list")
    min_sup_margin = None
    max_joint_paren = None
    total_bins = 0
    seen_cap = False
    prev_u_hi_frac = None
    for idx, cell in enumerate(cells):
        _require(isinstance(cell, dict), f"Extended cell {idx} must be a dict")
        _require(set(cell.keys()) == CELL_KEYS, f"Extended cell {idx} unexpected keys")
        if tamper_bin_c and idx == 0:
            cell = copy.deepcopy(cell)
            c0 = Q_frac(cell["bins"][0]["c"], "bin[0].c")
            cell["bins"][0]["c"] = [
                c0.numerator + c0.denominator // 100,
                c0.denominator,
            ]
        if idx == 0:
            _require(cell["u_lo"] == "u0", "Extended cell 0 u_lo must be 'u0'")
            a = u0
        else:
            _require(cell["u_lo"] != "u0", f"Extended cell {idx} unexpected 'u0'")
            u_lo_frac = Q_frac(cell["u_lo"], f"cell[{idx}].u_lo")
            _require(u_lo_frac == prev_u_hi_frac, f"cell {idx} gap")
            a = Q(cell["u_lo"], f"cell[{idx}].u_lo")
        b_frac = Q_frac(cell["u_hi"], f"cell[{idx}].u_hi")
        b = Q(cell["u_hi"], f"cell[{idx}].u_hi")
        assert_lt(a, b, f"cell {idx} a < b")
        _require(bool(b < h_star) or bool(b > h_star), f"cell {idx} u_hi straddles h_*")
        below_hstar = bool(b < h_star)
        L_star, nbins = verify_cell_bins(cell, a, b, below_hstar=below_hstar)
        total_bins += nbins

        R_a = _require_finite_arb(h_neg(eps_bound(a), a) + A_u(a) * _require_finite_arb(W_fn(a), "W_fn(a)"), "R_a")
        B_val = B_ab(a, b)

        if b_frac == u_cap_frac:
            seen_cap = True
        if b_frac <= u_cap_frac:
            margin = L_star - B_val - b * S(b) * R_a
            assert_gt(margin, A(0), f"Support cell {idx} margin > 0")
            min_sup_margin = margin if min_sup_margin is None else min_arb(min_sup_margin, margin)
        else:
            assert_gt(L_star, B_val, f"Joint cell {idx} L_star <= B_ab")
            paren = _require_finite_arb(
                R_a - (L_star - B_val) / (b * S(b)) + (-a).exp() + ell(a.exp()),
                f"Joint cell {idx} paren",
            )
            assert_lt(A(M) * paren, A(1), f"Joint cell {idx} M*paren < 1")
            max_joint_paren = paren if max_joint_paren is None else max_arb(max_joint_paren, paren)
        prev_u_hi_frac = b_frac

    _require(seen_cap, "u_cap not an exact cell boundary")
    _require(prev_u_hi_frac == Fraction(72, 1), f"Last cell ends at {prev_u_hi_frac}, expected 72")
    _require(min_sup_margin is not None, "No support cells verified")
    _require(max_joint_paren is not None, "No joint cells verified")

    a72 = A(72)
    R_72 = _require_finite_arb(
        h_neg(eps_bound(a72), a72) + A_u(a72) * _require_finite_arb(W_fn(a72), "W_fn(72)"),
        "R_72",
    )
    far_paren = _require_finite_arb(
        R_72 + B_ab(a72, None) / (a72 * S(a72)) + ell(a72.exp()),
        "far_paren_72",
    )
    assert_lt(A(M) * far_paren, A(1), "Far test at 72 M*far < 1")

    max_cost = max_arb(max_joint_paren, far_paren)
    M_max = _require_finite_arb(A(1) / max_cost, "M_max")
    eps_c = eps_bound(u_cap)
    llN = _require_finite_arb((u_cap + (A(1) - eps_c).log() - LOG10.log()) / LOG10, "llN")
    return validate_extended_summary(
        {
            "method": method,
            "cells": len(cells),
            "bins": total_bins,
            "u_cap": u_cap_frac,
            "M_cutoff": M,
            "t_free": t_free,
            "min_sup_margin": min_sup_margin,
            "max_joint_paren": max_joint_paren,
            "far_paren_72": far_paren,
            "M_max": M_max,
            "llN": llN,
        }
    )


def verify_sha256(cert_dir: Path):
    for name, expected in EXPECTED_SHA256.items():
        path = cert_dir / name
        _require(path.is_file(), f"Missing certificate file: {path}")
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        _require(digest == expected, f"SHA-256 mismatch for {name}: got {digest}, expected {expected}")
    print("[PASS] All 4 certificate SHA-256 digests verified")


def run_hardening_selftest(cert_dir=None):
    """Negative-control self-tests for strict JSON, type, finiteness, and reported-bound checks."""
    checks = []

    def expect_value_error(label, fn):
        try:
            fn()
        except ValueError:
            checks.append(label)
            return
        raise RuntimeError(f"SELFTEST FAILED TO REJECT: {label}")

    # 1. Strict JSON parsing rejections
    expect_value_error("JSON NaN", lambda: loads_json_strict('{"x": NaN}'))
    expect_value_error("JSON Infinity", lambda: loads_json_strict('{"x": Infinity}'))
    expect_value_error("JSON -Infinity", lambda: loads_json_strict('{"x": -Infinity}'))
    expect_value_error("JSON float overflow 1e999", lambda: loads_json_strict('{"x": 1e999}'))
    expect_value_error("JSON inexact float", lambda: loads_json_strict('{"x": 1.5}'))
    expect_value_error("JSON duplicate key", lambda: loads_json_strict('{"x": 1, "x": 2}'))

    # 2. Strict non-boolean integer, rational, and finite Arb rejections
    expect_value_error("bool in _require_int", lambda: _require_int(True, "x"))
    expect_value_error("bool False in _require_int", lambda: _require_int(False, "x"))
    expect_value_error("float in _require_int", lambda: _require_int(1.0, "x"))
    expect_value_error("bool in A()", lambda: A(True))
    expect_value_error("float nan in A()", lambda: A(float("nan")))
    expect_value_error("float inf in A()", lambda: A(float("inf")))
    expect_value_error("float -inf in A()", lambda: A(float("-inf")))
    expect_value_error("str NaN in A()", lambda: A("NaN"))
    expect_value_error("str -Infinity in A()", lambda: A("-Infinity"))
    expect_value_error("non-finite arb in _require_finite_arb", lambda: _require_finite_arb(arb("nan"), "x"))
    expect_value_error("inf arb in _require_finite_arb", lambda: _require_finite_arb(arb("inf"), "x"))
    expect_value_error("bool in Q()", lambda: Q(True))
    expect_value_error("bool numerator in Q()", lambda: Q([True, 2]))
    expect_value_error("bool denominator in Q()", lambda: Q([1, True]))
    expect_value_error("zero denominator in Q()", lambda: Q([1, 0]))
    expect_value_error("float in Q()", lambda: Q([1.5, 2]))

    # 3. Corrupted reported summary / bound checks
    good_buthe = {
        "pi_1e7": 664579,
        "regression": A("1.9610475"),
        "min_post": A("0.4078645"),
        "max_pre": A("1.9372205"),
    }
    validate_buthe_summary(good_buthe)
    expect_value_error(
        "corrupted Buthe pi_1e7",
        lambda: validate_buthe_summary({**good_buthe, "pi_1e7": 664578}),
    )
    expect_value_error(
        "bool Buthe pi_1e7",
        lambda: validate_buthe_summary({**good_buthe, "pi_1e7": True}),
    )
    expect_value_error(
        "corrupted Buthe min_post",
        lambda: validate_buthe_summary({**good_buthe, "min_post": A("0.407860")}),
    )
    expect_value_error(
        "corrupted Buthe max_pre",
        lambda: validate_buthe_summary({**good_buthe, "max_pre": A("1.951")}),
    )
    expect_value_error(
        "non-finite Buthe regression",
        lambda: validate_buthe_summary({**good_buthe, "regression": arb("nan")}),
    )

    good_t1 = {
        "cells": 3,
        "bins": 18,
        "u_cap": Fraction(209, 5),
        "M_cutoff": 2**34,
        "t_free": 34,
        "min_margin": A("0.038"),
        "T_thresh": A("18908051504.1"),
        "llN": A("17.7912936"),
    }
    t1_expected = {
        "cells": 3,
        "bins": 18,
        "u_cap": Fraction(209, 5),
        "M_cutoff": 2**34,
        "t_free": 34,
        "llN_lower": "17.791293",
    }
    validate_tier1_summary(good_t1, t1_expected)
    expect_value_error(
        "corrupted Tier 1 llN",
        lambda: validate_tier1_summary({**good_t1, "llN": A("17.790")}, t1_expected),
    )
    expect_value_error(
        "bool Tier 1 cells",
        lambda: validate_tier1_summary({**good_t1, "cells": True}, t1_expected),
    )
    expect_value_error(
        "corrupted Tier 1 T_thresh <= M",
        lambda: validate_tier1_summary({**good_t1, "T_thresh": A(2**34)}, t1_expected),
    )
    expect_value_error(
        "corrupted Jensen ratios",
        lambda: validate_jensen_ratios(A("196.4"), A("275.83")),
    )

    good_ext = {
        "method": "symmetry",
        "cells": 188,
        "bins": 24064,
        "u_cap": Fraction(269, 5),
        "M_cutoff": 41642879777121,
        "t_free": 45,
        "min_sup_margin": A("0.011"),
        "max_joint_paren": A("2.4e-14"),
        "far_paren_72": A("2.0e-14"),
        "M_max": A("41642879777121.9"),
        "llN": A("23.0028274"),
    }
    ext_expected = {
        "method": "symmetry",
        "cells": 188,
        "bins": 24064,
        "u_cap": Fraction(269, 5),
        "M_cutoff": 41642879777121,
        "t_free": 45,
        "llN_lower": "23.002827",
    }
    validate_extended_summary(good_ext, ext_expected)
    expect_value_error(
        "corrupted Extended M_max <= M",
        lambda: validate_extended_summary({**good_ext, "M_max": A(41642879777121)}, ext_expected),
    )
    expect_value_error(
        "corrupted Extended llN",
        lambda: validate_extended_summary({**good_ext, "llN": A("23.002")}, ext_expected),
    )

    # 4. File-level certificate JSON corruption tests in a temporary directory
    if cert_dir is not None and (cert_dir / "cert_34free_compact.json").is_file():
        raw_t1 = (cert_dir / "cert_34free_compact.json").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            for tag, mutated in [
                ("cert NaN", raw_t1.replace("17179869184", "NaN", 1)),
                ("cert Infinity", raw_t1.replace("17179869184", "Infinity", 1)),
                ("cert -Infinity", raw_t1.replace("17179869184", "-Infinity", 1)),
                ("cert 1e999", raw_t1.replace("17179869184", "1e999", 1)),
                ("cert bool M_cutoff", raw_t1.replace("17179869184", "true", 1)),
                ("cert bool rational", raw_t1.replace("[209,5]", "[true,5]", 1)),
                ("cert duplicate key", '{"B_log":62,' + raw_t1.lstrip()[1:]),
            ]:
                _require(mutated != raw_t1, f"Mutation did not alter payload for {tag}")
                bad_path = tmp / f"{tag.replace(' ', '_')}.json"
                bad_path.write_text(mutated, encoding="utf-8")
                expect_value_error(tag, lambda p=bad_path: verify_tier1(p))
            ext_src = cert_dir / "cert_45free_mellin_sym.json"
            if ext_src.is_file():
                raw_ext = ext_src.read_text(encoding="utf-8")
                for tag, mutated in [
                    ("ext NaN", raw_ext.replace("41642879777121", "NaN", 1)),
                    ("ext 1e999", raw_ext.replace("41642879777121", "1e999", 1)),
                    ("ext bool M_cutoff", raw_ext.replace("41642879777121", "true", 1)),
                    ("ext duplicate key", '{"method":"symmetry",' + raw_ext.lstrip()[1:]),
                    ("ext method mismatch", raw_ext.replace('"symmetry"', '"jensen"', 1)),
                ]:
                    _require(mutated != raw_ext, f"Mutation did not alter payload for {tag}")
                    bad_path = tmp / f"{tag.replace(' ', '_')}.json"
                    bad_path.write_text(mutated, encoding="utf-8")
                    expect_value_error(
                        tag,
                        lambda p=bad_path: verify_extended(p, W_sym, expected_method="symmetry"),
                    )

    print(f"[PASS] Hardening selftest: {len(checks)}/{len(checks)} negative controls rejected")
    return len(checks)


def main():
    parser = argparse.ArgumentParser(description="384-bit Arb verifier for Robin/Lagarias certificates.")
    default_cert_dir = Path(__file__).resolve().parent.parent / "certificates"
    parser.add_argument("--cert-dir", type=Path, default=default_cert_dir, help="Path to certificates directory")
    parser.add_argument("--selftest", action="store_true", help="Run strict JSON/type/bound negative-control self-tests only")
    args = parser.parse_args()
    cert_dir = args.cert_dir

    if args.selftest:
        run_hardening_selftest(cert_dir)
        return

    t0 = time.time()
    print(f"=== 384-BIT ARB VERIFICATION (python-flint, prec={ctx.prec}) ===")
    verify_sha256(cert_dir)
    check_primality_x0()

    print(f"C      = {C_CONST}")
    print(f"D0     = {D0_CONST}")
    print(f"D_all  = {D_ALL_CONST}")
    Q62 = compute_Q_k(62)
    print(f"Q_62   = {Q62}")

    check_buthe()

    r1c = validate_tier1_summary(
        verify_tier1(cert_dir / "cert_34free_compact.json"),
        {
            "cells": 3,
            "bins": 18,
            "u_cap": Fraction(209, 5),
            "M_cutoff": 2**34,
            "t_free": 34,
            "llN_lower": "17.791293",
        },
    )
    print(
        f"[PASS] Tier 1 Compact (34-free, u=41.8, M=2^34): cells={r1c['cells']}, bins={r1c['bins']}, "
        f"min_margin={r1c['min_margin']}, T_thresh={r1c['T_thresh']}, llN={r1c['llN']}"
    )

    r1f = validate_tier1_summary(
        verify_tier1(cert_dir / "cert_34free_frozen.json"),
        {
            "cells": 9,
            "bins": 35236,
            "u_cap": Fraction(8445959, 200000),
            "M_cutoff": 22735417297,
            "t_free": 34,
            "llN_lower": "17.977951",
        },
    )
    print(
        f"[PASS] Tier 1 Fine    (34-free, u=42.229795, M=22735417297): cells={r1f['cells']}, bins={r1f['bins']}, "
        f"min_margin={r1f['min_margin']}, T_thresh={r1f['T_thresh']}, llN={r1f['llN']}"
    )

    r2 = validate_extended_summary(
        verify_extended(cert_dir / "cert_45free_mellin_sym.json", W_sym, expected_method="symmetry"),
        {
            "method": "symmetry",
            "cells": 188,
            "bins": 24064,
            "u_cap": Fraction(269, 5),
            "M_cutoff": 41642879777121,
            "t_free": 45,
            "llN_lower": "23.002827",
        },
    )
    print(
        f"[PASS] Tier 2 Sym     (45-free, u=53.8, M=41642879777121): cells={r2['cells']}, bins={r2['bins']}, "
        f"min_sup_margin={r2['min_sup_margin']}, max_joint={r2['max_joint_paren']}, "
        f"far72={r2['far_paren_72']}, M_max={r2['M_max']}, llN={r2['llN']}"
    )

    a538 = A(269) / A(5)
    pure538 = (
        h_neg(eps_bound(a538), a538)
        + A_u(a538) * W_sym(a538)
        + B_ab(a538, None) / (a538 * S(a538))
        + ell(a538.exp())
    )
    M_pure43 = _require_finite_arb(A(1) / pure538, "M_pure43")
    assert_gt(M_pure43, A(2**43), "Pure 43-free at 53.8")
    print(f"[PASS] Tier 2 Pure 43-free (no simultaneous loss): 1/cost = {M_pure43} > 2^43 = {2**43}")

    tj = time.time()
    D_k = compute_jensen_D_k()
    w_sym_644 = W_sym(A(322) / A(5))
    w_jen_644 = W_jensen(A(322) / A(5), D_k)
    w_sym_72 = W_sym(A(72))
    w_jen_72 = W_jensen(A(72), D_k)
    ratio_644, ratio_72 = validate_jensen_ratios(w_sym_644 / w_jen_644, w_sym_72 / w_jen_72)
    print(
        f"[PASS] Lemmas 16-21 Jensen D_k computed in {time.time() - tj:.2f}s "
        f"(W_sym/W_jensen at u=64.4: {ratio_644}, at u=72: {ratio_72})"
    )

    r3 = validate_extended_summary(
        verify_extended(
            cert_dir / "cert_53free_mellin_jensen.json",
            lambda a: W_jensen(a, D_k),
            expected_method="jensen",
        ),
        {
            "method": "jensen",
            "cells": 87,
            "bins": 11136,
            "u_cap": Fraction(322, 5),
            "M_cutoff": 12175816685845571,
            "t_free": 53,
            "llN_lower": "27.606348",
        },
    )
    print(
        f"[PASS] Tier 3 Jensen  (53-free, u=64.4, M=12175816685845571): cells={r3['cells']}, bins={r3['bins']}, "
        f"min_sup_margin={r3['min_sup_margin']}, max_joint={r3['max_joint_paren']}, "
        f"far72={r3['far_paren_72']}, M_max={r3['M_max']}, llN={r3['llN']}"
    )

    print("\n=== HOSTILE NEGATIVE CONTROLS (6/6 MUST REJECT) ===")

    def expect_fail(name, condition, fn):
        try:
            fn()
        except RejectedInequality as exc:
            if exc.condition != condition:
                raise RuntimeError(f"{name}: expected failure of {condition}, got {exc}") from exc
            print(f"[PASS-REJECT] {name}: rejected ({exc})")
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    expect_fail(
        "NC1: Tier 3 M+1 (12175816685845572)",
        "Far test at 72 M*far < 1",
        lambda: verify_extended(
            cert_dir / "cert_53free_mellin_jensen.json",
            lambda a: W_jensen(a, D_k),
            M_override=12175816685845572,
            expected_method="jensen",
        ),
    )
    expect_fail(
        "NC2: Tier 2 M+1 (41642879777122)",
        "Joint cell 74 M*paren < 1",
        lambda: verify_extended(
            cert_dir / "cert_45free_mellin_sym.json",
            W_sym,
            M_override=41642879777122,
            expected_method="symmetry",
        ),
    )
    expect_fail(
        "NC3: Tier 1 35-free (M=2^35)",
        "Tier 1 M=34359738368 < T_thresh",
        lambda: verify_tier1(cert_dir / "cert_34free_frozen.json", M_override=2**35),
    )
    expect_fail(
        "NC4: Weakened PT height 3e11 on Tier 2",
        "Support cell 2 margin > 0",
        lambda: verify_extended(
            cert_dir / "cert_45free_mellin_sym.json",
            lambda a: W_sym(a, D_HSW(A(300000000000))),
            expected_method="symmetry",
        ),
    )
    expect_fail(
        "NC5: Corrupted bin coefficient c+0.01 on Tier 3",
        "bin 0 c_i nonincreasing",
        lambda: verify_extended(
            cert_dir / "cert_53free_mellin_jensen.json",
            lambda a: W_jensen(a, D_k),
            tamper_bin_c=True,
            expected_method="jensen",
        ),
    )
    expect_fail(
        "NC6: Unrepaired Buthe lower endpoint 1423",
        "Buthe upper before p=1427",
        lambda: check_buthe(1423),
    )

    run_hardening_selftest(cert_dir)
    print(f"\nALL 4 CERTIFICATES + 6/6 NEGATIVE CONTROLS PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
