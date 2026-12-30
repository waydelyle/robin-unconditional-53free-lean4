#!/usr/bin/env python3
"""
Standalone 384-bit python-flint (Arb) verifier for the unconditional
three-tier Robin and Lagarias certificates (34-free, 45-free, 53-free).

Audits from scratch (no optimized Python allowed):
  - Primality of x0 = 29,996,208,012,611 via a deterministic Lucas chain
  - Repaired Buthe range [1427, 10^19] (sieve through 10^7 + Buthe Lemma 1 ranges)
  - Published constants C, D_HSW(3e12), D_all = D_HSW(3000175332800), FKS Q_62
  - Tier 1 (34-free): cert_34free_compact.json and cert_34free_frozen.json
  - Tier 2 (45-free, direct Mellin + symmetry): cert_45free_mellin_sym.json
    (plus pure 43-free check without simultaneous loss)
  - Tier 3 (53-free, direct Mellin + mollified Jensen + simultaneous loss):
    cert_53free_mellin_jensen.json
  - Six hostile negative controls (all 6 must be rejected)

All 202 FKS table entries are transcribed directly from Fiori, Kadiri, and
Swidinsky (2023), arXiv:2206.12557v2 (Tables 2 and 3, pp. 16-17).
"""
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import time
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O; assertions are required for verification.")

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


def A(val):
    r = arb(val)
    assert r.is_finite(), f"Non-finite arb from {val}"
    return r


def Q(pair):
    """Exact rational from [num, den] or integer."""
    if isinstance(pair, int):
        return A(pair)
    num, den = pair
    assert isinstance(num, int) and isinstance(den, int) and den > 0
    return A(num) / A(den)


def arb_lo(x):
    """Strict finite lower endpoint of arb ball."""
    assert x.is_finite(), f"Indeterminate/infinite arb: {x}"
    return x.lower()


def arb_hi(x):
    """Strict finite upper endpoint of arb ball."""
    assert x.is_finite(), f"Indeterminate/infinite arb: {x}"
    return x.upper()


class RejectedInequality(AssertionError):
    """An interval proves a violation, as distinct from an inconclusive test."""

    def __init__(self, condition, difference):
        self.condition = condition
        super().__init__(f"{condition}: diff={difference}")


def assert_gt(a, b, msg=""):
    d = a - b
    if d.is_finite() and d <= 0:
        raise RejectedInequality(msg, d)
    assert d.is_finite() and d > 0, f"FAILED strict inequality ({msg}): diff={d}"


def assert_ge(a, b, msg=""):
    d = a - b
    if d.is_finite() and d < 0:
        raise RejectedInequality(msg, d)
    assert d.is_finite() and arb_lo(d) >= 0, f"FAILED >= inequality ({msg}): diff={d}"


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
    def is_prime_small(p):
        if p < 2:
            return False
        d = 2
        while d * d <= p:
            if p % d == 0:
                return False
            d += 1
        return True

    def verify_lucas(n, root, factors):
        m = n - 1
        for q in factors:
            assert m % q == 0
            while m % q == 0:
                m //= q
        assert m == 1, f"Unfactored cofactor {m}"
        assert pow(root, n - 1, n) == 1
        for q in factors:
            assert pow(root, (n - 1) // q, n) != 1
        return True

    assert is_prime_small(311)
    assert is_prime_small(1867)
    assert is_prime_small(32191)
    assert verify_lucas(601005971, 2, [2, 5, 1867, 32191])
    assert verify_lucas(X0, 6, [2, 5, 7, 23, 31, 601005971])
    print(f"[PASS] x0 = {X0} certified prime via deterministic Lucas chain")


# ============================================================
# 2. Repaired Buthe range [1427, 10^19]
# ============================================================
def check_buthe(lower_endpoint=1427):
    N = 10_000_000
    sieve = bytearray(b"\x01") * (N + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, math.isqrt(N) + 1):
        if sieve[p]:
            sieve[p * p : N + 1 : p] = bytearray(len(range(p * p, N + 1, p)))
    primes = [i for i, v in enumerate(sieve) if v]
    assert len(primes) == 664579, f"Unexpected pi(10^7)={len(primes)}"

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
            assert A("1.961047") < regression < A("1.961048")
        if p > lower_endpoint:
            pre = (x - theta) / root
            assert_le(pre, upper, f"Buthe upper before p={p}")
            max_pre = pre if max_pre is None else max_arb(max_pre, pre)
        theta += x.log()
        post = (x - theta) / root
        assert_gt(post, lower, f"Buthe lower at p={p}")
        min_post = post if min_post is None else min_arb(min_post, post)

    assert_le((A(N) - theta) / A(N).sqrt(), upper, "Buthe terminal 10^7")
    assert regression is not None
    assert A("0.407864") < min_post < A("0.407865")
    assert A("1.937220") < max_pre < A("1.937221")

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

    print(f"[PASS] Buthe regression at x=1426.9: {regression} > 1.95")
    print(f"[PASS] Repaired Buthe [1427, 10^19]: pi(10^7)={len(primes)}, "
          f"min_post={min_post}, max_pre={max_pre}")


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
    return (a / A(2)).exp()


def ell(y):
    return -(A(1) - A(1) / y).log()


def K_HSW(v):
    return A("0.1038") * v.log() + A("0.2573") * v.log().log() + A("9.3675") + A("0.2") / v


def D_HSW(T):
    return ((T / (A(2) * PI)).log() + A(1)) / (PI * T) + (A(4) + A(1) / T.log()) * K_HSW(T) / (T * T)


C_CONST = A(2) + GAMMA_E - (A(4) * PI).log() + (A(2) * PI).log() / A(X0).sqrt()
D0_CONST = D_HSW(A(T0_HSW))
D_ALL_CONST = D_HSW(A(H_PT))


def max_arb(x, y):
    if x > y:
        return x
    if y > x:
        return y
    return x.union(y)


def min_arb(x, y):
    if x < y:
        return x
    if y < x:
        return y
    return x.union(y)


def eps_bound(a):
    e1 = A("1.95") / S(a)
    z = a if a > h_star else h_star
    assert_lt(A(58).exp(), A("2.169e25"), "e^58 < 2.169e25")
    e2 = (z * z) / (A(8) * PI * S(z))
    e3 = A("2.8393e-11")
    return max_arb(max_arb(e1, e2), e3)


def h_neg(eps, a):
    assert_lt(eps, A(1) - (-a).exp(), "eps < 1 - e^-a")
    return -eps / a - (A(1) + (A(1) - eps).log() / a).log()


def compute_Q_k(k):
    rows = [(j, A(val)) for j, val in FKS_ROWS if j >= k]
    assert rows[0][0] == k and rows[-1][0] == 10000
    tot = A(0)
    for idx in range(len(rows) - 1):
        j, eta = rows[idx]
        jp = rows[idx + 1][0]
        tot += eta * ((A(jp) / A(j)).log() + A(1) / A(j) - A(1) / A(jp))
    R_fks = A("5.5666305")
    w = A(2) * (A(10000) / R_fks).sqrt()
    tail = (A("121.0961") / A(4)) * (A(1) + A(1) / A(10000)) * (w * w + A(2) * w + A(2)) * (-w).exp()
    return tot + tail


def G_fn(v):
    return (-v / A(2)).exp() * (A(2) / v - A(2) / (v * v) + A(8) / (v**3))


def R_fn(v):
    return (-v / A(2)).exp() * (A(4) / v - A(2) / (v * v) + A(12) / (v**3))


def H2_fn(v):
    return A(2) * v.log() - A(3) / v - A(1) / (v * v)


def U_fn(v, D0=D0_CONST):
    return (C_CONST / S(v) + D0) * (A(1) + A(1) / v) / v


def I_m_fn(m, v):
    qm = A(1) - A(1) / A(m)
    return (-qm * v).exp() / (qm * v)


def E_k_frozen(k, a, Qk, D0=D0_CONST):
    kv = A(k)
    eta_k = [A(val) for j, val in FKS_ROWS if j == k][0]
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
    assert_lt(v, h_star, "Z_k requires v < h_*")
    kv = A(k)
    bm = [(3, A(1)), (4, A("0.95")), (5, A(1)), (6, kv / LOG2)]
    term_pow = sum(
        b / (A(1) - A(1) / A(m)) * (-(A(1) - A(1) / A(m) - A(1) / A(2)) * a).exp()
        for m, b in bm
    )
    return (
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
        )
    )


# ============================================================
# 4. Bin check (Lemma 4) + Derivative check (1)
# ============================================================
def verify_cell_bins(cell, a, b, below_hstar):
    d = Q(cell["d"])
    r0 = Q(cell["r0"])
    K_A = Q(cell["K_A"])
    bins = cell["bins"]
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
    prev_c = d * r0 * r0
    L = d * d * r0
    for idx, bn in enumerate(bins):
        lo_raw = bn["lo"]
        hi_raw = bn["hi"]
        if idx == 0:
            assert lo_raw == cell["r0"], "bin[0].lo != r0"
        else:
            assert lo_raw == bins[idx - 1]["hi"], f"bin[{idx}] discontinuity"
        e_lo = Q(lo_raw)
        e_hi = Q(hi_raw)
        c_i = Q(bn["c"])
        assert_lt(e_lo, e_hi, f"bin {idx} e_lo < e_hi")
        assert_gt(c_i, A(0), f"bin {idx} c_i > 0")
        assert_le(c_i, prev_c, f"bin {idx} c_i nonincreasing")
        assert_le(c_i, d * e_lo * e_lo, f"bin {idx} c_i <= d e_lo^2")
        assert_le(c_i * g_a(e_hi), A(1), f"bin {idx} c_i g_a(e_hi) <= 1")
        L += d * c_i * (A(1) / e_lo - A(1) / e_hi)
        prev_hi = e_hi
        prev_c = c_i

    b_mesh = prev_hi
    assert_le(A(2) * b_mesh, S(a), "2 b_mesh <= S(a)")
    assert_le(b_mesh * S(b), A(10**19), "b_mesh * S(b) <= 10^19")
    L_star = min_arb(L, d * K_A)
    return L_star, len(bins)


# ============================================================
# 5. Tier 1 Verification (Frozen)
# ============================================================
def verify_tier1(path, M_override=None, D0_override=None):
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    k = data["B_log"]
    u_cap = Q(data["u_cap"])
    M = M_override if M_override is not None else data["M_cutoff"]
    t_free = data["t_free"]
    D0 = D0_override if D0_override is not None else D0_CONST
    Qk = compute_Q_k(k)

    assert_ge(A(M), A(2**t_free), "M >= 2^t_free")
    assert_lt(u_cap, h_star, "u_cap < h_*")

    cells = data["cells"]
    min_margin = A(10**9)
    total_bins = 0
    for idx, cell in enumerate(cells):
        a = u0 if cell["u_lo"] == "u0" else Q(cell["u_lo"])
        b = Q(cell["u_hi"])
        if idx == 0:
            assert cell["u_lo"] == "u0"
        else:
            assert cell["u_lo"] == cells[idx - 1]["u_hi"], f"cell {idx} gap"
        assert_lt(a, b, f"cell {idx} a < b")
        L_star, nbins = verify_cell_bins(cell, a, b, below_hstar=True)
        total_bins += nbins
        Z = Z_k_frozen(k, a, b, Qk, D0)
        margin = L_star - Z
        assert_gt(margin, A(0), f"Tier 1 cell {idx} margin <= 0: {margin}")
        if margin < min_margin:
            min_margin = margin
    assert cells[-1]["u_hi"] == data["u_cap"], "last cell u_hi != u_cap"

    Ek = E_k_frozen(k, u_cap, Qk, D0)
    T_thresh = A(1) / (A(1) - (A(1) - A(1) / A(X0)) * (-Ek).exp())
    assert_lt(A(M), T_thresh, f"Tier 1 M={M} < T_thresh")

    eps_c = A("1.95") / S(u_cap)
    llN = (u_cap + (A(1) - eps_c).log() - LOG10.log()) / LOG10
    return {
        "cells": len(cells),
        "bins": total_bins,
        "min_margin": min_margin,
        "T_thresh": T_thresh,
        "llN": llN,
    }


# ============================================================
# 6. Tier 2 and Tier 3 Core (Lemmas 12-15, 16-22)
# ============================================================
def A_u(u):
    return (A(1) + A(1) / u) / u


def B_ab(a, b=None):
    if b is None:
        sq_poly = A(2)
    else:
        sq_poly = A(2) - A(2) / b + A(8) / (b * b)
    return (
        A("1.000001") * sq_poly
        + A("2.1") * (-a / A(6)).exp()
        + (A("1.4") / LOG2) * (A(4) / A(3)) * (a + A(1) + A(4) / A(3)) * (-a / A(4)).exp()
        + (C_CONST + A("0.000001")) * (A(1) + A(1) / a)
    )


def W_sym(a, D_all=D_ALL_CONST):
    return (A(1) + (-a).exp()) * D_all / A(2)


def compute_jensen_D_k(H_val=H_PT, D_all=D_ALL_CONST):
    """Implementation of Lemmas 16-20 in 384-bit Arb."""
    H = A(H_val)
    assert_gt(H / A(2) - A("1.35"), A("0.49") * H, "Lemma 16 lower imag")
    assert_lt((A("3.35") ** 2 + (A("2.5") * H + A("1.35")) ** 2).sqrt(), A(3) * H, "Lemma 16 |z| < 3V")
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
            L_ij = (norm_l2 * norm_l2 - A(1)) / A(2) + center_pen
            running_min = L_ij if running_min is None else min_arb(running_min, L_ij)
            L_star_tbl[(i, j)] = running_min

    s_r = [0]
    for r in range(1, 128):
        val = A(1000) * (A(1) - (PI * A(r) / A(128)).cos())
        sr = int(math.floor(float(arb_lo(val))))
        while not (arb_lo(val - A(sr)) >= 0):
            sr -= 1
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
        D_k[k] = best
    return D_k


def W_jensen(a, D_k, D_all=D_ALL_CONST):
    w = {k: (-A(1000 - k) * a / A(1000)).exp() for k in range(800, 1001)}
    tot = w[800] * D_all
    for k in range(800, 1000):
        tot += (w[k + 1] - w[k]) * D_k[k]
    return tot


def verify_extended(path, W_fn, M_override=None, tamper_bin_c=False):
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    u_cap = Q(data["u_cap"])
    M = M_override if M_override is not None else data["M_cutoff"]
    t_free = data["t_free"]
    assert_ge(A(M), A(2**t_free), "M >= 2^t_free")
    assert_lt(A(M), u_cap.exp(), "M < e^{u_cap}")

    cells = data["cells"]
    min_sup_margin = A(10**9)
    max_joint_paren = A(0)
    total_bins = 0
    seen_cap = False
    u_cap_frac = Fraction(data["u_cap"][0], data["u_cap"][1])
    for idx, cell in enumerate(cells):
        if tamper_bin_c and idx == 0:
            cell = json.loads(json.dumps(cell))
            cell["bins"][0]["c"] = [
                cell["bins"][0]["c"][0] + cell["bins"][0]["c"][1] // 100,
                cell["bins"][0]["c"][1],
            ]
        a = u0 if cell["u_lo"] == "u0" else Q(cell["u_lo"])
        b = Q(cell["u_hi"])
        b_frac = Fraction(cell["u_hi"][0], cell["u_hi"][1])
        if idx == 0:
            assert cell["u_lo"] == "u0"
        else:
            assert cell["u_lo"] == cells[idx - 1]["u_hi"], f"cell {idx} gap"
        assert_lt(a, b, f"cell {idx} a < b")
        below_hstar = bool(b < h_star)
        L_star, nbins = verify_cell_bins(cell, a, b, below_hstar=below_hstar)
        total_bins += nbins

        R_a = h_neg(eps_bound(a), a) + A_u(a) * W_fn(a)
        B_val = B_ab(a, b)

        if cell["u_hi"] == data["u_cap"]:
            seen_cap = True
        if b_frac <= u_cap_frac:
            margin = L_star - B_val - b * S(b) * R_a
            assert_gt(margin, A(0), f"Support cell {idx} margin > 0")
            if margin < min_sup_margin:
                min_sup_margin = margin
        else:
            assert_gt(L_star, B_val, f"Joint cell {idx} L_star <= B_ab")
            paren = R_a - (L_star - B_val) / (b * S(b)) + (-a).exp() + ell(a.exp())
            assert_lt(A(M) * paren, A(1), f"Joint cell {idx} M*paren < 1")
            if paren > max_joint_paren:
                max_joint_paren = paren

    assert seen_cap, "u_cap not an exact cell boundary"
    assert cells[-1]["u_hi"] == [72, 1], f"Last cell ends at {cells[-1]['u_hi']}, expected [72, 1]"

    a72 = A(72)
    R_72 = h_neg(eps_bound(a72), a72) + A_u(a72) * W_fn(a72)
    far_paren = R_72 + B_ab(a72, None) / (a72 * S(a72)) + ell(a72.exp())
    assert_lt(A(M) * far_paren, A(1), "Far test at 72 M*far < 1")

    max_cost = max_arb(max_joint_paren, far_paren)
    M_max = A(1) / max_cost
    eps_c = eps_bound(u_cap)
    llN = (u_cap + (A(1) - eps_c).log() - LOG10.log()) / LOG10
    return {
        "cells": len(cells),
        "bins": total_bins,
        "min_sup_margin": min_sup_margin,
        "max_joint_paren": max_joint_paren,
        "far_paren_72": far_paren,
        "M_max": M_max,
        "llN": llN,
    }


def verify_sha256(cert_dir: Path):
    for name, expected in EXPECTED_SHA256.items():
        path = cert_dir / name
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        assert digest == expected, f"SHA-256 mismatch for {name}: got {digest}, expected {expected}"
    print(f"[PASS] All 4 certificate SHA-256 digests verified")


def main():
    parser = argparse.ArgumentParser(description="384-bit Arb verifier for Robin/Lagarias certificates.")
    default_cert_dir = Path(__file__).resolve().parent.parent / "certificates"
    parser.add_argument("--cert-dir", type=Path, default=default_cert_dir, help="Path to certificates directory")
    args = parser.parse_args()
    cert_dir = args.cert_dir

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

    r1c = verify_tier1(cert_dir / "cert_34free_compact.json")
    print(
        f"[PASS] Tier 1 Compact (34-free, u=41.8, M=2^34): cells={r1c['cells']}, bins={r1c['bins']}, "
        f"min_margin={r1c['min_margin']}, T_thresh={r1c['T_thresh']}, llN={r1c['llN']}"
    )

    r1f = verify_tier1(cert_dir / "cert_34free_frozen.json")
    print(
        f"[PASS] Tier 1 Fine    (34-free, u=42.229795, M=22735417297): cells={r1f['cells']}, bins={r1f['bins']}, "
        f"min_margin={r1f['min_margin']}, T_thresh={r1f['T_thresh']}, llN={r1f['llN']}"
    )

    r2 = verify_extended(cert_dir / "cert_45free_mellin_sym.json", W_sym)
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
    M_pure43 = A(1) / pure538
    assert_gt(M_pure43, A(2**43), "Pure 43-free at 53.8")
    print(f"[PASS] Tier 2 Pure 43-free (no simultaneous loss): 1/cost = {M_pure43} > 2^43 = {2**43}")

    tj = time.time()
    D_k = compute_jensen_D_k()
    w_sym_644 = W_sym(A(322) / A(5))
    w_jen_644 = W_jensen(A(322) / A(5), D_k)
    w_sym_72 = W_sym(A(72))
    w_jen_72 = W_jensen(A(72), D_k)
    print(
        f"[PASS] Lemmas 16-21 Jensen D_k computed in {time.time() - tj:.2f}s "
        f"(W_sym/W_jensen at u=64.4: {w_sym_644 / w_jen_644}, at u=72: {w_sym_72 / w_jen_72})"
    )

    r3 = verify_extended(cert_dir / "cert_53free_mellin_jensen.json", lambda a: W_jensen(a, D_k))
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
        ),
    )
    expect_fail(
        "NC2: Tier 2 M+1 (41642879777122)",
        "Joint cell 74 M*paren < 1",
        lambda: verify_extended(
            cert_dir / "cert_45free_mellin_sym.json",
            W_sym,
            M_override=41642879777122,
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
        ),
    )
    expect_fail(
        "NC5: Corrupted bin coefficient c+0.01 on Tier 3",
        "bin 0 c_i nonincreasing",
        lambda: verify_extended(
            cert_dir / "cert_53free_mellin_jensen.json",
            lambda a: W_jensen(a, D_k),
            tamper_bin_c=True,
        ),
    )
    expect_fail(
        "NC6: Unrepaired Buthe lower endpoint 1423",
        "Buthe upper before p=1427",
        lambda: check_buthe(1423),
    )

    print(f"\nALL 4 CERTIFICATES + 6/6 NEGATIVE CONTROLS PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
