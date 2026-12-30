"""Theorem 11 interval checks for the relaxed frozen tests, separate from the JSON mesh."""
from verify_all import A, S, X0, E_k_frozen, Z_k_frozen, compute_Q_k, min_arb

START = A("42.229795")
LOW = A("42.2298215984872975669")
HIGH = A("42.229821598487297573")
END = A("42.229822")
Q = {k: compute_Q_k(k) for k in range(59, 88)}
GRID = 10**35


def D(u, r):
    return 1 - A("1.95") / (r * S(u)).sqrt()


def g(u, r):
    return A(1) / 2 + r.log() / u


def crossing(u):
    """Consecutive multiples of 10^-35 strictly bracketing the root."""
    lo, hi = GRID, 2 * GRID
    while hi - lo > 1:
        mid = (lo + hi) // 2
        r = A(mid) / GRID
        value = D(u, r) * r**2 * g(u, r)
        if value < 1:
            lo = mid
        else:
            assert value > 1
            hi = mid
    return A(lo) / GRID, A(hi) / GRID


def envelope(u, r, d, b, factor):
    # Substitute w = u/2 + log(t) in the integral of 1/(t^2 g_u(t)).
    def E1(t):
        return -(-u / 2 - t.log()).ei()

    return d**2 * r + d * factor * u * S(u) * (E1(r) - E1(b))


def threshold(k, u):
    cost = E_k_frozen(k, u, Q[k])
    return 1 / (1 - (1 - A(1) / X0) * (-cost).exp())


def main():
    for i in range(32):
        a = START + i * (END - START) / 32
        u = a.union(START + (i + 1) * (END - START) / 32)
        z = Z_k_frozen(62, u, u, Q[62])
        assert all(z < Z_k_frozen(k, u, u, Q[k]) for k in Q if k != 62)
        assert 2 < z < 3 and 3 * D(u, A(1)) > z
        assert D(u, A(1)) * g(u, A(1)) < 1 < 4 * D(u, A(2)) * g(u, A(2))
        scale = 1 + 3 / S(u)
        assert D(u, A(2)) * scale * (1 + scale.log() / u) < 1
        assert S(u)**2 < 10**19

    z = Z_k_frozen(62, HIGH, HIGH, Q[62])
    _, r = crossing(HIGH)
    upper_gap = envelope(HIGH, r, D(HIGH, r), S(HIGH) - A("1.95") - z, 1) - z
    assert upper_gap < A("-2.52e-19")

    # On [a,v] use a for the mesh and missing-prime test, v for the size ceiling.
    a = START
    min_gap = None
    for _ in range(42):
        v = (a + HIGH) / 2
        z = Z_k_frozen(62, a, v, Q[62])
        r, _ = crossing(a)
        d = D(a, r) - A(1) / GRID
        b = S(a) - A("1.95") - z - A(1) / GRID
        factor = d * r**2 * g(a, r)
        assert 0 < factor < 1 and 3 * d > z
        assert 1427 < r * S(a) and r < b and b * S(v) < 10**19
        assert b + z < S(a) - A("1.95")
        gap = envelope(a, r, d, b, factor) - z
        assert gap > A("1.38e-18")
        min_gap = gap if min_gap is None else min_arb(min_gap, gap)
        a = v
    assert LOW < a < HIGH
    lower = threshold(62, LOW)
    optimum = int(lower.floor().unique_fmpz())
    assert optimum == 22735671416 and lower > optimum + A("0.200")
    assert all(threshold(k, HIGH) < optimum + A("0.201") for k in Q)
    print(f"[PASS] 29 knots on 32 intervals, upper gap={upper_gap}")
    print(f"[PASS] 42 lower cells, minimum gap={min_gap}")
    print(f"[PASS] Theorem 11 relaxed frozen optimum M={optimum}")


if __name__ == "__main__":
    main()
