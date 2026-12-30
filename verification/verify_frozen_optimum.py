"""Theorem 11 interval checks for the relaxed frozen tests, separate from the JSON mesh."""
import argparse
import json
from flint import arb
from verify_all import (
    A,
    S,
    X0,
    E_k_frozen,
    Z_k_frozen,
    compute_Q_k,
    min_arb,
    max_arb,
    Q as parse_rational,
    _require,
    _require_int,
    _require_finite_arb,
    _reject_json_constant,
    _parse_json_float,
    _reject_duplicate_keys,
)

START = A("42.229795")
LOW = A("42.2298215984872975669")
HIGH = A("42.229821598487297573")
END = A("42.229822")
Q = {k: compute_Q_k(k) for k in range(59, 88)}
GRID = 10**35
EXPECTED_OPTIMUM = 22735671416

DEFAULT_PARAMS = {
    "start": "42.229795",
    "low": "42.2298215984872975669",
    "high": "42.229821598487297573",
    "end": "42.229822",
    "k_min": 59,
    "k_max": 87,
    "k_opt": 62,
    "n_intervals": 32,
    "n_lower_cells": 42,
    "grid": GRID,
    "expected_optimum": EXPECTED_OPTIMUM,
    "upper_gap_bound": "-2.52e-19",
    "lower_gap_bound": "1.38e-18",
    "lower_frac_margin": "0.200",
    "upper_frac_margin": "0.201",
}

PARAM_KEYS = frozenset(DEFAULT_PARAMS.keys())


def _parse_exact_arb(val, name):
    if isinstance(val, bool):
        raise ValueError(f"{name} cannot be bool: {val!r}")
    if isinstance(val, arb):
        return _require_finite_arb(val, name)
    if isinstance(val, (int, str)):
        return _require_finite_arb(A(val), name)
    if isinstance(val, (list, tuple)):
        return parse_rational(val, name=name)
    raise ValueError(f"{name} must be int, exact decimal string, [num, den], or finite arb; got {type(val).__name__}")


def loads_params_json(text):
    _require(isinstance(text, str), "Parameter JSON must be a string")
    raw = json.loads(
        text,
        parse_constant=_reject_json_constant,
        parse_float=_parse_json_float,
        object_pairs_hook=_reject_duplicate_keys,
    )
    return validate_parameters(raw)


def validate_parameters(raw):
    _require(isinstance(raw, dict), "Parameters must be a dict")
    _require(set(raw.keys()) == PARAM_KEYS, f"Unexpected parameter keys: {sorted(raw.keys())}")
    start = _parse_exact_arb(raw["start"], "start")
    low = _parse_exact_arb(raw["low"], "low")
    high = _parse_exact_arb(raw["high"], "high")
    end = _parse_exact_arb(raw["end"], "end")
    k_min = _require_int(raw["k_min"], "k_min", min_val=58, max_val=10000)
    k_max = _require_int(raw["k_max"], "k_max", min_val=k_min, max_val=10000)
    k_opt = _require_int(raw["k_opt"], "k_opt", min_val=k_min, max_val=k_max)
    n_intervals = _require_int(raw["n_intervals"], "n_intervals", min_val=1)
    n_lower_cells = _require_int(raw["n_lower_cells"], "n_lower_cells", min_val=1)
    grid = _require_int(raw["grid"], "grid", min_val=10)
    expected_optimum = _require_int(raw["expected_optimum"], "expected_optimum", min_val=1)
    upper_gap_bound = _parse_exact_arb(raw["upper_gap_bound"], "upper_gap_bound")
    lower_gap_bound = _parse_exact_arb(raw["lower_gap_bound"], "lower_gap_bound")
    lower_frac_margin = _parse_exact_arb(raw["lower_frac_margin"], "lower_frac_margin")
    upper_frac_margin = _parse_exact_arb(raw["upper_frac_margin"], "upper_frac_margin")

    _require(start < low < high < end, "Expected strict ordering start < low < high < end")
    _require(upper_gap_bound < A(0), "upper_gap_bound must be strictly negative")
    _require(lower_gap_bound > A(0), "lower_gap_bound must be strictly positive")
    _require(A(0) < lower_frac_margin < upper_frac_margin < A(1), "Invalid fractional threshold margins")

    return {
        "start": start,
        "low": low,
        "high": high,
        "end": end,
        "k_min": k_min,
        "k_max": k_max,
        "k_opt": k_opt,
        "n_intervals": n_intervals,
        "n_lower_cells": n_lower_cells,
        "grid": grid,
        "expected_optimum": expected_optimum,
        "upper_gap_bound": upper_gap_bound,
        "lower_gap_bound": lower_gap_bound,
        "lower_frac_margin": lower_frac_margin,
        "upper_frac_margin": upper_frac_margin,
    }


def D(u, r):
    _require_finite_arb(u, "D u")
    _require_finite_arb(r, "D r")
    return _require_finite_arb(1 - A("1.95") / (r * S(u)).sqrt(), "D(u, r)")


def g(u, r):
    _require_finite_arb(u, "g u")
    _require_finite_arb(r, "g r")
    return _require_finite_arb(A(1) / 2 + r.log() / u, "g(u, r)")


def crossing(u, grid=GRID):
    """Consecutive multiples of 1/grid strictly bracketing the root."""
    _require_finite_arb(u, "crossing u")
    _require_int(grid, "grid", min_val=10)
    lo, hi = grid, 2 * grid
    while hi - lo > 1:
        mid = (lo + hi) // 2
        r = A(mid) / grid
        value = _require_finite_arb(D(u, r) * r**2 * g(u, r), "crossing value")
        if value < 1:
            lo = mid
        else:
            _require(value > 1, f"Indeterminate crossing value at mid={mid}: {value}")
            hi = mid
    r_lo = _require_finite_arb(A(lo) / grid, "crossing r_lo")
    r_hi = _require_finite_arb(A(hi) / grid, "crossing r_hi")
    _require(r_lo < r_hi, "crossing endpoints must satisfy r_lo < r_hi")
    _require(
        D(u, r_lo) * r_lo**2 * g(u, r_lo) < 1 < D(u, r_hi) * r_hi**2 * g(u, r_hi),
        "crossing endpoints must strictly bracket 1",
    )
    return r_lo, r_hi


def envelope(u, r, d, b, factor):
    _require_finite_arb(u, "envelope u")
    _require_finite_arb(r, "envelope r")
    _require_finite_arb(d, "envelope d")
    _require_finite_arb(b, "envelope b")
    _require_finite_arb(factor, "envelope factor")

    # Substitute w = u/2 + log(t) in the integral of 1/(t^2 g_u(t)).
    def E1(t):
        return _require_finite_arb(-(-u / 2 - t.log()).ei(), "E1(t)")

    return _require_finite_arb(d**2 * r + d * factor * u * S(u) * (E1(r) - E1(b)), "envelope")


def threshold(k, u, q_table=Q):
    _require_int(k, "threshold k", min_val=58, max_val=10000)
    _require_finite_arb(u, "threshold u")
    cost = E_k_frozen(k, u, q_table[k])
    return _require_finite_arb(1 / (1 - (1 - A(1) / X0) * (-cost).exp()), "threshold")


def validate_results(res, params):
    _require(isinstance(res, dict), "Result must be a dict")
    expected_keys = {
        "n_knots",
        "n_intervals",
        "n_lower_cells",
        "upper_gap",
        "min_gap",
        "optimum",
        "lower_threshold",
        "max_upper_threshold",
    }
    _require(set(res.keys()) == expected_keys, f"Unexpected result keys: {sorted(res.keys())}")
    n_knots = _require_int(res["n_knots"], "n_knots", min_val=1)
    n_intervals = _require_int(res["n_intervals"], "n_intervals", min_val=1)
    n_lower_cells = _require_int(res["n_lower_cells"], "n_lower_cells", min_val=1)
    optimum = _require_int(res["optimum"], "optimum", min_val=1)
    upper_gap = _require_finite_arb(res["upper_gap"], "upper_gap")
    min_gap = _require_finite_arb(res["min_gap"], "min_gap")
    lower_threshold = _require_finite_arb(res["lower_threshold"], "lower_threshold")
    max_upper_threshold = _require_finite_arb(res["max_upper_threshold"], "max_upper_threshold")

    _require(
        n_knots == params["k_max"] - params["k_min"] + 1,
        f"n_knots={n_knots} mismatch",
    )
    _require(n_intervals == params["n_intervals"], f"n_intervals={n_intervals} mismatch")
    _require(n_lower_cells == params["n_lower_cells"], f"n_lower_cells={n_lower_cells} mismatch")
    _require(upper_gap < params["upper_gap_bound"], f"upper_gap check failed: {upper_gap}")
    _require(min_gap > params["lower_gap_bound"], f"min_gap check failed: {min_gap}")
    _require(
        optimum == params["expected_optimum"],
        f"optimum={optimum} != expected {params['expected_optimum']}",
    )
    _require(
        lower_threshold > optimum + params["lower_frac_margin"],
        f"lower_threshold check failed: {lower_threshold}",
    )
    _require(
        max_upper_threshold < optimum + params["upper_frac_margin"],
        f"max_upper_threshold check failed: {max_upper_threshold}",
    )
    return res


def verify_frozen_optimum(params=None):
    cfg = validate_parameters(DEFAULT_PARAMS if params is None else params)
    start = cfg["start"]
    low = cfg["low"]
    high = cfg["high"]
    end = cfg["end"]
    k_opt = cfg["k_opt"]
    grid = cfg["grid"]
    n_intervals = cfg["n_intervals"]
    n_lower_cells = cfg["n_lower_cells"]

    if cfg["k_min"] == 59 and cfg["k_max"] == 87:
        q_table = Q
    else:
        q_table = {k: compute_Q_k(k) for k in range(cfg["k_min"], cfg["k_max"] + 1)}

    for i in range(n_intervals):
        a = start + i * (end - start) / n_intervals
        u = a.union(start + (i + 1) * (end - start) / n_intervals)
        z = Z_k_frozen(k_opt, u, u, q_table[k_opt])
        _require(
            all(z < Z_k_frozen(k, u, u, q_table[k]) for k in q_table if k != k_opt),
            f"Knot {k_opt} not strictly minimal on interval {i}",
        )
        _require(2 < z < 3 and 3 * D(u, A(1)) > z, f"Bounds on z failed on interval {i}")
        _require(
            D(u, A(1)) * g(u, A(1)) < 1 < 4 * D(u, A(2)) * g(u, A(2)),
            f"Crossing sign bracket failed on interval {i}",
        )
        scale = 1 + 3 / S(u)
        _require(
            D(u, A(2)) * scale * (1 + scale.log() / u) < 1,
            f"Derivative check failed on interval {i}",
        )
        _require(S(u) ** 2 < 10**19, f"S(u)^2 < 10^19 failed on interval {i}")

    z = Z_k_frozen(k_opt, high, high, q_table[k_opt])
    _, r = crossing(high, grid=grid)
    upper_gap = _require_finite_arb(
        envelope(high, r, D(high, r), S(high) - A("1.95") - z, A(1)) - z,
        "upper_gap",
    )
    _require(upper_gap < cfg["upper_gap_bound"], f"upper_gap={upper_gap} not < {cfg['upper_gap_bound']}")

    # On [a,v] use a for the mesh and missing-prime test, v for the size ceiling.
    a = start
    min_gap = None
    for idx in range(n_lower_cells):
        v = (a + high) / 2
        z = Z_k_frozen(k_opt, a, v, q_table[k_opt])
        r, _ = crossing(a, grid=grid)
        d = D(a, r) - A(1) / grid
        b = S(a) - A("1.95") - z - A(1) / grid
        factor = d * r**2 * g(a, r)
        _require(0 < factor < 1 and 3 * d > z, f"Lower cell {idx} factor/d check failed")
        _require(
            1427 < r * S(a) and r < b and b * S(v) < 10**19,
            f"Lower cell {idx} domain check failed",
        )
        _require(b + z < S(a) - A("1.95"), f"Lower cell {idx} missing-prime check failed")
        gap = _require_finite_arb(envelope(a, r, d, b, factor) - z, f"lower cell {idx} gap")
        _require(gap > cfg["lower_gap_bound"], f"Lower cell {idx} gap={gap} not > {cfg['lower_gap_bound']}")
        min_gap = gap if min_gap is None else min_arb(min_gap, gap)
        a = v

    _require(min_gap is not None, "No lower cells verified")
    _require(low < a < high, f"Terminal endpoint a={a} not strictly in (LOW, HIGH)")
    lower = threshold(k_opt, low, q_table=q_table)
    optimum = _require_int(int(lower.floor().unique_fmpz()), "optimum", min_val=1)
    _require(
        optimum == cfg["expected_optimum"] and lower > optimum + cfg["lower_frac_margin"],
        f"Optimum check failed: optimum={optimum}, lower={lower}",
    )

    max_upper_threshold = None
    for k in q_table:
        t_val = threshold(k, high, q_table=q_table)
        _require(
            t_val < optimum + cfg["upper_frac_margin"],
            f"Upper threshold check failed for k={k}: {t_val}",
        )
        max_upper_threshold = t_val if max_upper_threshold is None else max_arb(max_upper_threshold, t_val)

    return validate_results(
        {
            "n_knots": len(q_table),
            "n_intervals": n_intervals,
            "n_lower_cells": n_lower_cells,
            "upper_gap": upper_gap,
            "min_gap": min_gap,
            "optimum": optimum,
            "lower_threshold": lower,
            "max_upper_threshold": max_upper_threshold,
        },
        cfg,
    )


def run_selftest():
    """-O-safe negative controls for JSON parsing, parameter/result validation, and bounds."""
    rejected = []

    def expect_value_error(label, fn):
        try:
            fn()
        except ValueError:
            rejected.append(label)
            return
        raise RuntimeError(f"SELFTEST FAILED TO REJECT: {label}")

    base_json = json.dumps(DEFAULT_PARAMS)
    # Valid baseline JSON parses cleanly
    parsed = loads_params_json(base_json)
    _require(parsed["expected_optimum"] == EXPECTED_OPTIMUM, "Baseline JSON optimum mismatch")

    # 1. Strict JSON rejections
    for label, mutated in [
        ("JSON NaN", base_json.replace(str(EXPECTED_OPTIMUM), "NaN", 1)),
        ("JSON Infinity", base_json.replace(str(EXPECTED_OPTIMUM), "Infinity", 1)),
        ("JSON -Infinity", base_json.replace(str(EXPECTED_OPTIMUM), "-Infinity", 1)),
        ("JSON float overflow 1e999", base_json.replace(str(EXPECTED_OPTIMUM), "1e999", 1)),
        ("JSON inexact float", base_json.replace('"42.229795"', "42.229795", 1)),
        ("JSON duplicate key", '{"k_opt": 62, ' + base_json.lstrip()[1:]),
    ]:
        _require(mutated != base_json, f"Mutation did not alter payload for {label}")
        expect_value_error(label, lambda m=mutated: loads_params_json(m))

    # 2. Strict boolean and non-finite parameter rejections
    expect_value_error(
        "bool expected_optimum",
        lambda: validate_parameters({**DEFAULT_PARAMS, "expected_optimum": True}),
    )
    expect_value_error(
        "bool n_intervals",
        lambda: validate_parameters({**DEFAULT_PARAMS, "n_intervals": True}),
    )
    expect_value_error(
        "bool start",
        lambda: validate_parameters({**DEFAULT_PARAMS, "start": True}),
    )
    expect_value_error(
        "bool rational start",
        lambda: validate_parameters({**DEFAULT_PARAMS, "start": [True, 1]}),
    )
    expect_value_error(
        "NaN arb start",
        lambda: validate_parameters({**DEFAULT_PARAMS, "start": arb("nan")}),
    )
    expect_value_error(
        "Inf arb end",
        lambda: validate_parameters({**DEFAULT_PARAMS, "end": arb("inf")}),
    )
    expect_value_error(
        "string NaN upper_gap_bound",
        lambda: validate_parameters({**DEFAULT_PARAMS, "upper_gap_bound": "NaN"}),
    )

    # 3. Corrupted Theorem 11 bounds and optimum rejections (end-to-end under -O)
    expect_value_error(
        "wrong expected_optimum (+1)",
        lambda: verify_frozen_optimum({**DEFAULT_PARAMS, "expected_optimum": EXPECTED_OPTIMUM + 1}),
    )
    expect_value_error(
        "wrong expected_optimum (-1)",
        lambda: verify_frozen_optimum({**DEFAULT_PARAMS, "expected_optimum": EXPECTED_OPTIMUM - 1}),
    )
    expect_value_error(
        "impossible upper_gap_bound",
        lambda: verify_frozen_optimum({**DEFAULT_PARAMS, "upper_gap_bound": "-3.0e-19"}),
    )
    expect_value_error(
        "impossible lower_gap_bound",
        lambda: verify_frozen_optimum({**DEFAULT_PARAMS, "lower_gap_bound": "2.0e-18"}),
    )
    expect_value_error(
        "impossible lower_frac_margin",
        lambda: verify_frozen_optimum({**DEFAULT_PARAMS, "lower_frac_margin": "0.500"}),
    )
    expect_value_error(
        "corrupted high endpoint below root",
        lambda: verify_frozen_optimum(
            {**DEFAULT_PARAMS, "low": "42.229821598487297560", "high": "42.229821598487297566"}
        ),
    )

    # 4. Corrupted reported result object rejections
    valid_res = {
        "n_knots": 29,
        "n_intervals": 32,
        "n_lower_cells": 42,
        "upper_gap": A("-2.53e-19"),
        "min_gap": A("1.39e-18"),
        "optimum": EXPECTED_OPTIMUM,
        "lower_threshold": A(EXPECTED_OPTIMUM) + A("0.2005"),
        "max_upper_threshold": A(EXPECTED_OPTIMUM) + A("0.2006"),
    }
    validate_results(valid_res, parsed)
    expect_value_error(
        "corrupted result optimum",
        lambda: validate_results({**valid_res, "optimum": EXPECTED_OPTIMUM + 1}, parsed),
    )
    expect_value_error(
        "bool result optimum",
        lambda: validate_results({**valid_res, "optimum": True}, parsed),
    )
    expect_value_error(
        "non-finite result upper_gap",
        lambda: validate_results({**valid_res, "upper_gap": arb("nan")}, parsed),
    )
    expect_value_error(
        "corrupted result upper_gap >= bound",
        lambda: validate_results({**valid_res, "upper_gap": A("-2.50e-19")}, parsed),
    )
    expect_value_error(
        "corrupted result min_gap <= bound",
        lambda: validate_results({**valid_res, "min_gap": A("1.37e-18")}, parsed),
    )

    print(f"[PASS] Selftest: {len(rejected)}/{len(rejected)} negative controls rejected")
    return len(rejected)


def main():
    parser = argparse.ArgumentParser(description="Theorem 11 relaxed frozen optimum verifier.")
    parser.add_argument("--selftest", action="store_true", help="Run negative-control self-tests only")
    args = parser.parse_args()

    if args.selftest:
        run_selftest()
        return

    res = verify_frozen_optimum()
    print(f"[PASS] {res['n_knots']} knots on {res['n_intervals']} intervals, upper gap={res['upper_gap']}")
    print(f"[PASS] {res['n_lower_cells']} lower cells, minimum gap={res['min_gap']}")
    print(f"[PASS] Theorem 11 relaxed frozen optimum M={res['optimum']}")


if __name__ == "__main__":
    main()
