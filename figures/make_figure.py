#!/usr/bin/env python3
"""
Generate the 3-panel summary figure for the unconditional Robin and Lagarias
three-tier bounds using historical benchmarks and 384-bit Arb evaluations.

Uses Matplotlib, NumPy and Pillow. Imports the 202 FKS Table 2 & 3 knots directly
from verification/verify_all.py and writes figures/fig1_track_a1_robin_breakthrough.png
under 150,000 bytes via crisp 256-color palette optimization.
"""
import io
import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from PIL import Image
from flint import arb, ctx

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verification"))
import verify_all as va

ctx.prec = 384

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.8,
    "axes.titlesize": 11.2,
    "axes.titleweight": "bold",
    "axes.labelsize": 10.2,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "figure.facecolor": "white",
    "axes.facecolor": "#fcfcfd",
})


def to_f(x: arb) -> float:
    return float(x.mid())


def main():
    knots = [j for j, _ in va.FKS_ROWS]
    rows = {j: val for j, val in va.FKS_ROWS}
    u0 = va.u0
    h_star = va.h_star
    pi = va.PI
    C_expl = va.C_CONST
    D0 = va.D0_CONST

    Q_59 = va.compute_Q_k(59)
    Q_62 = va.compute_Q_k(62)

    def eps_pt(u: arb) -> arb:
        if u < h_star:
            return arb("1.95") / va.S(u)
        if u < arb(58):
            return (u * u) / (8 * pi * va.S(u))
        k_use = max(k for k in knots if arb(k) <= u)
        return arb(rows[k_use])

    def suE_frozen(u: arb, k: int) -> arb:
        kv = arb(k)
        Qk = Q_59 if k == 59 else Q_62
        bm = [(3, arb(1)), (4, arb("0.95")), (5, arb(1)), (6, kv / va.LOG2)]
        scale = u * va.S(u)
        term_sq = (arb(2) - arb(2) / u + arb(8) / (u * u)) - scale * va.G_fn(kv)
        term_hi = sum(
            b * (arb(m) / arb(m - 1)) * (-(arb(1) / 2 - arb(1) / m) * u).exp()
            for m, b in bm
        )
        term_C = C_expl * (arb(5) - arb(1) / u + arb(12) / (u * u)) - scale * C_expl * va.R_fn(kv)
        rem_inner = (
            va.h_neg(eps_pt(u), u)
            + va.U_fn(kv, D0)
            + D0 * (va.H2_fn(kv) - va.H2_fn(u))
            + Qk
            + D0 * (arb(1) + arb(1) / u) / u
        )
        return term_sq + term_hi + term_C + scale * rem_inner

    def E_tail_frozen(u: arb, k: int) -> arb:
        kv = arb(k)
        Qk = Q_59 if k == 59 else Q_62
        if u >= kv:
            return va.h_neg(arb(rows[k]), kv) + Qk
        bm = [(3, arb(1)), (4, arb("0.95")), (5, arb(1)), (6, kv / va.LOG2)]
        e_mid = (
            va.h_neg(eps_pt(u), u)
            + va.G_fn(u)
            - va.G_fn(kv)
            + sum(b * (va.I_m_fn(m, u) - va.I_m_fn(m, kv)) for m, b in bm)
            + va.U_fn(u, D0)
            + va.U_fn(kv, D0)
            + C_expl * (va.R_fn(u) - va.R_fn(kv))
            + D0 * (va.H2_fn(kv) - va.H2_fn(u))
            + Qk
        )
        e_far = va.h_neg(arb(rows[k]), kv) + Qk
        return va.max_arb(e_mid, e_far)

    print("Computing Jensen D_k in 384-bit Arb...")
    D_k = va.compute_jensen_D_k()

    def sym_remote(u: arb) -> arb:
        return va.h_neg(va.eps_bound(u), u) + va.A_u(u) * va.W_sym(u)

    def jensen_remote(u: arb) -> arb:
        return va.h_neg(va.eps_bound(u), u) + va.A_u(u) * va.W_jensen(u, D_k)

    def multibin_loss(u: arb) -> arb:
        d_v = arb("0.999")
        r = arb("1.395")
        b_top = arb(1000)
        L = d_v * d_v * r
        ratio = b_top / r
        for j in range(1, 129):
            w = arb("1.395") * (ratio.log() * arb(j) / 128).exp()
            c = arb("0.999999") / (arb(1) / 2 + w.log() / u)
            cap_c = d_v * arb("1.395") ** 2
            c = va.min_arb(c, cap_c)
            L += d_v * c * (1 / r - 1 / w)
            r = w
        return va.min_arb(L, 3 * d_v)

    u538 = arb("53.8")
    ll_t2 = (u538 + (arb(1) - va.eps_bound(u538)).log() - va.LOG10.log()) / va.LOG10
    ll_mp21 = (u0 + (arb(1) - arb("1.95") / arb(va.X0).sqrt()).log() - va.LOG10.log()) / va.LOG10

    # --- Panel B data ---
    u_grid_b = np.concatenate([
        np.linspace(to_f(u0), 43.0, 48),
        np.linspace(43.5, 55.0, 38),
        np.linspace(55.5, 65.5, 38),
    ])
    loss_b, ibp59_b, ibp62_b, sym_b, jen_b = [], [], [], [], []
    for uv in u_grid_b:
        ua = arb(f"{uv:.6f}")
        loss_b.append(to_f(multibin_loss(ua)))
        ibp59_b.append(to_f(suE_frozen(ua, 59)) if uv <= 45.0 else np.nan)
        ibp62_b.append(to_f(suE_frozen(ua, 62)) if uv <= 45.5 else np.nan)
        sc = ua * va.S(ua)
        base = va.B_ab(ua, ua)
        sym_b.append(to_f(base + sc * sym_remote(ua)) if uv <= 56.5 else np.nan)
        jen_b.append(to_f(base + sc * jensen_remote(ua)))

    y_32 = to_f(suE_frozen(arb(39), 59))
    y_34 = to_f(suE_frozen(arb("42.229795"), 62))
    y_45 = to_f(va.B_ab(u538, u538) + u538 * va.S(u538) * sym_remote(u538))
    u644 = arb("64.4")
    y_53 = to_f(va.B_ab(u644, u644) + u644 * va.S(u644) * jensen_remote(u644))

    # --- Panel C data ---
    u_grid_c = np.linspace(39.0, 75.0, 91)
    e_ibp59_c, e_ibp62_c = [], []
    e_sym_raw_c, e_sym_res_c = [], []
    e_jen_raw_c, e_jen_res_c = [], []
    for uv in u_grid_c:
        ua = arb(f"{uv:.6f}")
        e_ibp59_c.append(to_f(E_tail_frozen(ua, 59)) if uv <= 58.0 else np.nan)
        e_ibp62_c.append(to_f(E_tail_frozen(ua, 62)) if uv <= 61.0 else np.nan)
        sc = ua * va.S(ua)
        raw_s = sym_remote(ua) + va.B_ab(ua, None) / sc
        raw_j = jensen_remote(ua) + va.B_ab(ua, None) / sc
        e_sym_raw_c.append(to_f(raw_s))
        e_jen_raw_c.append(to_f(raw_j))
        if uv < 53.8:
            e_sym_res_c.append(np.nan)
        elif uv <= 72.0:
            surplus = multibin_loss(ua) - va.B_ab(ua, ua)
            r_s = sym_remote(ua) - surplus / sc + (-ua).exp() + va.ell(ua.exp())
            e_sym_res_c.append(to_f(r_s) if r_s.lower() > 0 else np.nan)
        else:
            r_s = sym_remote(ua) + va.B_ab(ua, None) / sc + va.ell(ua.exp())
            e_sym_res_c.append(to_f(r_s))

        if uv < 64.4:
            e_jen_res_c.append(np.nan)
        elif uv <= 72.0:
            surplus = multibin_loss(ua) - va.B_ab(ua, ua)
            r_j = jensen_remote(ua) - surplus / sc + (-ua).exp() + va.ell(ua.exp())
            e_jen_res_c.append(to_f(r_j) if r_j.lower() > 0 else np.nan)
        else:
            r_j = jensen_remote(ua) + va.B_ab(ua, None) / sc + va.ell(ua.exp())
            e_jen_res_c.append(to_f(r_j))

    # --- Assemble 3-panel figure ---
    fig, axes = plt.subplots(1, 3, figsize=(18.2, 5.7))
    fig.subplots_adjust(wspace=0.31)

    # Panel A
    ax = axes[0]
    labels_a = [
        "Axler\n2023",
        "teal-sea\n2026",
        "Lyle\n2026",
        "Tier 1\n(fine Arb)",
        "Tier 2\n(Sym)",
        "Tier 3\n(Jensen)",
    ]
    tfree_vals = [21, 25, 32, 34, 45, 53]
    M_vals = [2**21, 42709615, 4991830819, 22735417297, 41642879777121, 12175816685845571]
    log10_M = [math.log10(m) for m in M_vals]
    llN_idx = [2, 3, 4, 5]
    llN_vals = [16.575269, 17.977951, to_f(ll_t2), 27.606348]

    x_pos = np.arange(len(labels_a))
    bar_colors = ["#8d99ae", "#6c7a89", "#4a5568", "#2563eb", "#0d9488", "#b91c1c"]
    bars = ax.bar(
        x_pos, tfree_vals, width=0.73, color=bar_colors,
        edgecolor="#1f2933", linewidth=0.8, alpha=0.90, zorder=3,
    )
    for bar, tv in zip(bars, tfree_vals):
        y_lbl = tv - 6.8 if tv == 45 else tv - 2.6
        ax.text(
            bar.get_x() + bar.get_width() / 2, y_lbl, f"{tv}-free",
            ha="center", va="top", fontsize=7.2, fontweight="bold", color="white", zorder=4,
        )

    ax.set_xticks(x_pos)
    ax.set_xticklabels(labels_a, fontsize=8.4)
    ax.set_ylabel("t-free exponent (t)", color="#1f2933", fontweight="bold")
    ax.set_ylim(0, 64)
    ax.set_title("A. Selected bounds and the teal-sea candidate")

    ax_r = ax.twinx()
    ax_r.grid(False)
    l1 = ax_r.plot(
        x_pos, log10_M, "D--", color="#d97706", markersize=6.2, linewidth=1.7,
        markeredgecolor="white", markeredgewidth=0.7, label="log10(M) valuation cutoff", zorder=5,
    )
    l2 = ax_r.plot(
        llN_idx, llN_vals, "o-", color="#4c1d95", markersize=6.8, linewidth=1.9,
        markeredgecolor="white", markeredgewidth=0.7, label="log10(log10 N), rounded", zorder=6,
    )
    ax_r.axhline(to_f(ll_mp21), color="#6b7280", linestyle=":", linewidth=1.1, zorder=2)
    ax_r.text(
        -0.38, to_f(ll_mp21) + 0.55, f"Morrill-Platt (2021): {to_f(ll_mp21):.2f}",
        fontsize=7.3, color="#374151",
        bbox=dict(boxstyle="round,pad=0.16", facecolor="white", edgecolor="none", alpha=0.85),
    )
    for xi, lm in zip(x_pos, log10_M):
        ax_r.text(
            xi, lm - 1.25, f"{lm:.1f}", ha="center", va="top", fontsize=7.3,
            color="#92400e", fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.85),
            zorder=7,
        )
    for xi, llv in zip(llN_idx, llN_vals):
        ax_r.text(
            xi, llv + 0.95, f"{llv:.2f}", ha="center", va="bottom", fontsize=7.6,
            color="#4c1d95", fontweight="bold",
            bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.88),
            zorder=7,
        )
    ax_r.set_ylabel("log10(M) and log10(log10 N)", color="#4c1d95", fontweight="bold")
    ax_r.set_ylim(0, 33)
    ax_r.legend(handles=l1 + l2, loc="upper left", frameon=True, facecolor="white", framealpha=0.94)

    ax.text(0.5, -0.12, "Fine Arb: M = 22,735,417,297, log10(log10 N) > 17.977951",
            ha="center", va="top", transform=ax.transAxes, fontsize=8.1, color="#1e40af")

    # Panel B
    ax = axes[1]
    ax.plot(u_grid_b, loss_b, "-", color="#15803d", linewidth=2.4, label="Multi-bin exponent loss L(u)", zorder=5)
    ax.plot(u_grid_b, ibp59_b, "--", color="#6b7280", linewidth=1.6, label="IBP B=e^59 (32-free, 1-bin ceiling)")
    ax.plot(u_grid_b, ibp62_b, "-.", color="#2563eb", linewidth=1.8, label="IBP B=e^62 (34-free ceiling)")
    ax.plot(u_grid_b, sym_b, "-", color="#0d9488", linewidth=2.0, label="Mellin + Symmetry (45-free)")
    ax.plot(u_grid_b, jen_b, "-", color="#b91c1c", linewidth=2.2, label="Mellin + Jensen (53-free)")

    ax.hlines(2.356255, 37.2, 40.8, colors="#4b5563", linestyles=":", linewidth=1.4, zorder=4)

    crossovers = [
        (39.0, y_32, "32-free (u=39.0)\n[1-bin L=2.356]", "#4b5563", (-58, 22)),
        (42.229795, y_34, "34-free\n(u=42.23)", "#2563eb", (8, -28)),
        (53.8, y_45, "45-free\n(u=53.8)", "#0d9488", (-52, 14)),
        (64.4, y_53, "53-free\n(u=64.4)", "#b91c1c", (-56, -26)),
    ]
    for uc, yc, txt, col, ofs in crossovers:
        ax.axvline(uc, color=col, linestyle=":", alpha=0.50, linewidth=1.0)
        ax.plot(uc, yc, "o", color=col, markersize=6.2, markeredgecolor="white", zorder=6)
        ax.annotate(
            txt, xy=(uc, yc), xytext=ofs, textcoords="offset points",
            fontsize=7.7, fontweight="bold", color=col,
            bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor=col, alpha=0.90, lw=0.6),
            arrowprops=dict(arrowstyle="->", color=col, lw=0.9),
        )

    ax.set_xlim(31.0, 65.5)
    ax.set_ylim(1.95, 3.30)
    ax.set_xlabel("Log cutoff u = log(x)")
    ax.set_ylabel("Normalized excess s*u*E(x) vs loss")
    ax.set_title("B. Normalized Bound vs Multi-Bin Exponent Loss")
    ax.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.94)

    # Panel C
    ax = axes[2]
    ax.semilogy(u_grid_c, e_ibp59_c, "--", color="#6b7280", linewidth=1.6, label="IBP B=e^59 tail E(u)")
    ax.semilogy(u_grid_c, e_ibp62_c, "-.", color="#2563eb", linewidth=1.8, label="IBP B=e^62 tail E(u)")
    ax.semilogy(u_grid_c, e_sym_raw_c, ":", color="#0d9488", linewidth=1.2, alpha=0.55)
    ax.semilogy(u_grid_c, e_sym_res_c, "-", color="#0d9488", linewidth=2.1, label="Mellin + Sym residual (u >= 53.8)")
    ax.semilogy(u_grid_c, e_jen_raw_c, ":", color="#b91c1c", linewidth=1.2, alpha=0.55)
    ax.semilogy(u_grid_c, e_jen_res_c, "-", color="#b91c1c", linewidth=2.2, label="Mellin + Jensen residual (u >= 64.4)")

    val_lines = [
        (32, "#6b7280", 39.0, 1.25),
        (34, "#2563eb", 42.23, 0.52),
        (45, "#0d9488", 53.8, 1.28),
        (53, "#b91c1c", 64.4, 1.28),
    ]
    for tv, col, uc, yfac in val_lines:
        vloss = -math.log1p(-(2.0 ** (-tv)))
        ax.axhline(vloss, color=col, linestyle=":", linewidth=1.1, alpha=0.85)
        ax.text(
            74.6, vloss * yfac, f"t={tv} (-log(1-2^-{tv}))", ha="right",
            va="bottom" if yfac > 1 else "top", fontsize=7.4, color=col, fontweight="bold",
        )
        ax.plot(uc, vloss, "*", color=col, markersize=9.2, markeredgecolor="black", markeredgewidth=0.4, zorder=7)

    ax.axvline(72.0, color="#374151", linestyle="--", alpha=0.50, linewidth=1.0)
    ax.text(
        71.6, 2.5e-12, "Joint test\nends at\nu = 72", ha="right", va="center", fontsize=7.4, color="#374151",
        bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="#9ca3af", alpha=0.90, lw=0.6),
    )
    ax.set_xlim(38.5, 75.2)
    ax.set_ylim(2e-18, 2e-9)
    ax.set_xlabel("Log cutoff u = log(x)")
    ax.set_ylabel("Tail excess / residual vs valuation loss")
    ax.set_title("C. Tail Excess vs Valuation Loss Crossovers")
    ax.legend(loc="lower left", frameon=True, facecolor="white", framealpha=0.94)

    fig.suptitle(
        "Robin and Lagarias bounds through 29 December 2026",
        fontsize=12.6, fontweight="bold", y=1.02,
    )

    out_path = REPO_ROOT / "figures" / "fig1_track_a1_robin_breakthrough.png"
    out_path.parent.mkdir(parents=True, exist_ok=True)

    # Render to buffer at 150 DPI, then quantize cleanly to 256-color indexed PNG for <= 150 KB crisp output
    buf = io.BytesIO()
    fig.savefig(buf, format="png", dpi=150, bbox_inches="tight")
    plt.close(fig)
    buf.seek(0)
    img = Image.open(buf).convert("RGB")
    img_q = img.quantize(colors=256, method=Image.Quantize.FASTOCTREE, dither=Image.Dither.NONE)
    img_q.save(out_path, format="PNG", optimize=True, compress_level=9)
    size = out_path.stat().st_size
    print(f"Saved {out_path.name} ({size} bytes, {img.size[0]}x{img.size[1]} px)")
    assert size <= 150_000, f"Figure exceeds 150,000 bytes: {size}"


if __name__ == "__main__":
    main()
