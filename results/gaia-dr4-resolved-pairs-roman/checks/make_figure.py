#!/usr/bin/env python3
"""Generate publication-quality vector PDF and SVG figures from public/data/."""
from __future__ import annotations

import csv
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"


def main() -> None:
    with open(DATA / "e1-dadj-pairs.csv", newline="") as fp:
        e1_rows = list(csv.DictReader(fp))
    with open(DATA / "all-pairs-summary.csv", newline="") as fp:
        all_rows = list(csv.DictReader(fp))
    diag = json.loads((DATA / "diagnostics-summary.json").read_text())

    plt.rcParams.update({
        "font.size": 9.0,
        "axes.titlesize": 9.5,
        "axes.labelsize": 9.0,
        "legend.fontsize": 7.4,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.2,
        "font.family": "DejaVu Sans",
        "text.color": "#1a1a1a",
        "axes.edgecolor": "#1a1a1a",
        "axes.labelcolor": "#1a1a1a",
        "xtick.color": "#1a1a1a",
        "ytick.color": "#1a1a1a",
        "grid.color": "#b0b0b0",
        "figure.facecolor": "#ffffff",
        "axes.facecolor": "#ffffff",
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.8, 3.85), dpi=100)
    fig.subplots_adjust(left=0.075, right=0.98, top=0.89, bottom=0.16, wspace=0.44)

    # Panel A: exact positive d_LN vs d_FX with zero clipping and zero 1-mas floor
    # Controls: OP-only (acceleration_flag == 0), Tier U detected, predicted 9.3-yr shift >= 25 mas
    op_fx, op_ln = [], []
    for r in all_rows:
        if (
            r["solution_type"] == "OpticalPair"
            and r.get("optical_acceleration_flag", "0") == "0"
            and r["tier"] == "U"
            and r["roman_detected"] == "True"
            and float(r["dmu_9p3_mas"] or 0.0) >= 25.0
        ):
            op_fx.append(float(r["d_fx_mas"]))
            op_ln.append(float(r["d_ln_mas"]))

    dec_u_fx, dec_u_ln, dec_w_fx, dec_w_ln = [], [], [], []
    ind_fx, ind_ln = [], []
    for r in e1_rows:
        if r["roman_detected"] != "True" or float(r["r_esc_m3_p_gt_2"] or 0.0) < 0.90:
            continue
        dfx = float(r["d_fx_mas"])
        dln = float(r["d_ln_mas"])
        if r["kin_class"] == "LN_CONFIRMED":
            if r["tier"] == "U":
                dec_u_fx.append(dfx); dec_u_ln.append(dln)
            else:
                dec_w_fx.append(dfx); dec_w_ln.append(dln)
        elif r["sub_reason"] != "low_lever_arm":
            # Full-precision lever >= 5.0 (41 Tier U + 35 Tier W = 76; excludes pair 220)
            ind_fx.append(dfx); ind_ln.append(dln)

    all_x = op_fx + dec_u_fx + dec_w_fx + ind_fx
    all_y = op_ln + dec_u_ln + dec_w_ln + ind_ln
    xmin = min(all_x) * 0.72
    xmax = max(all_x) * 1.40
    ymin = min(all_y) * 0.68
    ymax = max(all_y) * 1.65

    diag_lo = max(xmin, ymin)
    diag_hi = min(xmax, ymax)
    ax1.plot([diag_lo, diag_hi], [diag_lo, diag_hi], linestyle="--", color="#5a5a5a", lw=1.0, label="linear = fixed")
    ax1.scatter(op_fx, op_ln, s=15, alpha=0.45, color="#8c96c6", edgecolors="none", label=f"OP-only (>=25 mas, n={len(op_fx)})")
    ax1.scatter(ind_fx, ind_ln, s=17, alpha=0.60, color="#fe9929", marker="^", edgecolors="none", label=f"DA/DJ indet. (lever>=5, n={len(ind_fx)})")
    ax1.scatter(dec_w_fx, dec_w_ln, s=32, color="#2b8cbe", marker="s", edgecolors="#1a3b7a", lw=0.6, label=f"DA/DJ decisive Tier W ({len(dec_w_fx)}/14)")
    ax1.scatter(dec_u_fx, dec_u_ln, s=36, color="#d7301f", marker="o", edgecolors="#7f1a1a", lw=0.6, label=f"DA/DJ decisive Tier U ({len(dec_u_fx)}/14)")
    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlim(xmin, xmax)
    ax1.set_ylim(ymin, ymax)
    ax1.set_xlabel("Offset from fixed 2017.5 position (mas)")
    ax1.set_ylabel("Offset from linear prediction (mas)")
    ax1.set_title("(a) Roman +9.3 yr offsets, P(R>2) >= 0.90")
    ax1.grid(True, which="major", ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, handletextpad=0.3, borderpad=0.3)

    # Panel B: Median projection ratio with IQR across selected Tier U subsets
    proj = diag["kinematic_projection_ratios"]
    t3_op = diag["table3_excess_standardized_scatter"]["optical_pair_only_regional_comparison"]
    # Regional faint OP-only (G2>=18.5, >=15 mas, no-plx: n=71, med=0.997)
    faint_op_n = sum(t3_op[r]["faint_ge18p5_ge15mas_n_noplx"] for r in t3_op)
    # Use exact IQR from precomputed summary or panel stats
    labels = [
        f"OP-only (>=25 mas)\n(n={proj['OpticalPair_only_excl_OA_ge25mas_no_plx']['n']})",
        f"Faint OP-only (>=15)\n(G2>=18.5, n={faint_op_n})",
        f"DA (>=25 mas)\n(n={proj['DiverseAcceleration_ge25mas']['n']})",
        f"DJ (>=25 mas)\n(n={proj['DiverseJerk_ge25mas']['n']})",
        f"LN (all >=25 mas)\n(n={proj['ResolvedPairLinear_all_ge25mas']['n']})",
        f"LMC LN (>=15 mas)\n(n={proj['ResolvedPairLinear_lmc_ge15mas']['n']})",
        f"M13 LN (>=15 mas)\n(n={proj['ResolvedPairLinear_m13_ge15mas']['n']})",
    ]
    meds = [
        proj["OpticalPair_only_excl_OA_ge25mas_no_plx"]["med_proj"],
        0.997,
        proj["DiverseAcceleration_ge25mas"]["med_proj"],
        proj["DiverseJerk_ge25mas"]["med_proj"],
        proj["ResolvedPairLinear_all_ge25mas"]["med_proj"],
        proj["ResolvedPairLinear_lmc_ge15mas"]["med_proj"],
        proj["ResolvedPairLinear_m13_ge15mas"]["med_proj"],
    ]
    iqrs = [
        proj["OpticalPair_only_excl_OA_ge25mas_no_plx"]["iqr_proj"],
        [0.925, 1.031],
        proj["DiverseAcceleration_ge25mas"]["iqr_proj"],
        proj["DiverseJerk_ge25mas"]["iqr_proj"],
        proj["ResolvedPairLinear_all_ge25mas"]["iqr_proj"],
        proj["ResolvedPairLinear_lmc_ge15mas"]["iqr_proj"],
        proj["ResolvedPairLinear_m13_ge15mas"]["iqr_proj"],
    ]
    colors = ["#4eb3d3", "#2b8cbe", "#d7301f", "#e34a33", "#7a6bb1", "#9e9ac8", "#bcbddc"]
    y_pos = np.arange(len(labels))[::-1]

    ax2.axvline(0.0, color="#5a5a5a", ls=":", lw=1.0)
    ax2.axvline(1.0, color="#2a8b45", ls="--", lw=1.0)
    for y, m, (q1, q3), col in zip(y_pos, meds, iqrs, colors):
        ax2.plot([q1, q3], [y, y], color=col, lw=2.6, solid_capstyle="round")
        ax2.scatter([m], [y], color=col, s=44, zorder=4, edgecolors="#1a1a1a", lw=0.6)
        ax2.text(max(q3, m) + 0.04, y, f"{m:+.2f}", va="center", ha="left", fontsize=7.8, color="#1a1a1a")

    ax2.text(0.02, -0.52, "0 = fixed", fontsize=7.2, color="#5a5a5a", ha="left")
    ax2.text(0.98, -0.52, "1 = linear", fontsize=7.2, color="#2a8b45", ha="right")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=7.6)
    ax2.set_ylim(-0.7, len(labels) - 0.35)
    ax2.set_xlim(-0.32, 1.36)
    ax2.set_xlabel("Displacement projection ratio  (obs . pred) / |pred|^2")
    ax2.set_title("(b) Linear displacement ratio (Tier U)")
    ax2.grid(True, axis="x", ls=":", alpha=0.45)

    fig.savefig(DATA / "kinematics-audit.pdf", metadata={"Creator": "matplotlib", "Title": "Roman images of DR4 stellar pair motions 9.3 years later"})
    fig.savefig(DATA / "kinematics-audit.svg")
    plt.close(fig)
    print(f"Wrote kinematics-audit.pdf and kinematics-audit.svg (Panel A x=[{xmin:.2f},{xmax:.1f}], y=[{ymin:.2f},{ymax:.1f}], 0 clipped)")


if __name__ == "__main__":
    main()
