#!/usr/bin/env python3
"""Pure-Python standard-library verifier for the Roman/Gaia DR4 resolved-pairs correction notice.

Run from the result root directory:
    python3 -B checks/replay.py

Requires only the Python 3 standard library.

What it checks, and at what level (see checks/README.md):
  1. Recomputed from the per-frame table (data/e1-per-frame-obs.csv) and the Gaia pair
     parameters (data/e1-dadj-pairs.csv), for the 201 detected DA/DJ pairs: each frame's
     fixed and linear residuals from the recorded Roman offset and epoch, the inverse-variance
     combination, diagonal variances, chi2 scores, lever arm, curvature gate and class, which
     must equal the archived class; the Table 1 medians.
  2. Recomputed from up to two archived candidates per attempted DA/DJ frame
     (data/e1-candidates.csv), for all 222 attempted DA/DJ pairs: detection and class under
     the nearest-prediction association (the archived nearest fit must be no farther from a
     prediction than the archived alternative, with a built-in corruption that must fail, and
     must reproduce every archived frame, offset and class) and under the strongest-fit
     ranking; both blocks of Table 1; the pairs that differ; pair 88's strongest candidates,
     equal to pair 83's and oppositely oriented, and the count without pair 88; fixed-compatible and doubled-sigma counts; the
     programs and dates of contributing frames. Whether the archived nearest fit was nearest
     among all retained fits rests on the production step.
  3. Compared with paper/paper.tex: the count and median columns of Table 1 and the pair named
     in its strongest-fit heading; the first-column program identifiers, pre-focus marks, frame
     and exposure counts, totals and caption of Table 2; and the text fragments of the abstract
     and the measurements section listed in expected_text below. Other text is not
     machine-checked.
     Table 2 is recomputed from the frame records.
  4. Re-applied to stored scores (data/all-pairs-summary.csv): the decision rule on the other
     800 detected pairs; for the 69 undetected pairs of other classes only the label.
Taken as given: Roman per-frame offsets and per-frame control-star scatter (sigma_R is
recomputed from it and must match the archived values), the archived Monte
Carlo probabilities P(R>2), Gaia catalogue values, and the archived all-sky DA/DJ total.
"""
from __future__ import annotations

import csv
import json
import math
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"


def wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> tuple[float, float, float]:
    if n <= 0:
        return float("nan"), float("nan"), float("nan")
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / denom
    return p, max(0.0, center - half), min(1.0, center + half)


def parse_bool(s: str) -> bool:
    if s in ("True", "true", "1"):
        return True
    if s in ("False", "false", "0"):
        return False
    raise ValueError(f"Invalid bool: {s!r}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        print(f"FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def classify_row(lev: float, curv: float, dmu93: float, c_fx: float, c_ln: float) -> tuple[str, str]:
    high_curv = (curv >= 0.5 * dmu93) if dmu93 > 0.0 else False
    if lev < 5.0:
        return ("INDETERMINATE_OR_CURVED", "low_lever_arm")
    if high_curv:
        return ("INDETERMINATE_OR_CURVED", "high_curvature")
    if c_ln <= 9.21 and c_fx > 13.82:
        return ("LN_CONFIRMED", "ln_confirmed")
    if c_fx <= 9.21 and c_ln > 13.82:
        return ("FX_LIKE_SPURIOUS_PM", "fx_like_spurious_pm")
    if c_ln > 9.21 and c_fx > 13.82:
        return ("INDETERMINATE_OR_CURVED", "both_rejected")
    return ("INDETERMINATE_OR_CURVED", "both_accepted")


def gaia(r: dict, key: str) -> float:
    return float(r[key] or 0.0)


def e1_scores(r: dict, obs: list[dict], scale_all: float = 1.0, scale_borrowed: float = 1.0) -> dict:
    """E1 scores from per-frame residuals derived from the recorded Roman offsets.

    scale_all multiplies every frame's sigma_R; scale_borrowed multiplies only frames whose
    control scale was borrowed (ctrl_source other than same_frame).
    """
    fx_ra, fx_dec = gaia(r, "dra_2017_mas"), gaia(r, "ddec_2017_mas")
    pmr, pmd = gaia(r, "pmra_diff"), gaia(r, "pmdec_diff")
    res = []
    for x in obs:
        dt = float(x["dt_yr"])
        dra, ddec = float(x["dra_mas"]), float(x["ddec_mas"])
        res.append((dra - fx_ra, ddec - fx_dec, dra - (fx_ra + pmr * dt), ddec - (fx_dec + pmd * dt)))
    sig = [float(x["sig_r_frame_mas"]) * scale_all * (scale_borrowed if x["ctrl_source"] != "same_frame" else 1.0)
           for x in obs]
    ws = [1.0 / s**2 for s in sig]
    wsum = sum(ws)
    sr_comb = 1.0 / math.sqrt(wsum)
    rx_fx, ry_fx, rx_ln, ry_ln = (sum(w * q[i] for w, q in zip(ws, res)) / wsum for i in range(4))
    dt_mean = sum(float(x["dt_yr"]) for x in obs) / len(obs)
    v_fx_x = sr_comb**2 + gaia(r, "ra_diff_error") ** 2
    v_fx_y = sr_comb**2 + gaia(r, "dec_diff_error") ** 2
    v_ln_x = v_fx_x + (gaia(r, "pmra_diff_error") * dt_mean) ** 2
    v_ln_y = v_fx_y + (gaia(r, "pmdec_diff_error") * dt_mean) ** 2
    c_fx = rx_fx**2 / v_fx_x + ry_fx**2 / v_fx_y
    c_ln = rx_ln**2 / v_ln_x + ry_ln**2 / v_ln_y
    lev = math.hypot(pmr * dt_mean / math.sqrt(v_ln_x), pmd * dt_mean / math.sqrt(v_ln_y))
    curv = 0.5 * math.hypot(gaia(r, "acceleration_ra_diff"), gaia(r, "acceleration_dec_diff")) * dt_mean**2
    dmu93 = math.hypot(pmr, pmd) * dt_mean
    return {
        "res": res, "c_fx": c_fx, "c_ln": c_ln, "lev": lev,
        "d_fx": math.hypot(rx_fx, ry_fx), "d_ln": math.hypot(rx_ln, ry_ln),
        "cls": classify_row(lev, curv, dmu93, c_fx, c_ln),
    }


BAND_MIN_MAS = {"f062": 200.0, "f087": 200.0, "f106": 220.0, "f129": 250.0, "f158": 250.0, "f184": 300.0, "f213": 300.0}


def frame_sigma(fcat: list[dict]):
    """Per-frame sigma_R for a tier, with the program/filter and global fallbacks of the paper."""
    by_pf = {"U": defaultdict(list), "W": defaultdict(list)}
    for f in fcat:
        for tier, s, n in (("U", "ctrl_u_sig1d_mas", "ctrl_u_n"), ("W", "ctrl_w_sig1d_mas", "ctrl_w_n")):
            if f[s] is not None and (f[n] or 0) >= 3:
                by_pf[tier][(f["pid"], f["filt"])].append(f[s])
    glob = {t: statistics.median([v for vs in by_pf[t].values() for v in vs]) for t in ("U", "W")}

    def sig(f: dict, tier: str) -> tuple[float, str]:
        s, n = ("ctrl_u_sig1d_mas", "ctrl_u_n") if tier == "U" else ("ctrl_w_sig1d_mas", "ctrl_w_n")
        lo, hi, gfloor = (3.0, 25.0, 3.0) if tier == "U" else (6.0, 35.0, 8.0)
        if f[s] is not None and (f[n] or 0) >= 5:
            return max(lo, min(hi, f[s])), "same_frame"
        if (f["pid"], f["filt"]) in by_pf[tier]:
            return max(lo, min(hi, statistics.median(by_pf[tier][(f["pid"], f["filt"])]))), "pid_filter_fallback"
        return max(gfloor, glob[tier]), "global_fallback"
    return sig


def associate(rule: str, r: dict, cands: list[dict], fcat_by_fid: dict, sig) -> tuple[list[dict], str | None]:
    """Choose one stored candidate per attempted frame, orient it, apply the match cuts and the tier preference.

    rule: "nearest" (the implemented rule: stored candidate c0, the fit nearest either prediction) or
    "strongest" (the stored candidate with the larger pixel delta-chi2, the plan's ranking).
    """
    fx = (gaia(r, "dra_2017_mas"), gaia(r, "ddec_2017_mas"))
    pmr, pmd = gaia(r, "pmra_diff"), gaia(r, "pmdec_diff")
    sep = float(r["sep_gaia_mas"])
    recs = {"U": [], "W": []}
    for x in cands:
        if not parse_bool(x["fit_ok"]) or int(x["n_stored"]) == 0:
            continue
        stored = [{"dra": float(x[f"c{k}_dra_mas"]), "ddec": float(x[f"c{k}_ddec_mas"]), "dc2": float(x[f"c{k}_dchi2"]),
                   "tier": x[f"c{k}_tier"]} for k in range(int(x["n_stored"]))]
        dt = (float(x["mjd"]) - 51544.5) / 365.25 + 2000.0 - 2017.5
        ln = (fx[0] + pmr * dt, fx[1] + pmd * dt)

        if rule == "nearest":
            ch = stored[0]
        else:
            ch = max(stored, key=lambda c: c["dc2"])  # ties keep c0 (max returns the first maximum)
        dx, dy = ch["dra"], ch["ddec"]
        direct = min(math.hypot(dx - q[0], dy - q[1]) for q in (fx, ln))
        swapped = min(math.hypot(-dx - q[0], -dy - q[1]) for q in (fx, ln))
        if swapped < direct:
            dx, dy = -dx, -dy
        ok = min(direct, swapped) <= 350.0 and ch["dc2"] >= 25.0 and sep >= BAND_MIN_MAS.get(x["filt"], 250.0)
        s, src = sig(fcat_by_fid[int(x["fid"])], ch["tier"])
        recs[ch["tier"]].append({"ok": ok, "fid": x["fid"], "pid": x["pid"], "dt_yr": dt, "dra_mas": dx, "ddec_mas": dy,
                                 "sig_r_frame_mas": s, "ctrl_source": src})
    for tier in ("U", "W"):
        use = [o for o in recs[tier] if o["ok"]]
        if use:
            return use, tier
    return [], None


def pred_dist(x: dict, r: dict, k: int) -> float:
    """Distance of stored candidate k to the nearer prediction, over both component orders."""
    fx = (gaia(r, "dra_2017_mas"), gaia(r, "ddec_2017_mas"))
    dt = (float(x["mjd"]) - 51544.5) / 365.25 + 2000.0 - 2017.5
    ln = (fx[0] + gaia(r, "pmra_diff") * dt, fx[1] + gaia(r, "pmdec_diff") * dt)
    a, b = float(x[f"c{k}_dra_mas"]), float(x[f"c{k}_ddec_mas"])
    return min(math.hypot(s * a - q[0], s * b - q[1]) for s in (1, -1) for q in (fx, ln))


def nearest_order_ok(cands: list[dict], e1_by_id: dict) -> bool:
    """The stored nearest fit (c0) must be no farther from a prediction than the stored alternative (c1)."""
    return all(pred_dist(x, e1_by_id[x["pair_idx"]], 0) <= pred_dist(x, e1_by_id[x["pair_idx"]], 1) + 1e-6
               for x in cands if parse_bool(x["fit_ok"]) and int(x["n_stored"]) == 2)


def main() -> None:
    with open(DATA / "all-pairs-summary.csv", newline="") as fp:
        all_rows = list(csv.DictReader(fp))
    with open(DATA / "e1-dadj-pairs.csv", newline="") as fp:
        e1_rows = list(csv.DictReader(fp))
    with open(DATA / "e1-per-frame-obs.csv", newline="") as fp:
        pf_rows = list(csv.DictReader(fp))
    allsky = json.loads((DATA / "allsky-gaia-dr4-summary.json").read_text())
    diag = json.loads((DATA / "diagnostics-summary.json").read_text())
    proto = json.loads((DATA / "protocol-and-queries.json").read_text())

    # 1. The decision rule re-applied to the stored scores of all 1,091 rows (0 skipped).
    check(len(all_rows) == 1091, f"Expected 1091 rows in all-pairs-summary.csv, got {len(all_rows)}")
    e1_from_all = [r for r in all_rows if r["solution_type"] in ("DiverseAcceleration", "DiverseJerk")]
    check(len(e1_rows) == len(e1_from_all) == 222, f"Expected 222 active DA/DJ rows, got {len(e1_rows)}")
    for r1, r2 in zip(e1_rows, e1_from_all):
        check(r1["pair_idx"] == r2["pair_idx"] and r1["kin_class"] == r2["kin_class"], f"E1 mismatch at pair {r1['pair_idx']}")
    n_label_only = n_score = 0
    for r in all_rows:
        if not parse_bool(r["roman_detected"]):
            check(r["kin_class"] == "NO_ROMAN_DET", f"Undetected pair {r['pair_idx']} mislabeled")
            n_label_only += 1
            continue
        n_score += 1
        exp = classify_row(float(r["lever_sigma"]), float(r["curv_9p3_mas"]), float(r["dmu_9p3_mas"]),
                           float(r["chi2_fx"]), float(r["chi2_ln"]))
        check((r["kin_class"], r["sub_reason"]) == exp, f"pair {r['pair_idx']}: {(r['kin_class'], r['sub_reason'])} != {exp}")

    check((n_score, n_label_only) == (1001, 90), f"detected/undetected split {(n_score, n_label_only)} != (1001, 90)")
    u_det = [r for r in all_rows if r["tier"] == "U" and parse_bool(r["roman_detected"])]
    u_regimes = Counter(r["regime"] for r in u_det)
    check(len(u_det) == 762 and len(u_regimes) == 5, f"Tier U detected {len(u_det)} in {len(u_regimes)} regimes != 762 in 5")

    # 2. E1 recomputed from the recorded per-frame Roman offsets and epochs.
    pf_by_pair: dict[str, list[dict]] = defaultdict(list)
    for x in pf_rows:
        pf_by_pair[x["pair_idx"]].append(x)

    d_frames: dict[str, tuple[float, float]] = {}
    for r in e1_rows:
        if not parse_bool(r["roman_detected"]):
            continue
        obs = pf_by_pair[r["pair_idx"]]
        check(len(obs) == int(r["n_frames_used"]), f"pair {r['pair_idx']}: per-frame obs count mismatch")
        s = e1_scores(r, obs)
        for x, (a, b, c, d) in zip(obs, s["res"]):
            check(max(abs(a - float(x["rx_fx_mas"])), abs(b - float(x["ry_fx_mas"])),
                      abs(c - float(x["rx_ln_mas"])), abs(d - float(x["ry_ln_mas"]))) < 0.01,
                  f"pair {r['pair_idx']} fid {x['fid']}: residual columns disagree with offsets and epochs")
        check(abs(s["c_fx"] - float(r["chi2_fx"])) < 0.01 * max(1.0, s["c_fx"]), f"pair {r['pair_idx']} chi2_fx recompute mismatch")
        check(abs(s["c_ln"] - float(r["chi2_ln"])) < 0.01 * max(1.0, s["c_ln"]), f"pair {r['pair_idx']} chi2_ln recompute mismatch")
        check(abs(s["lev"] - float(r["lever_sigma"])) < 0.01 * max(1.0, s["lev"]), f"pair {r['pair_idx']} lever recompute mismatch")
        # The class is decided from the recomputed scores, not the stored ones.
        check(s["cls"] == (r["kin_class"], r["sub_reason"]),
              f"pair {r['pair_idx']}: recomputed class {s['cls']} != stored {(r['kin_class'], r['sub_reason'])}")
        check(abs(s["d_ln"] - float(r["d_ln_mas"])) < 0.01 and abs(s["d_fx"] - float(r["d_fx_mas"])) < 0.01,
              f"pair {r['pair_idx']} endpoint distance recompute mismatch")
        d_frames[r["pair_idx"]] = (s["d_ln"], s["d_fx"])

    # Sensitivities on the discriminating pairs: all sigma_R doubled; borrowed scales only x1.5 and x2.
    dec28 = [r for r in e1_rows if r["kin_class"] == "LN_CONFIRMED" and float(r["r_esc_m3_p_gt_2"]) >= 0.90]
    check(len(dec28) == 28, f"Expected 28 discriminating pairs, got {len(dec28)}")
    sens = {}
    for label, kw in (("all_x2", {"scale_all": 2.0}), ("borrowed_x1.5", {"scale_borrowed": 1.5}), ("borrowed_x2", {"scale_borrowed": 2.0})):
        c = Counter(e1_scores(r, pf_by_pair[r["pair_idx"]], **kw)["cls"][0] for r in dec28)
        sens[label] = (c["LN_CONFIRMED"], c["FX_LIKE_SPURIOUS_PM"])
    check(sens == {"all_x2": (22, 0), "borrowed_x1.5": (26, 0), "borrowed_x2": (24, 0)}, f"Sensitivity mismatch: {sens}")

    # 3. E1 population counts and high-lever inconclusive pairs
    def summarize_e1(sub: list[dict]) -> dict:
        det = [r for r in sub if parse_bool(r["roman_detected"])]
        r2_pt = [r for r in det if float(r["r_esc_m3_p50"]) > 2.0]
        r2_mc = [r for r in det if float(r["r_esc_m3_p_gt_2"]) >= 0.90]
        ln = [r for r in r2_mc if r["kin_class"] == "LN_CONFIRMED"]
        fx = [r for r in r2_mc if r["kin_class"] == "FX_LIKE_SPURIOUS_PM"]
        ind = [r for r in r2_mc if r["kin_class"] == "INDETERMINATE_OR_CURVED"]
        dec = ln + fx
        _, lo_ln, hi_ln = wilson_ci(len(ln), len(dec))
        ind_hi = [r for r in ind if r["sub_reason"] != "low_lever_arm"]
        dchi2_hi = [float(r["chi2_fx"]) - float(r["chi2_ln"]) for r in ind_hi]
        gt10 = [r for r in ind_hi if float(r["chi2_fx"]) - float(r["chi2_ln"]) > 10.0]
        return {
            "n_det": len(det), "n_r2_pt": len(r2_pt), "n_r2_mc": len(r2_mc),
            "n_dec": len(dec), "n_ln": len(ln), "n_fx": len(fx), "n_ind": len(ind),
            "ci_ln": (lo_ln, hi_ln),
            "pids_dec": dict(Counter(r["primary_pid"] for r in dec)),
            "ind_hi_n": len(ind_hi),
            "ind_hi_med_dchi2": statistics.median(dchi2_hi) if dchi2_hi else float("nan"),
            "ind_hi_gt10": len(gt10),
            "ind_hi_gt10_ln_gt921": sum(float(r["chi2_ln"]) > 9.21 for r in gt10),
        }

    e1_u = summarize_e1([r for r in e1_rows if r["tier"] == "U"])
    e1_w = summarize_e1([r for r in e1_rows if r["tier"] == "W"])
    e1_uw = summarize_e1(e1_rows)
    check((e1_u["n_det"], e1_u["n_r2_pt"], e1_u["n_r2_mc"], e1_u["n_dec"], e1_u["n_ln"], e1_u["n_fx"], e1_u["n_ind"]) == (84, 68, 65, 14, 14, 0, 51), f"E1 U mismatch: {e1_u}")
    check((e1_w["n_det"], e1_w["n_r2_pt"], e1_w["n_r2_mc"], e1_w["n_dec"], e1_w["n_ln"], e1_w["n_fx"], e1_w["n_ind"]) == (117, 93, 86, 14, 14, 0, 72), f"E1 W mismatch: {e1_w}")
    check((e1_uw["n_det"], e1_uw["n_r2_pt"], e1_uw["n_r2_mc"], e1_uw["n_dec"], e1_uw["n_ln"], e1_uw["n_fx"], e1_uw["n_ind"]) == (201, 161, 151, 28, 28, 0, 123), f"E1 U+W mismatch: {e1_uw}")
    check(abs(e1_uw["ci_ln"][0] - 0.879) < 0.0005, f"Wilson lower bound {e1_uw['ci_ln'][0]:.4f} != 0.879")
    check(e1_uw["pids_dec"] == {"1059": 19, "1008": 8, "1012": 1}, f"Discriminating PIDs mismatch: {e1_uw['pids_dec']}")
    check((e1_u["ind_hi_n"], e1_u["ind_hi_gt10"], e1_u["ind_hi_gt10_ln_gt921"]) == (41, 39, 29), f"E1 U high-lever inconclusive mismatch: {e1_u}")
    check((e1_w["ind_hi_n"], e1_w["ind_hi_gt10"], e1_w["ind_hi_gt10_ln_gt921"]) == (35, 26, 19), f"E1 W high-lever inconclusive mismatch: {e1_w}")
    check(abs(e1_u["ind_hi_med_dchi2"] - 742.5) < 0.1, f"E1 U high-lever med dchi2 {e1_u['ind_hi_med_dchi2']:.2f} != 742.5")
    check(abs(e1_w["ind_hi_med_dchi2"] - 106.5) < 0.1, f"E1 W high-lever med dchi2 {e1_w['ind_hi_med_dchi2']:.2f} != 106.5")

    # Table 1 medians over the discriminating pairs, recomputed from the per-frame offsets,
    # checked against fixed values and against the rows printed in paper/paper.tex.
    table2_expected = {"U": (6.4, 54.5), "W": (12.9, 86.1), "UW": (7.6, 72.8)}
    table2_labels = {"U": "Tier U (no masked core)", "W": "Tier W (masked core)", "UW": "Pooled Tier U+W"}
    planned_labels = {"U": "Tier U (strongest fit)", "W": "Tier W (strongest fit)", "UW": "Pooled (strongest fit)"}
    paper_tex = ROOT / "paper" / "paper.tex"
    check(paper_tex.is_file(), "paper/paper.tex not found (needed for the Table 1 check)")
    paper_rows, paper_counts = {}, {}
    for line in paper_tex.read_text().splitlines():
        cells = [c.strip() for c in line.rstrip().rstrip("\\\\").split("&")]
        if len(cells) == 8 and (cells[0] in table2_labels.values() or cells[0] in planned_labels.values()):
            paper_rows[cells[0]] = (float(cells[6]), float(cells[7]))
            paper_counts[cells[0]] = tuple(int(c) for c in cells[1:6])
    table2_meds = {}
    for key, tiers in (("U", ("U",)), ("W", ("W",)), ("UW", ("U", "W"))):
        dec = [r for r in e1_rows if r["tier"] in tiers and parse_bool(r["roman_detected"])
               and float(r["r_esc_m3_p_gt_2"]) >= 0.90 and r["kin_class"] in ("LN_CONFIRMED", "FX_LIKE_SPURIOUS_PM")]
        med = (round(statistics.median(d_frames[r["pair_idx"]][0] for r in dec), 1),
               round(statistics.median(d_frames[r["pair_idx"]][1] for r in dec), 1))
        table2_meds[key] = med
        check(med == table2_expected[key], f"Table 1 {key} medians {med} != {table2_expected[key]}")
        check(paper_rows.get(table2_labels[key]) == med,
              f"paper Table 1 row '{table2_labels[key]}' prints {paper_rows.get(table2_labels[key])}, recomputed {med}")

    check(all(paper_rows.get(v) is not None for v in table2_labels.values()), f"paper Table 1 rows not found: {paper_rows}")
    paper_text = paper_tex.read_text()

    # Association rules: E1 recomputed from the two stored candidates of every attempted DA/DJ frame
    # (data/e1-candidates.csv) under the implemented nearest-prediction association and the
    # strongest-fit association (the plan's ranking), each keeping every other analysis change.
    with open(DATA / "e1-candidates.csv", newline="") as fp:
        cand_rows = list(csv.DictReader(fp))
    cands_by_pair: dict[str, list[dict]] = defaultdict(list)
    for x in cand_rows:
        cands_by_pair[x["pair_idx"]].append(x)
    fcat_by_fid = {int(f["fid"]): f for f in proto["frame_catalog_493"]}
    sig = frame_sigma(proto["frame_catalog_493"])
    e1_by_id = {r["pair_idx"]: r for r in e1_rows}
    check(nearest_order_ok(cand_rows, e1_by_id), "a stored alternative is nearer a prediction than the stored nearest fit")
    bad = [dict(x) for x in cand_rows if x["pair_idx"] == "88" and x["fid"] == "234"]
    bad[0]["c1_dra_mas"], bad[0]["c1_ddec_mas"] = e1_by_id["88"]["dra_2017_mas"], e1_by_id["88"]["ddec_2017_mas"]
    check(not nearest_order_ok(bad, e1_by_id), "corruption test: moving the alternative onto the fixed prediction was not detected")
    rule_summary, rule_classes, rule_use, tested_by_rule = {}, {}, {}, {}
    for rule in ("nearest", "strongest"):
        classes, dists, uses = {}, {}, {}
        for r in e1_rows:
            use, tier = associate(rule, r, cands_by_pair.get(r["pair_idx"], []), fcat_by_fid, sig)
            uses[r["pair_idx"]] = use
            if not use:
                classes[r["pair_idx"]] = ("NO_ROMAN_DET", None)
                continue
            s = e1_scores(r, use)
            classes[r["pair_idx"]] = (s["cls"][0], tier)
            dists[r["pair_idx"]] = (s["d_ln"], s["d_fx"])
            if rule == "nearest":
                arch = pf_by_pair[r["pair_idx"]]
                check(sorted(int(o["fid"]) for o in use) == sorted(int(o["fid"]) for o in arch)
                      and all(abs(o["dra_mas"] - float(a["dra_mas"])) < 0.01 and abs(o["ddec_mas"] - float(a["ddec_mas"])) < 0.01
                              for o, a in zip(sorted(use, key=lambda o: int(o["fid"])), sorted(arch, key=lambda a: int(a["fid"])))),
                      f"pair {r['pair_idx']}: nearest-rule frames differ from data/e1-per-frame-obs.csv")
                check(all(abs(o["sig_r_frame_mas"] - float(a["sig_r_frame_mas"])) < 0.01 and o["ctrl_source"] == a["ctrl_source"]
                          for o, a in zip(sorted(use, key=lambda o: int(o["fid"])), sorted(arch, key=lambda a: int(a["fid"])))),
                      f"pair {r['pair_idx']}: recomputed sigma_R or its source differs from data/e1-per-frame-obs.csv")
        if rule == "nearest":
            check(all(classes[r["pair_idx"]][0] == r["kin_class"] for r in e1_rows),
                  "nearest-prediction association does not reproduce the archived classes of all 222 attempted DA/DJ pairs")
        tested = [r for r in e1_rows if classes[r["pair_idx"]][0] != "NO_ROMAN_DET" and float(r["r_esc_m3_p_gt_2"]) >= 0.90]
        summ = {}
        for key, tiers in (("U", ("U",)), ("W", ("W",)), ("UW", ("U", "W"))):
            sub = [r for r in tested if classes[r["pair_idx"]][1] in tiers]
            cls = Counter(classes[r["pair_idx"]][0] for r in sub)
            dec = [r["pair_idx"] for r in sub if classes[r["pair_idx"]][0] in ("LN_CONFIRMED", "FX_LIKE_SPURIOUS_PM")]
            med = ((round(statistics.median(dists[i][0] for i in dec), 1), round(statistics.median(dists[i][1] for i in dec), 1))
                   if dec else (None, None))
            summ[key] = (len(sub), len(dec), cls["LN_CONFIRMED"], cls["FX_LIKE_SPURIOUS_PM"], cls["INDETERMINATE_OR_CURVED"], med)
        summ["detected"] = sum(1 for v in classes.values() if v[0] != "NO_ROMAN_DET")
        rule_summary[rule], rule_classes[rule], rule_use[rule] = summ, classes, uses
        tested_by_rule[rule] = {r["pair_idx"] for r in tested}
    expected_rules = {
        "nearest": {"U": (65, 14, 14, 0, 51, (6.4, 54.5)), "W": (86, 14, 14, 0, 72, (12.9, 86.1)),
                    "UW": (151, 28, 28, 0, 123, (7.6, 72.8)), "detected": 201},
        "strongest": {"U": (47, 8, 8, 0, 39, (6.0, 50.9)), "W": (65, 15, 15, 0, 50, (13.0, 87.8)),
                      "UW": (112, 23, 23, 0, 89, (9.3, 60.0)), "detected": 161},
    }
    for rule, exp in expected_rules.items():
        check(rule_summary[rule] == exp, f"{rule} rule: {rule_summary[rule]} != {exp}")
    lin = {rule: {i for i, v in rule_classes[rule].items() if v[0] == "LN_CONFIRMED" and float(e1_by_id[i]["r_esc_m3_p_gt_2"]) >= 0.90}
           for rule in ("nearest", "strongest")}
    check(len(lin["nearest"] & lin["strongest"]) == 22 and lin["strongest"] - lin["nearest"] == {"88"}, "22 linear pairs shared by both associations")
    lost_ids = lin["nearest"] - lin["strongest"]
    lost_undet = sorted(int(i) for i in lost_ids if rule_classes["strongest"][i][0] == "NO_ROMAN_DET")
    lost_inconc = sorted(int(i) for i in lost_ids if rule_classes["strongest"][i][0] == "INDETERMINATE_OR_CURVED")
    gained = sorted(int(i) for i in lin["strongest"] - lin["nearest"])
    check((lost_undet, lost_inconc, gained, len(lost_ids)) == ([1, 8, 28, 30, 128], [185], [88], 6),
          f"strongest-rule changes: undetected {lost_undet}, inconclusive {lost_inconc}, gained {gained}")
    # Contributing frames of the six lost pairs whose archived alternative has the larger delta-chi2.
    alt_rows = [x for x in cand_rows if x["pair_idx"] in lost_ids and int(x["n_stored"]) == 2
                and any(int(o["fid"]) == int(x["fid"]) for o in pf_by_pair[x["pair_idx"]]) and float(x["c1_dchi2"]) > float(x["c0_dchi2"])]
    strong_alt = len(alt_rows)
    check(strong_alt == 8 and {x["pair_idx"] for x in alt_rows} == lost_ids, f"lost pairs' frames with a stronger archived alternative: {strong_alt}")
    alt_d = [pred_dist(x, e1_by_id[x["pair_idx"]], 1) for x in alt_rows]
    near_ln = []
    for x in alt_rows:
        o = next(o for o in pf_by_pair[x["pair_idx"]] if o["fid"] == x["fid"])
        near_ln.append(math.hypot(float(o["rx_ln_mas"]), float(o["ry_ln_mas"])))
    check((round(min(alt_d) / 1000, 2), round(max(alt_d) / 1000, 2)) == (0.85, 5.34) and min(alt_d) > 350.0 and round(min(near_ln)) == 4 and round(max(near_ln)) == 17,
          f"stronger alternatives {min(alt_d):.0f}-{max(alt_d):.0f} mas from the nearer prediction; nearest fits {min(near_ln):.1f}-{max(near_ln):.1f} mas from linear")
    # Pair 88 under the strongest-fit association: residuals, leave-one-frame class and the reused fit of pair 83.
    use88 = sorted(rule_use["strongest"]["88"], key=lambda o: int(o["fid"]))
    s88 = e1_scores(e1_by_id["88"], use88)
    res88 = [(round(c, 1), round(d, 1)) for (_, _, c, d) in s88["res"]]
    check([o["fid"] for o in use88] == ["234", "250", "262"] and res88 == [(-26.6, -1.1), (-12.8, 0.1), (209.4, -104.5)],
          f"pair 88 strongest-fit linear residuals {res88}")
    s88b = e1_scores(e1_by_id["88"], use88[:2])
    check(s88b["cls"][0] == "INDETERMINATE_OR_CURVED" and round(s88b["c_ln"], 2) == 10.45 and use88[2]["sig_r_frame_mas"] == 35.0,
          f"pair 88 without frame 262: {s88b['cls']} chi2_lin {s88b['c_ln']:.2f}")
    def strongest_raw(x: dict) -> tuple:
        k = max(range(int(x["n_stored"])), key=lambda k: float(x[f"c{k}_dchi2"]))
        return (round(float(x[f"c{k}_dra_mas"]), 2), round(float(x[f"c{k}_ddec_mas"]), 2), float(x[f"c{k}_dchi2"]), x[f"c{k}_tier"])
    c83 = {x["fid"]: x for x in cand_rows if x["pair_idx"] == "83"}
    c88 = {x["fid"]: x for x in cand_rows if x["pair_idx"] == "88"}
    use83 = {o["fid"]: o for o in rule_use["strongest"]["83"]}
    same_raw = [strongest_raw(c83[o["fid"]]) == strongest_raw(c88[o["fid"]]) for o in use88]
    opposite = [o["fid"] in use83 and abs(o["dra_mas"] + use83[o["fid"]]["dra_mas"]) < 0.01 and abs(o["ddec_mas"] + use83[o["fid"]]["ddec_mas"]) < 0.01
                for o in use88]
    check(same_raw == [True, True, True] and opposite == [True, True, True],
          f"pairs 83 and 88: same strongest raw candidate {same_raw}, opposite orientation {opposite}")
    check(e1_by_id["83"]["source_id"] == e1_by_id["88"]["source_id"], "pairs 83 and 88 share a primary")
    check("83" in tested_by_rule["strongest"] and rule_classes["strongest"]["83"][0] == "INDETERMINATE_OR_CURVED",
          "pair 83 is not a tested inconclusive pair under the strongest-fit ranking")
    check(rule_classes["strongest"]["88"] == ("LN_CONFIRMED", "W") and "pair~88 (Tier~W), whose primary is also pair~83's" in paper_text,
          "pair 88 is printed as a Tier W linear pair under the strongest-fit ranking")
    check(gained == [88] and f"Strongest-fit ranking (the plan's; includes pair~{gained[0]})" in paper_text,
          "Table 1 heading does not name the pair the strongest-fit ranking adds")
    lin_s_wo88 = lin["strongest"] - {"88"}
    check(len(lin_s_wo88) == 22, "strongest-fit count without pair 88")
    # Fixed-compatible counts and distinct primaries.
    fxc, prim = {}, {}
    for rule in ("nearest", "strongest"):
        t_ids = [i for i, v in rule_classes[rule].items() if v[0] != "NO_ROMAN_DET" and float(e1_by_id[i]["r_esc_m3_p_gt_2"]) >= 0.90]
        sc = {i: e1_scores(e1_by_id[i], rule_use[rule][i]) for i in t_ids}
        fxc[rule] = (sum(1 for i in t_ids if sc[i]["c_fx"] <= 9.21),
                     all(sc[i]["cls"][1] in ("low_lever_arm", "high_curvature") for i in t_ids if sc[i]["c_fx"] <= 9.21))
        prim[rule] = (len(t_ids), len({e1_by_id[i]["source_id"] for i in t_ids}),
                      len({e1_by_id[i]["source_id"] for i in lin[rule]}) == len(lin[rule]))
    check(fxc == {"nearest": (23, True), "strongest": (19, True)}, f"fixed-compatible counts {fxc}")
    check(prim["nearest"] == (151, 144, True) and prim["strongest"][2], f"distinct primaries {prim}")
    # Reclassifying every tested pair with doubled sigma_R under both associations; pair 88's frames.
    doubled = {}
    for rule in ("nearest", "strongest"):
        c = Counter()
        for r in e1_rows:
            use = rule_use[rule][r["pair_idx"]]
            if use and float(r["r_esc_m3_p_gt_2"]) >= 0.90:
                c[e1_scores(r, use, scale_all=2.0)["cls"][0]] += 1
        doubled[rule] = (c["LN_CONFIRMED"], c["FX_LIKE_SPURIOUS_PM"], c["INDETERMINATE_OR_CURVED"])
    check(doubled == {"nearest": (34, 0, 117), "strongest": (27, 0, 85)}, f"doubled-sigma reclassification {doubled}")
    check({o["pid"] for o in use88} == {"1053"} and all(fcat_by_fid[int(o["fid"])]["mjd"] < 61312.0 for o in use88),
          "strongest-fit pair 88 is not a September 28 program-1053 pair")
    for rule, labels in (("nearest", table2_labels), ("strongest", planned_labels)):
        for key, label in labels.items():
            n, ndec, nln, nfx, nind, med = rule_summary[rule][key]
            check(paper_counts.get(label) == (n, ndec, nln, nfx, nind) and paper_rows.get(label) == med,
                  f"paper Table 1 row '{label}' prints {paper_counts.get(label)} {paper_rows.get(label)}, recomputed {(n, ndec, nln, nfx, nind)} {med}")

    n_undet_other = sum(1 for r in all_rows if not parse_bool(r["roman_detected"]) and r["solution_type"] not in ("DiverseAcceleration", "DiverseJerk"))
    check(n_undet_other == 69, f"undetected pairs of other classes {n_undet_other} != 69")

    # Programs contributing frames, counted from the frame rows (not from primary_pid).
    dec_ids = {r["pair_idx"] for r in dec28}
    tested_ids = tested_by_rule["nearest"]
    check(len(tested_ids) == 151, "nearest-association tested set")
    contrib28 = Counter(x["pid"] for x in pf_rows if x["pair_idx"] in dec_ids)
    contrib151 = {x["pid"] for x in pf_rows if x["pair_idx"] in tested_ids}
    check(dict(contrib28) == {"1059": 24, "1008": 10, "1012": 1, "1015": 1}, f"contributing programs of the 28: {dict(contrib28)}")
    check(sorted(x["pid"] for x in pf_rows if x["pair_idx"] == "60") == ["1012", "1015"], "pair 60 frames")
    check(sorted(contrib151) == ["1008", "1012", "1015", "1053", "1055", "1059", "1062"], f"contributing programs of the 151: {sorted(contrib151)}")
    check(min(float(x["mjd"]) for x in pf_rows if x["pair_idx"] in dec_ids) >= 61336.0, "a discriminating frame precedes October 23 (MJD 61336)")

    # The listed count statements of the measurements section, built from the recomputed values.
    words = {22: "Twenty-two", 6: "six", 3: "three"}
    nu, ns = rule_summary["nearest"], rule_summary["strongest"]
    expected_text = [
        f"classify {nu['UW'][2]} of {nu['UW'][0]} tested", f"and {ns['UW'][2]} of {ns['UW'][0]} with the plan's strongest-fit ranking, or {len(lin_s_wo88)} excluding",
        f"{len(e1_rows)} DA/DJ pairs were attempted",
        f"{nu['detected']} pairs are detected and {nu['UW'][0]} tested; {nu['UW'][2]} are linear ({nu['U'][2]} Tier~U, {nu['W'][2]} Tier~W), none fixed and {nu['UW'][4]} inconclusive",
        f"{ns['detected']} are detected and {ns['UW'][0]} tested; {ns['UW'][2]} are linear ({ns['U'][2]} Tier~U, {ns['W'][2]} Tier~W), none fixed and {ns['UW'][4]} inconclusive",
        f"{words[len(lin['nearest'] & lin['strongest'])]} linear pairs are common to both",
        f"Of the other {words[len(lost_ids)]} of the {len(lin['nearest'])}, the strongest-fit ranking does not detect pairs " + ", ".join(str(i) for i in lost_undet[:-1]) + f" and {lost_undet[-1]} and makes pair~{lost_inconc[0]} inconclusive",
        f"in {strong_alt} of these {words[len(lost_ids)]} pairs' contributing frames", "Pair~83 is tested and inconclusive", f"${min(alt_d) / 1000:.2f}''\\text{{--}}{max(alt_d) / 1000:.2f}''$",
        f"In each of pair~88's {words[len(use88)]} frames (" + ", ".join(o["fid"] for o in use88[:-1]) + f" and {use88[-1]['fid']})", f"the strongest-fit count is {len(lin_s_wo88)}",
        f"holds for {fxc['nearest'][0]} of the {nu['UW'][0]} and {fxc['strongest'][0]} of the {ns['UW'][0]} tested pairs",
        "reclassifies the tested pairs as {} linear, {} fixed and {} inconclusive (nearest) and {}, {} and {} (strongest)".format(*doubled["nearest"], *doubled["strongest"]),
        f"The {len(lin['nearest'])} linear pairs of the nearest-prediction association lie in three sky regions by primary program: {e1_uw['pids_dec']['1059']} in Carina (program 1059), {e1_uw['pids_dec']['1008']} in the Large Magellanic Cloud (1008) and one at high latitude (pair~60)",
        f"For the {nu['detected']} detected DA/DJ pairs", f"for all {len(e1_rows)} attempted DA/DJ pairs",
        f"For the other {n_score - nu['detected']} detected pairs", f"for the {n_undet_other} undetected pairs",
    ]
    check(e1_uw["pids_dec"].get("1012") == 1 and len(e1_uw["pids_dec"]) == 3, "high-latitude pair")
    missing = [t for t in expected_text if t not in paper_text]
    check(not missing, f"counts not printed as recomputed in paper/paper.tex: {missing}")

    # 4. Component parallaxes of the 28 discriminating pairs, recomputed from the archived rows.
    plx = diag["decisive_28_gaia_source_component_parallaxes"]
    check(sorted(int(p["pair_idx"]) for p in plx["pairs"]) == sorted(int(r["pair_idx"]) for r in dec28),
          "Component-parallax rows do not cover exactly the 28 discriminating pairs")
    zs = []
    for p in plx["pairs"]:
        vals = (p["plx1_mas"], p["plx1_err_mas"], p["plx2_mas"], p["plx2_err_mas"])
        if all(v is not None for v in vals):
            zs.append(abs(vals[0] - vals[2]) / math.hypot(vals[1], vals[3]))
    check(len(zs) == 15 and sum(z > 3.0 for z in zs) == 5, f"Component parallax mismatch: {len(zs)} present, {sum(z > 3.0 for z in zs)} > 3 sigma")
    check(abs(statistics.median(zs) - 1.33) < 0.01 and abs(max(zs) - 11.79) < 0.01, "Component parallax median/max mismatch")
    origins: Counter = Counter()
    for p in plx["pairs"]:
        both = all(v is not None for v in (p["plx1_mas"], p["plx1_err_mas"], p["plx2_mas"], p["plx2_err_mas"]))
        z = abs(p["plx1_mas"] - p["plx2_mas"]) / math.hypot(p["plx1_err_mas"], p["plx2_err_mas"]) if both else None
        if both:
            key = "+".join(sorted((p["origin1"], p["origin2"])))
            origins[(key, "n")] += 1
            origins[(key, "gt3")] += z > 3.0
        else:
            missing = p["origin1"] if p["plx1_mas"] is None else p["origin2"]
            origins[("missing:" + missing, "n")] += 1
    check(dict(origins) == {("all_source_astrometry+all_source_astrometry", "n"): 10, ("all_source_astrometry+all_source_astrometry", "gt3"): 3,
                            ("all_source_astrometry+nss_two_body_orbit", "n"): 5, ("all_source_astrometry+nss_two_body_orbit", "gt3"): 2,
                            ("missing:nss_acceleration_astro", "n"): 9, ("missing:nss_two_body_orbit", "n"): 4},
          f"component-parallax origins {dict(origins)}")

    # 5. Archived summaries (cross-checks only)
    check(allsky["dadj_total"] == 945523 and "DA/DJ total of 945,523" in paper_text, "archived DA/DJ total (query result, not recomputed)")
    # Paper Table 2: frames and exposures per program against the frame catalogue.
    fcat = proto["frame_catalog_493"]
    per_pid = {pid: (sum(1 for f in fcat if f["pid"] == pid), len({f["exp_id"] for f in fcat if f["pid"] == pid})) for pid in {f["pid"] for f in fcat}}
    t3 = {}
    for ln in paper_text.splitlines():
        if ln.startswith("PID "):
            cells = [c.strip() for c in ln.rstrip().rstrip("\\").split("&")]
            a, b = (int(v) for v in cells[-1].split("/"))
            t3[cells[0].split()[1].rstrip("$^*")] = (a, b)
    check(t3 == per_pid, f"paper Table 2 {t3} != frame catalogue {per_pid}")
    starred = {ln.split()[1].split("$")[0] for ln in paper_text.splitlines() if ln.startswith("PID ") and "$^*$" in ln}
    prefocus = {f["pid"] for f in fcat if f["mjd"] < 61325.0}  # MJD 61325 = 2026-10-12, final focus
    check(starred == prefocus, f"Table 2 pre-focus marks {sorted(starred)} != programs with frames before MJD 61325 {sorted(prefocus)}")
    combined = next(ln for ln in paper_text.splitlines() if ln.startswith("Combined &"))
    n_exp = len({(f["pid"], f["exp_id"]) for f in fcat})
    check(combined.split("&")[-1].strip().rstrip("\\").strip() == f"{len(fcat)} / {n_exp}" == "493 / 49",
          f"Table 2 combined row '{combined}' != {len(fcat)} / {n_exp}")
    n12 = sum(f["mjd"] < 61325.0 for f in fcat)
    check(f"{len(fcat)} Level-2 detector images from {n_exp} exposures in {len(per_pid)} commissioning programs" in paper_text, "frame totals not as printed in the Measurements paragraph")
    check(f"Roman commissioning programs: {len(fcat)} detector frames from {n_exp} exposures. Asterisks ($^*$) mark programs observed before final focus." in paper_text,
          "Table 2 caption (totals and the meaning of the pre-focus marks)")
    check(combined.split("&")[1].strip() == f"{len(per_pid)} programs", f"Table 2 combined program count '{combined}' != {len(per_pid)} programs")
    fr = proto["frozen_target_counts"]
    check((fr["n_frozen_pair_frame_associations"], fr["n_pair_frames_attempted"]) == (2594, 2487), "pair-frame counts mismatch")
    check(len(proto["frame_catalog_493"]) == 493 and proto["roman_sample_summary"]["n_distinct_pid_exp_id"] == 49, "Frame catalog mismatch")

    print("Replay verified successfully (0 skipped rows across all 1,091 pairs):")
    print(f"  Levels: 201 detected DA/DJ pairs re-derived from frame rows; {n_score - 201} other detected pairs re-scored from stored scores; {n_label_only} undetected pairs label-checked ({n_undet_other} of other classes label-only; the {n_label_only - n_undet_other} DA/DJ ones are also re-derived from candidates)")
    print(f"  [Recomputed from per-frame offsets] E1 DA/DJ: detected={e1_uw['n_det']} (84 U, 117 W); P(R>2)>=0.90: {e1_uw['n_r2_mc']}; "
          f"linear {e1_uw['n_ln']}, fixed {e1_uw['n_fx']}, inconclusive {e1_uw['n_ind']} (PIDs {e1_uw['pids_dec']}); class re-derived for all 201 detected pairs")
    print(f"  [Recomputed from per-frame offsets] Sensitivity (linear, fixed of 28): all sigma_R x2 {sens['all_x2']}; borrowed only x1.5 {sens['borrowed_x1.5']}, x2 {sens['borrowed_x2']}")
    print(f"  [Recomputed from per-frame offsets] Table 1 median d_linear/d_fixed (mas): U {table2_meds['U'][0]}/{table2_meds['U'][1]}, W {table2_meds['W'][0]}/{table2_meds['W'][1]}, pooled {table2_meds['UW'][0]}/{table2_meds['UW'][1]} (match paper/paper.tex)")
    for rule, name in (("nearest", "nearest-prediction (used)"), ("strongest", "strongest-fit (plan's ranking)")):
        uw = rule_summary[rule]["UW"]
        print(f"  [Recomputed from stored candidates] {name}: tested {uw[0]}, linear {uw[2]} ({rule_summary[rule]['U'][2]} U + {rule_summary[rule]['W'][2]} W), fixed {uw[3]}, inconclusive {uw[4]}")
    print(f"  [Recomputed from stored candidates] stored nearest fit never farther than the alternative (corruption test fails as required); 22 linear pairs shared; sensitivity check, pair 88 without frame 262: chi2_lin {s88b['c_ln']:.2f}, inconclusive")
    print(f"  [Recomputed from stored candidates] frames of the six lost pairs with a stronger stored alternative: {strong_alt}; chi2_fixed <= 9.21 (all gated out): {fxc['nearest'][0]} of 151, {fxc['strongest'][0]} of 112; doubled sigma_R (linear, fixed, inconclusive): {doubled['nearest']} nearest, {doubled['strongest']} strongest")
    print(f"  [Recomputed from candidates] pair 88's three strongest raw candidates equal pair 83's, oppositely oriented; pair 83 tested and inconclusive; strongest-fit linear count without pair 88: {len(lin_s_wo88)}")
    print(f"  [Recomputed from frame rows] programs contributing to the 28: {dict(contrib28)}; to the 151: {len(contrib151)}")
    print(f"  [Paper text] all {len(expected_text)} listed count statements match the recomputed values")
    print("  [Archived query result, not recomputed] DA/DJ total 945,523")
    print(f"  [Recomputed from frame catalogue] paper Table 2: {len(fcat)} frames / {n_exp} exposures, pre-focus programs {sorted(prefocus)}, {n12} frames before final focus")


if __name__ == "__main__":
    main()
