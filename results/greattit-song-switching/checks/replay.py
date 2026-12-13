#!/usr/bin/env python3
"""Offline verification and full OSF n8ac9 replay for great tit song switching.

Default (offline, Python standard library only):
    python3 -B checks/replay.py

Full replay from the Wytham Great Tit Song Dataset (OSF n8ac9, requires NumPy/SciPy):
    python3 -B checks/replay.py --wytham-dir /path/to/osf_n8ac9
"""
import argparse
import collections
import csv
import datetime
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUMMARY_PATH = ROOT / "data/summary-results.json"


def clean_duty(length_s: float, isi_next: float) -> float:
    if isi_next <= 0.05 or length_s <= 0.0:
        return math.nan
    return length_s / (length_s + isi_next)


def fixed_window_union(starts, durations, win_start: float, seconds: float) -> float:
    """Fraction of [win_start, win_start + seconds] occupied by the union of intervals."""
    win_end = win_start + seconds
    covered = 0.0
    cursor = win_start
    for s, d in zip(starts, durations):
        if s >= win_end:
            break
        e = min(win_end, s + d)
        if e > cursor:
            lo = max(cursor, s)
            if e > lo:
                covered += e - lo
                cursor = e
    return covered / seconds


def check_summary_and_units(summary: dict) -> None:
    ds = summary["dataset"]
    assert ds["dev_2020_songs"] + ds["holdout_total_songs"] == ds["total_songs"]
    assert ds["holdout_2021_songs"] + ds["holdout_2022_songs"] == ds["holdout_total_songs"]
    assert ds["holdout_2021_broods"] + ds["holdout_2022_broods"] == ds["holdout_total_broods"]

    pm = summary["primary_matched"]
    p = pm["pooled"]
    assert p["known_fathers"] + p["brood_proxies"] == p["clusters"]
    assert pm["year_2021"]["pairs"] + pm["year_2022"]["pairs"] == p["pairs"]
    assert p["duty_ci95_10k"][0] < p["duty_event"] < p["duty_ci95_10k"][1]
    assert p["log_isi_ci95_10k"][0] < p["log_isi_event"] < p["log_isi_ci95_10k"][1]
    geom_pct = (math.exp(p["log_isi_event"]) - 1.0) * 100.0
    assert abs(geom_pct - (-20.40)) < 0.05, f"Unexpected geometric ISI change: {geom_pct}"

    # Verify fixed-window pause offset sign flip at 20 s
    fw20 = summary["fixed_window_occupancy"]["window_20s"]
    fw40 = summary["fixed_window_occupancy"]["window_40s"]
    assert fw20["post_pause_raw_diff"] > 0.04 and fw20["from_last_old_song_raw_diff"] < 0.0
    assert fw40["post_pause_raw_diff"] > fw40["from_last_old_song_raw_diff"] > 0.0
    for window in (fw20, fw40):
        groups = window["uncertainty"]
        assert groups["all_pairs"]["pairs"] == window["matches"]
        for group in groups.values():
            assert 0 < group["clusters"] <= group["pairs"]
            post, inclusive, shift = group["event_means"]
            assert math.isclose(post - inclusive, shift, abs_tol=1e-10)
            for estimate, (low, high) in zip(group["event_means"], group["ci95"], strict=True):
                assert low <= estimate <= high

    # Verify TOST margin equals 25% of primary pooled effect
    dt = summary["distance_tost"]
    assert abs(dt["margin"] - 0.25 * p["duty_event"]) < 1e-4
    tost_map = {r["name"]: r["tost_p"] for r in dt["rows"]}
    assert tost_map["embedding_post_residual"] < 0.01
    for key in ("motor5_post_residual", "embedding_matched_diff", "motor5_matched_diff", "embedding_excl_lowest_decile"):
        assert tost_map[key] > 0.05

    # Pure-Python unit test: longer transition pause cancels positive post-pause occupancy gain
    # Continuation: song 0 at t=0 (dur 2s), pause 4s, then songs every 5s (duty 0.40)
    c_starts = [0.0, 6.0, 11.0, 16.0, 21.0, 26.0]
    c_durs = [2.0] * len(c_starts)
    # Switch: song 0 at t=0 (dur 2s), longer pause 8.5s, then faster post-switch songs every 4.2s (duty 0.476)
    s_starts = [0.0, 10.5, 14.7, 18.9, 23.1, 27.3]
    s_durs = [2.0] * len(s_starts)
    post_diff = (
        fixed_window_union(s_starts, s_durs, s_starts[1], 20.0)
        - fixed_window_union(c_starts, c_durs, c_starts[1], 20.0)
    )
    net_diff = (
        fixed_window_union(s_starts, s_durs, s_starts[0], 20.0)
        - fixed_window_union(c_starts, c_durs, c_starts[0], 20.0)
    )
    assert post_diff > 0.04 and net_diff < 0.0, f"Unit test failed: post={post_diff}, net={net_diff}"
    assert abs(clean_duty(2.0, 3.0) - 0.4) < 1e-12
    print("Offline consistency and unit checks PASSED.")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def cluster_statistics(rows):
    """Bootstrap event means by cluster and test the equally weighted cluster means."""
    import numpy as np
    from scipy.stats import wilcoxon

    groups = collections.defaultdict(list)
    for cluster, values in rows:
        groups[cluster].append(values)
    counts = np.array([len(groups[c]) for c in sorted(groups)])
    totals = np.array([np.sum(groups[c], axis=0) for c in sorted(groups)])
    draws = np.random.default_rng(2129).integers(len(counts), size=(10000, len(counts)))
    bootstrap = totals[draws].sum(axis=1) / counts[draws].sum(axis=1)[:, None]
    means = totals / counts[:, None]
    return {
        "pairs": len(rows),
        "clusters": len(counts),
        "event_means": totals.sum(axis=0) / counts.sum(),
        "ci95": np.quantile(bootstrap, (0.025, 0.975), axis=0).T,
        "cluster_means": means.mean(axis=0),
        "signed_rank_p": wilcoxon(means, axis=0).pvalue,
    }


def summarize_window(pairs):
    rows = []
    for sw, control in pairs:
        post = sw["occ_post"] - control["occ_post"]
        net = sw["occ_last_a"] - control["occ_last_a"]
        rows.append((sw["cluster"], (post, net, post - net)))
    return cluster_statistics(rows)


def check_window_statistics(actual, expected):
    import numpy as np

    for key in ("pairs", "clusters"):
        assert actual[key] == expected[key], f"{key}: {actual[key]} != {expected[key]}"
    for key in ("event_means", "ci95", "cluster_means", "signed_rank_p"):
        np.testing.assert_allclose(actual[key], expected[key], atol=5e-7, rtol=1e-6, err_msg=key)


def run_full_replay(wytham_dir: Path, summary: dict) -> dict:
    import numpy as np

    expected_hashes = summary["dataset"]["files_sha256"]
    for fname, exp in expected_hashes.items():
        fp = wytham_dir / fname
        if not fp.is_file():
            raise SystemExit(f"Missing required OSF n8ac9 file: {fp}")
        got = sha256_file(fp)
        if got != exp:
            raise SystemExit(f"SHA-256 mismatch for {fname}: got {got}, expected {exp}")
    print("OSF n8ac9 SHA-256 verification PASSED (3/3 files).")

    # Load metadata (recorded broods only, matching primary specification)
    meta = {}
    fathers_2020 = set()
    with (wytham_dir / "main.csv").open(newline="", encoding="utf-8") as f:
        for r in csv.DictReader(f):
            if r["recorded"] != "True":
                continue
            if r["year"] == "2020" and r["father"]:
                fathers_2020.add(r["father"])
            if r["year"] in ("2021", "2022"):
                meta[r["pnum"]] = {
                    "year": r["year"],
                    "father": r["father"] if r["father"] else f"UNRINGED_{r['pnum']}",
                    "is_ringed": bool(r["father"]),
                }
    for info in meta.values():
        info["seen_in_2020"] = info["is_ringed"] and (info["father"] in fathers_2020)

    # Load holdout 2021+2022 songs
    by_id = collections.defaultdict(list)
    n_holdout = 0
    with (wytham_dir / "great-tit-hits.csv").open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            bid = row["ID"]
            yr = bid[:4]
            if yr not in ("2021", "2022"):
                continue
            cid = row["class_id"]
            if not cid or cid == "NA":
                continue
            try:
                base, frac = (row["datetime"].split(".") + ["0"])[:2]
                dt = datetime.datetime.strptime(base, "%Y-%m-%d %H:%M:%S")
                ts = dt.replace(tzinfo=datetime.timezone.utc).timestamp() + float("0." + frac[:6])
                tod = dt.hour * 3600.0 + dt.minute * 60.0 + dt.second + float("0." + frac[:6])
                length_s = float(row["length_s"])
                lf, hf, amp = float(row["lower_freq"]), float(row["upper_freq"]), float(row["max_amplitude"])
                start_samp = float(row["start"])
            except Exception:
                continue
            if length_s <= 0.05 or length_s > 30.0 or hf <= lf or amp <= 0:
                continue
            sid = row[""]
            parts = sid.split("_")
            wav = "_".join(parts[:3]) if len(parts) >= 3 else ""
            by_id[bid].append({
                "bid": bid, "year": yr, "day": dt.strftime("%Y-%m-%d"),
                "ts": ts, "tod": tod, "wav": wav, "cid": cid,
                "length_s": length_s, "start_s": start_samp / 48000.0,
            })
            n_holdout += 1
    assert n_holdout == summary["dataset"]["holdout_total_songs"], f"Row count mismatch: {n_holdout}"

    # Build bouts (60 s gap) and enrich run indices
    def enrich(songs, bout_gap=60.0):
        songs = sorted(songs, key=lambda x: x["ts"])
        if len(songs) < 2:
            return []
        bouts, cur = [], [songs[0]]
        for s in songs[1:]:
            isi = s["ts"] - (cur[-1]["ts"] + cur[-1]["length_s"])
            if 0.0 <= isi <= bout_gap:
                cur.append(s)
            else:
                if len(cur) >= 3:
                    bouts.append(cur)
                cur = [s]
        if len(cur) >= 3:
            bouts.append(cur)
        out = []
        for b_idx, b in enumerate(bouts):
            runs, rc = [], [0]
            for i in range(1, len(b)):
                if b[i]["cid"] == b[i - 1]["cid"]:
                    rc.append(i)
                else:
                    runs.append(rc)
                    rc = [i]
            runs.append(rc)
            for idxs in runs:
                rlen = len(idxs)
                for pos, i in enumerate(idxs):
                    s = dict(b[i])
                    s["bout_idx"] = b_idx
                    s["bout_pos"] = i
                    s["k"] = pos + 1
                    s["run_len"] = rlen
                    s["rem_in_run"] = rlen - pos
                    if i + 1 < len(b):
                        isi_n = b[i + 1]["ts"] - (s["ts"] + s["length_s"])
                        s["isi_next"] = isi_n
                        s["duty"] = s["length_s"] / (s["length_s"] + isi_n) if isi_n >= 0 else math.nan
                        s["switch_next"] = 1 if b[i + 1]["cid"] != s["cid"] else 0
                        s["cross_wav"] = 1 if b[i + 1]["wav"] != s["wav"] else 0
                    else:
                        s["isi_next"] = math.nan
                        s["duty"] = math.nan
                        s["switch_next"] = -1
                        s["cross_wav"] = 0
                    out.append(s)
        return out

    enr_by_id = {}
    for bid, songs in by_id.items():
        e = enrich(songs, bout_gap=60.0)
        if len(e) >= 20:
            enr_by_id[bid] = e
    assert len(enr_by_id) == summary["dataset"]["holdout_broods_min20_songs"]

    def extract_and_match(require_known=False, require_same_a=False, min_k=4, target_years=("2021", "2022")):
        sw_rows, sa_rows = [], []
        for bid, enr in sorted(enr_by_id.items()):
            if bid[:4] not in target_years:
                continue
            info = meta.get(bid, {"father": f"UNRINGED_{bid}", "is_ringed": False})
            if require_known and not info["is_ringed"]:
                continue
            # INTERIOR-LOBO baseline (k >= 4, rem_in_run >= 6, min 5 outside observations)
            tot_d = collections.defaultdict(float)
            tot_i = collections.defaultdict(float)
            tot_n = collections.defaultdict(int)
            bt_d = collections.defaultdict(float)
            bt_i = collections.defaultdict(float)
            bt_n = collections.defaultdict(int)
            for r in enr:
                if r["switch_next"] == 0 and not math.isnan(r["duty"]) and r["isi_next"] > 0.05:
                    if r["k"] >= 4 and r["rem_in_run"] >= 6:
                        c, b = r["cid"], r["bout_idx"]
                        li = math.log(r["isi_next"])
                        tot_d[c] += r["duty"]; tot_i[c] += li; tot_n[c] += 1
                        bt_d[(b, c)] += r["duty"]; bt_i[(b, c)] += li; bt_n[(b, c)] += 1

            def lobo(b, c, kind):
                n = tot_n[c] - bt_n[(b, c)]
                if n < 5:
                    return math.nan
                return (tot_d[c] - bt_d[(b, c)]) / n if kind == "d" else (tot_i[c] - bt_i[(b, c)]) / n

            idx_map = {(r["bout_idx"], r["bout_pos"]): r for r in enr}
            for r in enr:
                if r["k"] < min_k or r["switch_next"] not in (0, 1):
                    continue
                pause = r["isi_next"]
                if math.isnan(pause) or pause < 1.0 or pause > 30.0 or r["cross_wav"] == 1:
                    continue
                nxt = idx_map.get((r["bout_idx"], r["bout_pos"] + 1))
                if not nxt:
                    continue
                rem_run = nxt["run_len"] - nxt["k"] + 1
                if rem_run < 6:
                    continue
                cA, cB = r["cid"], nxt["cid"]
                bA, bB = lobo(r["bout_idx"], cA, "d"), lobo(r["bout_idx"], cB, "d")
                iA, iB = lobo(r["bout_idx"], cA, "i"), lobo(r["bout_idx"], cB, "i")
                if any(math.isnan(z) for z in (bA, bB, iA, iB)):
                    continue
                pre_o = [idx_map.get((r["bout_idx"], r["bout_pos"] - j)) for j in (1, 2, 3)]
                post_o = [idx_map.get((r["bout_idx"], r["bout_pos"] + j)) for j in (1, 2, 3)]
                pre_o = [p for p in pre_o if p and p["cid"] == cA and p["switch_next"] == 0 and not math.isnan(p["duty"]) and p["isi_next"] > 0.05]
                post_o = [p for p in post_o if p and p["cid"] == cB and p["switch_next"] == 0 and not math.isnan(p["duty"]) and p["isi_next"] > 0.05]
                if len(pre_o) < 2 or len(post_o) < 2:
                    continue
                rec = {
                    "bid": bid, "day": r["day"], "cA": cA,
                    "pre_duty": float(np.mean([p["duty"] - bA for p in pre_o])),
                    "post_duty": float(np.mean([p["duty"] - bB for p in post_o])),
                    "post_isi": float(np.mean([math.log(p["isi_next"]) - iB for p in post_o])),
                    "log_pause": math.log(pause), "log_k": math.log(r["k"]),
                    "tod_h": r["tod"] / 3600.0,
                }
                (sw_rows if cA != cB else sa_rows).append(rec)

        sa_by_bid = collections.defaultdict(list)
        for r in sa_rows:
            sa_by_bid[r["bid"]].append(r)
        all_rows = sw_rows + sa_rows
        s_lp = float(np.std([r["log_pause"] for r in all_rows])) + 1e-9
        s_pr = float(np.std([r["pre_duty"] for r in all_rows])) + 1e-9
        s_lk = float(np.std([r["log_k"] for r in all_rows])) + 1e-9
        s_td = float(np.std([r["tod_h"] for r in all_rows])) + 1e-9
        dd, di = [], []
        for sw in sw_rows:
            cands = sa_by_bid.get(sw["bid"], [])
            if require_same_a:
                cands = [c for c in cands if c["cA"] == sw["cA"]]
            if not cands:
                continue
            same_day = [c for c in cands if c["day"] == sw["day"]]
            pool = same_day if len(same_day) >= 3 else cands
            best, best_d = None, 1e18
            for c in pool:
                d = (
                    2.0 * ((sw["log_pause"] - c["log_pause"]) / s_lp) ** 2
                    + 2.0 * ((sw["pre_duty"] - c["pre_duty"]) / s_pr) ** 2
                    + 1.0 * ((sw["log_k"] - c["log_k"]) / s_lk) ** 2
                    + 1.0 * ((sw["tod_h"] - c["tod_h"]) / s_td) ** 2
                )
                if d < best_d:
                    best_d, best = d, c
            if best is not None and best_d <= 16.0:
                dd.append(sw["post_duty"] - best["post_duty"])
                di.append(sw["post_isi"] - best["post_isi"])
        return len(dd), float(np.mean(dd)), float(np.mean(di))

    # 1. Primary pooled, 2021, 2022
    n_p, d_p, i_p = extract_and_match()
    assert n_p == summary["primary_matched"]["pooled"]["pairs"]
    assert abs(d_p - summary["primary_matched"]["pooled"]["duty_event"]) < 1e-4
    assert abs(i_p - summary["primary_matched"]["pooled"]["log_isi_event"]) < 1e-4

    n_21, d_21, _ = extract_and_match(target_years=("2021",))
    n_22, d_22, _ = extract_and_match(target_years=("2022",))
    assert n_21 == summary["primary_matched"]["year_2021"]["pairs"]
    assert abs(d_21 - summary["primary_matched"]["year_2021"]["duty_event"]) < 1e-4
    assert n_22 == summary["primary_matched"]["year_2022"]["pairs"]
    assert abs(d_22 - summary["primary_matched"]["year_2022"]["duty_event"]) < 1e-4

    # 2. Strict known-father same-starting-type k>=5
    n_st, d_st, i_st = extract_and_match(require_known=True, require_same_a=True, min_k=5)
    assert n_st == summary["strict_known_same_type_k5"]["pooled"]["pairs"]
    assert abs(d_st - summary["strict_known_same_type_k5"]["pooled"]["duty_event"]) < 1e-4
    assert abs(i_st - summary["strict_known_same_type_k5"]["pooled"]["log_isi_event"]) < 1e-4
    for year in ("2021", "2022"):
        count, duty, log_gap = extract_and_match(
            target_years=(year,), require_known=True, require_same_a=True, min_k=5,
        )
        expected = summary["strict_known_same_type_k5"][f"year_{year}"]
        assert count == expected["pairs"]
        assert abs(duty - expected["duty_event"]) < 1e-4
        assert abs(log_gap - expected["log_isi_event"]) < 1e-4

    # 3. Fixed-window occupancy (20 s and 40 s, all holdout broods without 20-song cut, rem>=1, same starting type)
    all_enr = {}
    for bid, songs in sorted(by_id.items()):
        songs_sorted = sorted(songs, key=lambda x: x["ts"])
        # Compute per-song union occupancy within each 60-min WAV file
        by_wav = collections.defaultdict(list)
        for idx, s in enumerate(songs_sorted):
            by_wav[s["wav"]].append(idx)
        for win in (20, 40):
            key = f"occ_{win}"
            for s in songs_sorted:
                s[key] = math.nan
            for idxs in by_wav.values():
                starts = [songs_sorted[j]["start_s"] for j in idxs]
                durs = [songs_sorted[j]["length_s"] for j in idxs]
                last_end = max(s + d for s, d in zip(starts, durs))
                for pos, j in enumerate(idxs):
                    t0 = starts[pos]
                    if 0.0 <= t0 and t0 + win <= 3600.0:
                        songs_sorted[j][key] = fixed_window_union(starts[pos:], durs[pos:], t0, float(win))
                        songs_sorted[j][f"inside_{win}"] = t0 + win <= last_end
        all_enr[bid] = enrich(songs_sorted, bout_gap=60.0)

    window_results = {}
    for win, s_key in ((20, "window_20s"), (40, "window_40s")):
        occ_k = f"occ_{win}"
        sw_w, sa_w = [], []
        for bid, enr in sorted(all_enr.items()):
            idx_map = {(r["bout_idx"], r["bout_pos"]): r for r in enr}
            for r in enr:
                if r["k"] < 4 or r["switch_next"] not in (0, 1):
                    continue
                pause = r["isi_next"]
                if math.isnan(pause) or pause < 1.0 or pause > 30.0 or r["cross_wav"] == 1:
                    continue
                nxt = idx_map.get((r["bout_idx"], r["bout_pos"] + 1))
                if not nxt:
                    continue
                if math.isnan(nxt[occ_k]) or math.isnan(r[occ_k]):
                    continue
                cA = r["cid"]
                pre_o = [idx_map.get((r["bout_idx"], r["bout_pos"] - j)) for j in (1, 2, 3)]
                pre_o = [p for p in pre_o if p and p["cid"] == cA and p["switch_next"] == 0 and not math.isnan(p["duty"]) and p["isi_next"] > 0.05]
                if len(pre_o) < 2:
                    continue
                rec = {
                    "bid": bid, "day": r["day"], "cA": cA,
                    "cluster": meta.get(bid, {}).get("father", f"UNRINGED_{bid}"),
                    "pre_raw": float(np.mean([p["duty"] for p in pre_o])),
                    "occ_post": nxt[occ_k], "occ_last_a": r[occ_k],
                    "pause": pause, "log_pause": math.log(pause), "log_k": math.log(r["k"]),
                    "tod_h": r["tod"] / 3600.0,
                    "ends_in_annotations": nxt[f"inside_{win}"] and r[f"inside_{win}"],
                }
                (sw_w if cA != nxt["cid"] else sa_w).append(rec)

        sa_by_bid = collections.defaultdict(list)
        for r in sa_w:
            sa_by_bid[r["bid"]].append(r)
        all_w = sw_w + sa_w
        s_lp = float(np.std([r["log_pause"] for r in all_w])) + 1e-9
        s_pr = float(np.std([r["pre_raw"] for r in all_w])) + 1e-9
        s_lk = float(np.std([r["log_k"] for r in all_w])) + 1e-9
        s_td = float(np.std([r["tod_h"] for r in all_w])) + 1e-9
        pairs, pre_boundary_pairs = [], []
        for sw in sw_w:
            cands = [c for c in sa_by_bid.get(sw["bid"], []) if c["cA"] == sw["cA"]]
            if not cands:
                continue
            same_day = [c for c in cands if c["day"] == sw["day"]]
            pool = same_day if len(same_day) >= 3 else cands
            best, best_pre = None, None
            best_d, best_d_pre = math.inf, math.inf
            for c in pool:
                pre_distance = (
                    2.0 * ((sw["pre_raw"] - c["pre_raw"]) / s_pr) ** 2
                    + 1.0 * ((sw["log_k"] - c["log_k"]) / s_lk) ** 2
                    + 1.0 * ((sw["tod_h"] - c["tod_h"]) / s_td) ** 2
                )
                d = 2.0 * ((sw["log_pause"] - c["log_pause"]) / s_lp) ** 2 + pre_distance
                if d < best_d:
                    best_d, best = d, c
                if pre_distance < best_d_pre:
                    best_d_pre, best_pre = pre_distance, c
            if best is not None and best_d <= 16.0:
                pairs.append((sw, best))
            if best_pre is not None and best_d_pre <= 16.0:
                pre_boundary_pairs.append((sw, best_pre))

        exp_fw = summary["fixed_window_occupancy"][s_key]
        similar_pauses = [(sw, c) for sw, c in pairs if abs(sw["pause"] - c["pause"]) <= 0.5]
        covered = [(sw, c) for sw, c in pairs if sw["ends_in_annotations"] and c["ends_in_annotations"]]
        results = {
            "all_pairs": summarize_window(pairs),
            "similar_pauses": summarize_window(similar_pauses),
            "within_annotations": summarize_window(covered),
            "pre_boundary_match": summarize_window(pre_boundary_pairs),
        }
        assert len(pairs) == exp_fw["matches"], f"{win}s count mismatch: {len(pairs)} vs {exp_fw['matches']}"
        for got, key in zip(results["all_pairs"]["event_means"],
                            ("post_pause_raw_diff", "from_last_old_song_raw_diff")):
            assert abs(got - exp_fw[key]) < 2e-4, f"{win}s {key}: {got} vs {exp_fw[key]}"
        for group, result in results.items():
            check_window_statistics(result, exp_fw["uncertainty"][group])
        window_results[s_key] = results
        print(f"Fixed {win}s replay PASSED: N={len(pairs)}.")

    print(
        f"Full OSF n8ac9 replay PASSED: primary N={n_p} (duty {d_p:+.5f}, logISI {i_p:+.5f}); "
        f"strict k>=5 known same-type N={n_st} (duty {d_st:+.5f}, logISI {i_st:+.5f})."
    )
    return window_results


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--wytham-dir", default="", help="Path to OSF n8ac9 CSV directory for full replay")
    ap.add_argument("--window-statistics", action="store_true", help="Print full fixed-window replay statistics")
    args = ap.parse_args()
    summary = json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
    check_summary_and_units(summary)
    if args.wytham_dir:
        windows = run_full_replay(Path(args.wytham_dir), summary)
        if args.window_statistics:
            print(json.dumps(windows, default=lambda a: a.tolist(), indent=2))
    elif args.window_statistics:
        ap.error("--window-statistics requires --wytham-dir")


if __name__ == "__main__":
    main()
