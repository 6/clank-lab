"""Check that the recorded numbers in this folder agree with each other. Uses no network and no packages.

Usage: python offline.py

Compares the 62 recorded values of ../data/expected.json with their tolerances, with the tables and abstract
of ../paper/paper.tex, with ../README.md and with the recorded results in ../data, verifies the pinned APASS
cuts and the census list, and compiles every script. It measures no plate: rerun.py does that from the
public archives.
"""
import csv
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT/"data"
failures = 0


def check(ok, what):
    global failures
    failures += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {what}")


def load(name):
    return json.loads((DATA/name).read_text(encoding="utf-8"))


def untex(text):
    for old, new in ((r"$\ge$", ">="), (r"$\le$", "<="), ("$<$", "<"), ("$-$", "-"), (r"\%", "%")):
        text = text.replace(old, new)
    return " ".join(text.split())


def tolerance(text):
    """A paper table's tolerance as the keys expected.json uses."""
    if text.startswith("equals "):
        return {"equals": [text[7:]]}
    if text.startswith(">= "):
        return {"min": float(text[3:])}
    if text.startswith("<= "):
        return {"max": float(text[3:])}
    low, high = text.split(" to ")
    return {"min": float(low), "max": float(high)}


rows = load("expected.json")["checks"]
paper = (ROOT/"paper"/"paper.tex").read_text(encoding="utf-8")
readme = (ROOT/"README.md").read_text(encoding="utf-8")

# ---------------------------------------------------------------- expected.json and the paper's tables of it
check(len(rows) == 62 and len({r["path"] for r in rows}) == 62, "expected.json has 62 distinct values")
printed = re.findall(r"^(\d+) & (.*) & (.*?) \\\\$", paper, re.M)
check([int(n) for n, _, _ in printed] == list(range(1, 63)), "the paper's tables list values 1 to 62")
recorded, trials = {}, {}
for i, row in enumerate(rows, 1):
    limits = {k: row[k] for k in ("min", "max", "equals") if k in row}
    m = re.search(r"\(recorded ([+-]?\d+(?:\.\d+)?)(?: of (\d+))?", row["what"])
    if m:
        recorded[i] = float(m[1])
        if m[2]:
            trials[i] = int(m[2])
        ok = limits.get("min", -float("inf")) <= recorded[i] <= limits.get("max", float("inf"))
    else:
        ok = "equals" in limits
    ok = ok and bool(limits)
    if i <= len(printed):
        ok = ok and untex(printed[i-1][1]) == " ".join(row["what"].split()) and tolerance(untex(printed[i-1][2])) == limits
    check(ok, f"{i}. {row['what']}: within tolerance, same in the paper")
check(sorted(set(range(1, 63))-set(recorded)) == [11, 21], "every value but the two SkyBoT lists has a recorded number")
if failures:
    sys.exit(f"{failures} checks failed")

# ---------------------------------------------------------------- the numbers the README and the paper state
check(trials[8] == trials[24] == recorded[25] and trials[43] == recorded[44], "the trial counts agree")
n = int(recorded[25])
check(recorded[24] == 0, "no trial matches the observed values on all three plates")
for name, text in (("README", readme), ("paper", paper)):
    text = untex(text)
    for phrase in (f"Of {n:,} common random shifts of the predictions, none matched",
                   f"{-recorded[1]/60:.1f} hours before the archived one",
                   f"within about {max(recorded[4], recorded[15], recorded[18]):.0f} arcseconds of Pluto's predicted position",
                   f"occurred in {100*recorded[41]/n:.1f}% of trials"):
        check(phrase in text, f"{name}: {phrase}")
check(f"compares {len(rows)} numbers with" in readme, f"README: {len(rows)} numbers")
for label, (a, b, c) in (("S/N at the image", (3, 14, 17)), ("offset from prediction ($''$)", (4, 15, 18))):
    line = f"{label} & {recorded[a]:.2f} & {recorded[b]:.2f} & {recorded[c]:.2f} "
    check(line in paper, f"paper's table of measurements: {line}")

# ---------------------------------------------------------------- recorded results
trail = load("recorded/weak-trails.json")["ma00731"]["179"]
check(float(trail["dur_min"]) == recorded[2], "recorded trail length of (179) Klytaemnestra")
snr = load("recorded/shape.json")["ma00731"]["defect"]["source"]["snr"]
check(round(snr, 2) == recorded[3], "recorded S/N of the MA 731 image")
clocks = [c for c in load("recorded/plate-clocks.json") if (c["plate"], str(c["asteroid"])) == ("ma00731", "179")]
check(len(clocks) == 1 and rows[0]["min"] <= clocks[0]["clock_offset_min"] <= rows[0]["max"],
      "Method A's recorded MA 731 clock correction is within the tolerance of value 1")
sky = load("skybot-recorded.json")
for month, row in (("december", rows[10]), ("february", rows[20])):
    names = [b["name"] for b in sky[month]["results"]["mid_radius_60arcsec"]]
    check(names == row["equals"], f"recorded SkyBoT list at mid-exposure, {month}")

# ---------------------------------------------------------------- pinned APASS cuts
for plate, cut in load("apass/pinned.json")["cuts"].items():
    raw = (DATA/"apass"/cut["file"]).read_bytes()
    body = [line for line in raw.decode().splitlines() if line and not line.startswith("#")]
    check(hashlib.sha256(raw).hexdigest() == cut["sha256"] and len(body)-1 == cut["rows"], f"pinned APASS cut for {plate}")

# ---------------------------------------------------------------- census of earlier plates
raw = (DATA/"census-exposures.csv").read_bytes()
digest = re.search(r"census-exposures\.csv\} \(SHA-256 \\texttt\{([0-9a-f]{16})\}", paper)
check(bool(digest) and hashlib.sha256(raw).hexdigest().startswith(digest[1]), "census list has the hash in the paper")
census = list(csv.DictReader(raw.decode().splitlines()))
covering = [r for r in census if r["coverage"] == "inside"]
early = [r for r in covering if r["date_utc"] < "1908-12"]
late = [r for r in covering if r["date_utc"] >= "1908-12"]
limited = [sum(r["limit_B"] != "" for r in part) for part in (early, late)]
for phrase in (f"lists all {len(census):,} DASCH exposures",
               f"Before December 1908, {len(early):,} exposures from 1886 on cover Pluto by this test; for {len(census)-len(covering)} more",
               f"Of the {len(early):,}, {limited[0]} have a limit and none passes",
               f"From December 1908 to June 1909, {len(late)} exposures cover Pluto by this test, none is unresolved, and {limited[1]} have a limit"):
    check(phrase in paper, f"paper: {phrase}")
check([r["plate"] for r in census if r["verdict"] == "passes"] == ["MA 731"], "only MA 731 passes the census depth test")

# ---------------------------------------------------------------- scripts
for path in sorted(ROOT.glob("**/*.py")):
    try:
        compile(path.read_bytes(), str(path), "exec")
        ok = True
    except (SyntaxError, ValueError):
        ok = False
    check(ok, f"compiles: {path.relative_to(ROOT)}")

print("all offline checks pass" if not failures else f"{failures} checks failed")
sys.exit(1 if failures else 0)
