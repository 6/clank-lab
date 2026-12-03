r"""Every number in the paper's tables, figure and results text, from the counts in ../data.

usage: python3 paper_numbers.py DATA_DIR             print the values and the typeset blocks
       python3 paper_numbers.py DATA_DIR PAPER.tex   also check that each appears in the paper
       python3 paper_numbers.py DATA_DIR PAPER.tex --pdf PAPER.pdf SHA256   and in the pinned PDF
       python3 paper_numbers.py DATA_DIR PAPER.tex --pdf-text TEXT          and in extracted text

Each value is computed at full precision from counts and rounded once, to the
precision the paper shows. The typeset blocks are the rows of Tables 1 and 2 and Appendix A,
and the three coordinate lists of Figure 1; each must appear in the paper verbatim.
Table 1's decision row comes from the computed calls. Each table is compared as one ordered
sequence, in the source and the PDF alike: its header row, its rows, then its caption (and, in the
source, its label), the tables in the order they appear. So a row moved to another table, two rows
reversed, a row repeated, or two tables' grids, captions or labels exchanged each fail, naming
the table and whose grid or caption it holds.

Two layers check the paper's numbers.

The source layer reads paper.tex. Every other number in it, from the title to the end of the
appendices (the reference list and the figure's axis layout excepted), must lie inside a phrase
listed here, and every listed phrase must appear; a number outside them fails. A number here is
a run of digits, with any sign before it, or a number word (zero to twenty, the tens, hundred,
thousand, million, twice, half, third, quarter, single, double, triple). The LaTeX minus forms
\(-\), $-$, \ensuremath{-}, \text{-}, \mbox{-}, \hbox{-}, \textrm{-}, \mathrm{-}, \textminus and
{-} first become the Unicode minus. A sign is a hyphen, Unicode minus, en or em dash, plus or
plus-minus sign, \pm, \mp, or the word minus or negative, seen across the spacing listed at SIGN
below. A sign printed by other source means (a user-defined macro, a saved box) is not seen in
this layer. Three clauses must appear whole, lead-in and computed values together: the abstract's
dosages, Section 6's "The observed values, ..." and Appendix B's between-library counts.

The PDF layer (--pdf) reads the committed paper.pdf, whose SHA-256 must equal the pin check.sh
passes, through Poppler's pdftotext -layout, against the verified source: every listed phrase,
clause and table row, rendered as plain text, appears as often as in the source; every decimal,
comma-grouped number and integer of 23 or more appears exactly as often as in the source (smaller
integers, which LaTeX also generates as pages, sections, citations and axis ticks, are covered by
the phrases and rows); the PDF's tables, in printed order, each found from its header row, read
on consecutive lines cell by cell and followed by its numbered caption, form the same sequences
as the source's, and there are no other table captions; and no number, leading-dot decimal or
number word follows a sign, symbol or the word minus or negative alike, unless a letter, digit or
closing bracket comes directly before the sign (so a sign after a space, an underscore, any
opening quote or bracket, or punctuation counts), across spaces, line breaks, dashes, underscores
and opening quotes or brackets between sign and number, and with words a line break hyphenated
made whole. Only once every real check has passed, so a real failure is reported first, the run
runs the self-tests: in the source, tabulars, captions or labels exchanged between tables and
captions removed must fail; in the PDF's text, the corrupted copies in PDF_CONTROLS must fail,
each prose one again on every layout-only rebuild of its text (a line break at each space, a
hyphenated break in each word), which must itself pass; all of this again from each whole-text
layout in LAYOUTS (every control's text wrapped, or hyphenated across a line break, ligatures for
ff, fi, fl, ffi and ffl, all of these together, and "the usual two copies of 14q" hyphenated as
us-/ual or cop-/ies, so the overlapping control texts are already broken), each of which must
itself pass; ligature_layout must give the other ligature form of a text
(spelled out if it already prints them all) and both forms must read alike; every planted
sign variant (sign_variants) must fail and the UNSIGNED forms must pass. Prose edits match their
text across line breaks, and each rebuild starts from the control's own words, so a text already
broken or hyphenated where it stands is rebuilt like any other. Ligature characters in the
extracted text are read as their letters. The layer
sees what the PDF's text layer encodes, however the source produced it; a sign or digit drawn as
a graphic rather than a character would not be seen.

The source layer's phrases are of these kinds:
  computed     built from values recomputed from ../data, naming the individual or quantity;
  setting      a threshold or parameter, whose literal must appear in the script that applies it;
  expectation  an expected ratio or a date difference, recomputed here from its assumptions;
  validation   the port's validation summary, data/rohrlach-validation.tsv, which
               validate_rohrlach.sh regenerates (the quick check does not rerun it);
  file list    counts from the project's file list, asserted by reproduce_batch.sh;
  cited        values from cited sources, listed but not recomputed;
  screen       the preliminary discovery screen of the paper's Appendix B, not recomputed;
  identifier   names that contain digits (samples, chromosomes, accessions, sections);
  pronoun      "one" used as a pronoun, which counts nothing.
"""
import csv
import hashlib
import re
import statistics
import subprocess
import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from statistics import median

from assess import SAMPLES
from batch_table import measures
from index_shares import ratios as index_ratios
from call import gates
from structure import FIXED, QSTART, gc_table, load, partner, profile, split_scan

CASES = ("cch130", "cch158")


def f3(x):
    return f"{float(x):.3f}"


WORDS = ("zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen "
         "sixteen seventeen eighteen nineteen twenty").split()


def word(n):
    """The number word the paper uses for a small count."""
    return WORDS[n]


def strata(d):
    counts = {}
    for name in ("damage-counts.tsv", "damage-counts-cch158.tsv"):
        with (d / name).open() as f:
            for r in csv.DictReader(f, delimiter="\t"):
                counts[r["sample"], r["group"]] = (int(r["chr21"]), int(r["other_autosomes"]))
    for name in ("flowcells.tsv", "flowcells-cch158.tsv"):
        with (d / name).open() as f:
            for r in csv.DictReader(f, delimiter="\t"):
                if r["chrom"].isdigit() and 1 <= int(r["chrom"]) <= 22:
                    v = counts.setdefault((r["sample"], r["flowcell"]), (0, 0))
                    k = int(r["q30"])
                    counts[r["sample"], r["flowcell"]] = (v[0] + k, v[1]) if r["chrom"] == "21" else (v[0], v[1] + k)

    def ratio(case, group, ref=FIXED):
        k, n = counts[case, group]
        return Q(k, n) / median(Q(*counts[s, group]) for s in ref)
    return ratio


def compute(data):
    d = Path(data)
    m = measures(d / "batch-windows.tsv", d / "batch-aadr.tsv")
    others = [s for s in m if s not in CASES]
    v = {}
    for s in CASES + ("cch135",):
        r = m[s]["R"]
        rest = [x for c, x in r.items() if c != 21]
        v[f"{s} R21"] = f3(r[21])
        v[f"{s} other autosomes"] = f"{f3(min(rest))}--{f3(max(rest))}"
        v[f"{s} AADR"] = f3(m[s]["aadr"])
        if s in CASES:
            v[f"{s} AADR calls"] = f"{m[s]['aadr_calls']:,}"
            v[f"{s} intervals"] = f"{f3(min(m[s]['arms']))}--{f3(max(m[s]['arms']))}"
    lo = min(min(x for c, x in m[s]["R"].items() if c != 21) for s in CASES)
    hi = max(max(x for c, x in m[s]["R"].items() if c != 21) for s in CASES)
    v["both, other autosomes"] = f"between {lo:.2f} and {hi:.2f}"
    r21 = [m[s]["R"][21] for s in others]
    v["26 others R21"] = f"{f3(min(r21))} and {f3(max(r21))}"
    v["26 others R21 SD"] = f"{statistics.pstdev(float(x) for x in r21):.3f}"
    v["26 others AADR missing"] = str(sum(m[s]["aadr_calls"] is None for s in others))
    v["26 others AADR under 500 calls"] = str(sum(m[s]["aadr_calls"] is not None and m[s]["aadr_calls"] < 500
                                               for s in others))
    ev = [m[s]["aadr"] for s in others if m[s]["aadr_calls"] is not None and m[s]["aadr_calls"] >= 500]
    v["26 others AADR evaluable"] = str(len(ev))
    v["26 others AADR range"] = f"{f3(min(ev))} to {f3(max(ev))}"

    idx = index_ratios(d / "index-counts.tsv")
    v["index individuals"] = str(len(idx))
    top = {s: r for r, s, *_ in idx}
    v["cch130 index"], v["cch158 index"] = f3(top["cch130"]), f3(top["cch158"])
    v["next index"] = f3(max(r for r, s, *_ in idx if s not in CASES))

    ratio = strata(d)
    for s in CASES:
        v[f"{s} damage"] = f3(ratio(s, "terminal_CT_or_GA"))
        v[f"{s} under 60"] = f3(ratio(s, "length_lt60"))
        v[f"{s} 60 and over"] = f3(ratio(s, "length_ge60"))
        v[f"{s} flow cells"] = f"{f3(ratio(s, 'H3YGVDSXY'))} and {f3(ratio(s, 'HYLNNDSXX'))}"
        v[f"{s} without cch176"] = f3(ratio(s, "all", [t for t in FIXED if t != "cch176"]))

    data_w = load(d / "batch-windows.tsv")
    gc = gc_table(d / "reference.tsv")
    z = {}
    for s in CASES + FIXED:
        raw, adj = profile(data_w, gc, s)
        z[s] = abs(split_scan(adj)[0])
        if s in CASES:
            v[f"{s} GC-adjusted 21q"] = f3(sum(r[1] for r in adj) / sum(r[2] for r in adj))
            v[f"{s} split |z| raw"] = f"{abs(split_scan(raw)[0]):.2f}"
    v["split |z| cases"] = f"{z['cch130']:.2f} and {z['cch158']:.2f}"
    v["split |z| comparison"] = f"{min(z[s] for s in FIXED):.2f} to {max(z[s] for s in FIXED):.2f}"
    part = {}
    for s in CASES + FIXED:
        for c in (13, 14, 15, 22):
            part[s, c, "whole"] = partner(data_w, s, c, 0, 10 ** 10)
            part[s, c, "proximal"] = partner(data_w, s, c, QSTART[c], QSTART[c] + 5_000_000)
    for kind in ("whole", "proximal"):
        cs = [part[k] for k in part if k[0] in CASES and k[2] == kind]
        ct = [part[k] for k in part if k[0] in FIXED and k[2] == kind]
        v[f"partner {kind}, cases"] = f"{f3(min(cs))}--{f3(max(cs))}"
        v[f"partner {kind}, comparison"] = f"{f3(min(ct))}--{f3(max(ct))}"

    with open(d / "rohrlach-posterior.tsv") as f:
        post = list(csv.DictReader(f, delimiter="\t"))
    v["posterior individuals"] = str(sum(int(r["autosomal_reads"]) >= 100_000 for r in post))
    top_other = max(float(r["posterior_trisomy21"]) for r in post
                    if r["sample"] not in CASES and int(r["autosomal_reads"]) >= 100_000)
    mant, exp = f"{top_other:.1e}".split("e")
    v["largest other posterior"] = f"{mant}\\times10^{{{int(exp)}}}"

    for s in CASES:
        v[f"{s} chromosomes 13 and 18"] = f"{f3(m[s]['R'][13])} and {f3(m[s]['R'][18])}"
    for s, c, kind in (("cch130", 14, "whole"), ("cch130", 15, "whole"), ("cch130", 13, "proximal"),
                       ("cch158", 14, "whole"), ("cch158", 15, "proximal")):
        ct = [part[t, c, kind] for t in FIXED]
        v[f"{s} chr{c} {kind}"] = f"{f3(part[s, c, kind])}; {'reference ' if s == 'cch130' and c == 14 else ''}{f3(min(ct))}--{f3(max(ct))}"
    v["cch130 chr14 whole"] = f"chromosome 14 in both ({f3(part['cch130', 14, 'whole'])}; reference {f3(min(part[t, 14, 'whole'] for t in FIXED))}--{f3(max(part[t, 14, 'whole'] for t in FIXED))})"
    assert f3(part['cch158', 14, 'whole']) == f3(part['cch130', 14, 'whole'])
    del v["cch158 chr14 whole"]
    low = {r["sample"]: r for r in post if int(r["autosomal_reads"]) < 10_000}
    v["low-read individuals"] = " and ".join(f"{s} ({int(low[s]['autosomal_reads']):,})" for s in ("cch185", "cch068"))
    v["low-read shares"] = f"{float(low['cch185']['factor']):.2f} and {float(low['cch068']['factor']):.2f}"
    with open(d / "gc-sensitivity.tsv") as f:
        gm = {(r["sample"], r["minimum_mean_map"]): r for r in csv.DictReader(f, delimiter="\t")}
    v["cch130 GC and mappability"] = f3(Q(gm["cch130", "0.900"]["median_ratio"]))

    with open(d / "library-discordance.tsv") as f:
        disc = {(r["region"], r["comparison"]): r for r in csv.DictReader(f, delimiter="\t")}
    x = {k: f"{int(disc['nonPAR_X', k]['discordant_pairs'])} of {int(disc['nonPAR_X', k]['base_pairs'])}"
         for k in ("between", "within_cch158", "within_cch130")}
    v["X read pairs"] = f"{x['between']} pairs, against {x['within_cch158']} and {x['within_cch130']} pairs"
    with open(d / "library-clusters.tsv") as f:
        cl = next(csv.DictReader(f, delimiter="\t"))
    if int(cl["shared_cluster_ids"]) != 0:
        raise SystemExit("the two libraries share cluster identifiers")
    v["cluster identifiers"] = f"{int(cl['cch158_unique_chr21']):,} distinct in cch158 and {int(cl['cch130_unique_chr21']):,} in cch130"

    # Values quoted for named individuals, in the exact phrases the paper uses, so that a
    # value attached to the wrong individual fails.
    ph = [
        f"cch130's and cch158's six 21q interval ratios range over {v['cch130 intervals']} and "
        f"{v['cch158 intervals']}, and their AADR ratios rest on {v['cch130 AADR calls']} and "
        f"{v['cch158 AADR calls']}",
        f"cch135 has $R_{{21}}={v['cch135 R21']}$",
        f"This index ratio is {v['cch130 index']} for cch130 and {v['cch158 index']} for cch158",
        f"is {v['cch130 GC-adjusted 21q']} for cch130 and {v['cch158 GC-adjusted 21q']} for cch158",
        f"$|z|$ {v['split |z| cases']} in cch130 and cch158",
        f"{v['cch130 split |z| raw']} in cch130 and {v['cch158 split |z| raw']} in cch158",
        f"give {v['cch130 chromosomes 13 and 18']} for cch130 and {v['cch158 chromosomes 13 and 18']} for cch158",
        f"read pairs from the {word(len(CASES))} libraries disagreed at {v['X read pairs']} within cch158 and within cch130",
        f"A separate estimate for cch130 uses only windows",
        f"whole chromosome 15 in cch130 ({v['cch130 chr15 whole']})",
        f"proximal stretches of chromosome 13 in cch130 ({v['cch130 chr13 proximal']})",
        f"and chromosome 15 in cch158 ({v['cch158 chr15 proximal']})",
        f"whole {v['cch130 chr14 whole']}",
        f"{v['low-read individuals']}, near one; their chromosome 21 shares, {v['low-read shares']} times",
    ]
    ph += textual(d, v, m, others, part, post, gm)
    bound = {"computed": ph, "expectation": expectations(v, m), "cited": CITED, "screen": SCREEN,
             "setting": [x for x, _, _ in SETTINGS], "file list": [x for x, _ in FILE_LIST],
             "pronoun": PRONOUNS}
    # The abstract's dosage clause, whole: its lead-in, both computed values and their individuals.
    ph.insert(0, abstract_clause(v))
    # Single values that must share a sentence with the individual they describe.
    sentences = [(v["cch130 GC and mappability"], "cch130")]

    # Typeset blocks.
    t = []
    t.append("Chromosome 21 reads & " + " & ".join(f"{m[s]['chr21']:,}" for s in CASES + ("cch135",)) + r"\\")
    t.append("Autosomal reads & " + " & ".join(f"{m[s]['autosomal']:,}" for s in CASES + ("cch135",)) + r"\\")
    t.append("$R_{21}$ & " + " & ".join(v[f"{s} R21"] for s in CASES + ("cch135",)) + r"\\")
    t.append("$R_c$, other autosomes & " + " & ".join(v[f"{s} other autosomes"] for s in CASES + ("cch135",)) + r"\\")
    t.append("AADR ratio, chromosome 21 & " + " & ".join(v[f"{s} AADR"] for s in CASES + ("cch135",)) + r"\\")
    t.append("21q intervals above 1.20 & " + " & ".join(f"{sum(x > Q(6, 5) for x in m[s]['arms'])} of 6"
                                                         for s in CASES + ("cch135",)) + r"\\")
    # The decision row comes from the computed calls.
    t.append("Meets the criteria for trisomy 21? & " + " & ".join(
        "yes" if all(all(g.values()) for g in gates(m[s])) else "no" for s in CASES + ("cch135",)) + r"\\")
    app = []
    for c in range(1, 23):
        rng = [m[s]["R"][c] for s in others]
        cells = []
        for s in CASES:
            val = f3(m[s]["R"][c])
            cells += [f"{m[s]['reads'][c]:,}", r"\textbf{" + val + "}" if c == 21 else val]
        app.append(f"{c} & " + " & ".join(cells) + f" & {f3(min(rng))}--{f3(max(rng))}" + r"\\")
    st = []
    for label, key in (("With a terminal damage mismatch", "damage"), ("Shorter than 60 bases", "under 60"),
                       ("60 bases or longer", "60 and over")):
        st.append(f"{label} & " + " & ".join(v[f"{s} {key}"] for s in CASES) + r"\\")
    for i, fc in enumerate(("H3YGVDSXY", "HYLNNDSXX")):
        st.append(f"Flow cell {fc} & " + " & ".join(v[f"{s} flow cells"].split(" and ")[i] for s in CASES) + r"\\")
    st.append("Comparison without cch176 & " + " & ".join(v[f"{s} without cch176"] for s in CASES) + r"\\")
    ph.append(f"The first {word(len(st) - 1)} rows restrict every library")
    # Each table's header row, built from the order its columns are computed in.
    t.insert(0, "Measurement & " + " & ".join(CASES) + r" & negative control cch135\\")
    st.insert(0, r"Reads used for $R_{21}$ & " + " & ".join(CASES) + r"\\")
    app.insert(0, "Autosome & " + " & ".join(f"{s} reads & {s} $R_c$" for s in CASES)
               + f" & other {len(others)}, range of $R_c$" + r"\\")
    # Each table's label and caption, which stay bound to its grid.
    captions = [
        ("tab:main", "The confirmation test. Ratios compare each individual with the median of the four reference "
                     "individuals; cch135, one of them, is compared with the other three."),
        ("tab:strata", f"$R_{{21}}$ within subsets of reads. The first {word(len(st) - 2)} rows restrict every library "
                       "to the stated reads; the last uses all reads and omits cch176, a relative of both cases, "
                       "from the reference group."),
        ("tab:autosomes", "Reads with mapping quality at least 30 and the dosage ratio $R_c$ for both individuals, and "
                          f"the range of $R_c$ among the {len(others)} other individuals of the comparison set, each "
                          "against the reference group (a reference individual against the other three)."),
    ]
    for s in CASES:
        for key in ("damage", "under 60", "60 and over", "flow cells", "without cch176"):
            del v[f"{s} {key}"]
    fig = {
        "cch130": " ".join(f"({c - 0.18:.2f},{f3(m['cch130']['R'][c])})" for c in range(1, 23)),
        "cch158": " ".join(f"({c + 0.18:.2f},{f3(m['cch158']['R'][c])})" for c in range(1, 23)),
        "others": " ".join(f"({c},{f3(m[s]['R'][c])})" for s in others for c in range(1, 23)),
    }
    return v, t, st, app, fig, ph, sentences, bound, captions


HERE = Path(__file__).resolve().parent

# setting: (phrase in the paper, script that applies it, literal that script uses)
SETTINGS = [
    ("mapping quality at least 30", "bam_counts.py", "record.mapping_quality < 30"),
    ("six contiguous 5-megabase intervals of the long arm of chromosome 21 (21q), spanning 15--45~Mb",
     "batch_table.py", "ARMS = [(15 + 5 * i) * 1_000_000 for i in range(6)]"),
    ("the 1-megabase windows", "bam_counts.py", "// 1_000_000"),
    ("$1.30\\le R_{21}\\le1.70$", "call.py", "Q(130, 100) <= r21 <= Q(170, 100)"),
    ("$R_{21}$ at least 0.15 above", "call.py", "r21 - max(others) >= Q(15, 100)"),
    ("every other $R_c$ within $[0.80,1.20]$", "call.py", "min(others) >= Q(80, 100) and max(others) <= Q(120, 100)"),
    ("and at least 5,000 chromosome 21 reads. Extent", "call.py", 'm["chr21"] >= 5000'),
    ("Extent: at least five of the six 21q interval ratios above 1.20. Agreement", "call.py",
     "sum(x > Q(120, 100) for x in m[\"arms\"]) >= 5"),
    ("Extent: at least five of the six 21q interval ratios", "batch_table.py",
     "ARMS = [(15 + 5 * i) * 1_000_000 for i in range(6)]"),
    ("at least four windows on each side", "structure.py", "range(4, len(rows) - 3)"),
    ("at least five windows on the other autosomes", "structure.py", "len(v) >= 5"),
    ("keeping classes with at least five windows on other autosomes", "gc_sensitivity.py",
     'bins[("other", g)] >= 5'),
    ("scaled by the two individuals' counts on the other autosomes", "gc_sensitivity.py",
     'Fraction(counts["other", g][subject], counts["other", g][s])'),
    ("removing a third of cch130's chromosome 21 reads", "corruption.py", "2 * int(row[k]) // 3"),
    ("the index counts of these alignments form one group", "rohrlach_model.py",
     "treat the rows of index_shares.py --counts as one protocol group"),
    ("an AADR ratio of at least 1.25 from at least 500 chromosome 21 positions", "call.py", 'm["aadr"] >= Decimal("1.25")'),
    ("at least 500 chromosome 21 positions with a genotype. The protocol", "call.py", 'm["aadr_calls"] >= 500'),
    ("at least 5,000 chromosome 21 reads and 500 such positions", "assess.py",
     "min(counts[s][30][21] for s in SAMPLES) >= 5000"),
    ("and 500 such positions", "assess.py", "min(calls[s][21] for s in SAMPLES) >= 500"),
    ("$R_{21}$ within $[0.85,1.15]$", "assess.py", 'Q("0.85") <= r <= Q("1.15")'),
    ("an AADR ratio within $[0.80,1.20]$", "assess.py", 'Q("0.80")'),
    ("below the threshold of 1.30", "call.py", "Q(130, 100) <= r21"),
    ("21q intervals above 1.20", "call.py", "x > Q(120, 100)"),
    ("at least 200,000 mapped autosomal reads", "index_shares.py", "MINIMUM = 200_000"),
    ("base quality at least 20", "damage_counts.py", "qualities[0] >= 20"),
    ("Shorter than 60 bases", "damage_counts.py", "span < 60"),
    ("60 bases or longer", "damage_counts.py", "span < 60"),
    ("individuals with at least 100,000 reads and scores every individual with more than 1,000",
     "rohrlach_model.py", "r[3] > 1000]"),
    ("individuals with at least 100,000 reads and scores", "rohrlach_model.py", "r[3] >= 1e5"),
    ("every individual with more than 1,000 reads; no individual", "rohrlach_model.py", "r[3] > 1000]"),
    ("which side of 0.5 the posterior falls", "rohrlach_model.py", '> 0.5) == (float(table[s]["post.t21"]) > 0.5)'),
    ("the port accepts up to $10^{-6}$", "rohrlach_model.py", "scaled > 1e-6"),
    ("relative tolerance of $10^{-4}$", "posterior_table.py", "REL_TOL = 1e-4"),
    ("uses 1-megabase windows of the hg19 reference", "bam_counts.py", "// 1_000_000"),
    ("reads of mapping quality at least 30 starting in the window", "bam_counts.py", "record.mapping_quality < 30"),
    ("at least 900,000 A, C, G or T bases", "structure.py", '>= 900_000'),
    ("fewer than 50 reads in it", "structure.py", "if min(ctl) < 50:"),
    ("rounded one-percentage-point GC bin", "structure.py", 'round(100 * int(r["gc"]) / int(r["acgt"]))'),
    ("full 1-megabase windows that are at least 90\\% unambiguous sequence", "gc_sensitivity.py",
     "width != 1_000_000 or 10 * acgt < 9 * width"),
    ("with at least 90\\% of the window covered by the track", "gc_sensitivity.py",
     'Fraction(a["map_covered_fraction"]) < Fraction(9, 10)'),
    ("a mean 50-mer mappability of at least 0.90; a mean of 0.90 still allows some 50-mers",
     "gc_sensitivity.py", "for threshold in (0.90,"),
    ("(2-percentage-point classes) and mappability (classes of 0.05)", "gc_sensitivity.py",
     "group = (50 * gc // acgt, min(19, int(20 * map_mean)))"),
    ("over the 5 megabases of each long arm nearest the centromere", "structure.py", "QSTART[c] + 5_000_000"),
    ("19--24~Mb of chromosomes 13 and 14, 20--25~Mb of chromosome 15 and 16--21~Mb of chromosome 22", "structure.py",
     "QSTART = {13: 19_000_000, 14: 19_000_000, 15: 20_000_000, 21: 14_000_000, 22: 16_000_000}"),
    ("the 5 megabases of each long arm nearest the centromere (Appendix", "structure.py", "QSTART[c] + 5_000_000"),
    ("Reporting results for individuals with at least 100,000 reads is our choice", "paper_numbers.py",
     'int(r["autosomal_reads"]) >= 100_000'),
    ("the 500-position rule to the confirmation test", "call.py", 'm["aadr_calls"] >= 500'),
]

# cited: values from the cited sources, listed but not recomputed.
CITED = [
    "dated to 6775--6700 BCE", "date to 6775--6700 BCE~", "as 6775--6700 BCE", "in 3629--3371 BCE",
    "(Cassidy et al., Nature, 2020)", "(Science, 2025)", "analyzed 131 of its genomes",
    "between 7100 and 5950 BCE", "``nearly 10,000 ancient human individuals''",
    "``preterm skeleton (36-38 weeks gestation)''", "``Premature foetus (36 weeks)''",
    "report for 1999", "is 0.108-fold and 0.055-fold (Yüncü et al.'s Data S2)",
    "at 0.11-fold and 0.055-fold coverage", "estimates below 0.2\\%",
    "samples with at least 10,000 reads and screen samples with at least 1,000~",
    "Wikipedia's list of 2026 bioarchaeology",
    "``six cases of trisomy 21 (Down syndrome) and one case of trisomy 18", "records nine burials in Space 163",
    "``three adults and six infants", "estimated third degree", "``no single osteological marker",
    "We used two data products from Yüncü et al.'s sequencing", "records one sampled allele",
    "comes from a single preparation", "contributed one preparation of DNA (a library), read on two flow cells",
    "One preparation each.", "come from one library made from one petrous bone",
    "with a single merged alignment", "some with millions of reads, have only single-run alignments",
]

# screen: the preliminary discovery screen (paper Appendix B), not recomputed here.
SCREEN = [
    "Within groups of at least 30 individuals",
    "below 0.10, from 0.10 to 0.30, from 0.30 to 0.60, and 0.60 or more",
    "Of the 19,118 ancient AADR entries it assessed, 18,941 fell in such groups, and 14,558 of these had "
    "at least 2,000 chromosome 21 positions with a genotype; cch130's group was the 1,345 shotgun entries",
    "normalized ratio was at least 1.30, $z$ at least 5 and at least 2,000 positions",
    "at 1.53 ($z$ 11.7)", "the 2,000-position rule",
    "a chromosome 21 share of autosomal reads 1.561 times their mean",
    "Counts of reads of mapping quality at least 30 in cch130's alignment",
    "data-type entry up to its first comma or dot, cut at twelve characters",
    "divided by the larger of $10^{-6}$ and 1.4826 times the median absolute deviation",
    "at 1.15, below its 1.30 threshold", "Its three flags therefore neither estimate",
    "(the screen's entry counts, its 1.53 and $z$ of 11.7, and the three-individual ratio of 1.561)",
    "each of these three chromosomes", "one of four coverage classes", "It flagged one of the three chromosomes",
    "It flagged three individuals at chromosome 21: two of Rohrlach et al.'s",
    "against three individuals from the same processing", "include none of the screen's three",
]

# pronoun: "one" standing for a noun already named, which counts nothing.
PRONOUNS = [
    "metadata; one, cch135, is", "and one, cch176, is a relative", "cch176 is one of the Building 6",
    "cch135, one of them,", "they argue against one depleted", "not against one these filters",
    "than the one that ran the screen", "with the recorded one",
    "from one in a large majority",
]

# file list: counts asserted by reproduce_batch.sh from the project's ENA file report.
FILE_LIST = [("Of the 30 individuals with submitted FASTQ files from both flow cells", "(len(indexed), both) != (384, 30)"),
             ("Of the 384 individuals with indexed alignments in the project", "(len(indexed), both) != (384, 30)")]

# identifier: names that contain digits.
IDENTIFIERS = [
    r"\bcch\d+(?:\.SG)?", r"\b(?:PN07|YUN039|LAZ019|HKI002|CRU013|MUM001|ERE006)\b", r"Individual\\_\d+",
    r"\bERR\d+", r"\bPRJEB\d+", r"\bH3YGVDSXY\b", r"\bhs37d5\b", r"\bhg19\b", r"\bv66\.p1\b", r"\bREADv2\b",
    r"wgEncodeCrgMapabilityAlign50mer", r"\bSHA-256\b", r"\bMD5\b", r"\b50-mer\b",
    r"\bData S\d+(?:(?:,| and) S\d+)*", r"Fig\.~4A", r"Figure~1\b", r"Table~1\b", r"Section~1\b",
    r"Space 163", r"Building 6", r"B6\.2/Sp163\.2", r"unit (?:4328|4438)\b", r"burial (?:442|487)\b",
    r"December 2, 2026", r"\b21q\b", r"_\{21\}", r"\\ln\(1-p\)", r"\\max\(1,\|\\mathrm\{BF\.21\}\|\)", r"BF\.21",
    r"\b(?:trisomy|Trisomy) (?:21|18)\b",
    r"\b[Cc]hromosomes? (?:2[0-2]|1\d|\d)\b(?:(?:,| and| or),? (?:2[0-2]|1\d|\d)\b)*",
    r"https?://\S+?\}", r"orcid\.org/[\d-]+", r"\b\d{1,2}q\b", r"partner \(13, 14, 15 or 22\)",
    r"on autosomes other than 21", r"version-one supplement",
]


def abstract_clause(v):
    """The abstract's dosage clause, from its fixed lead-in through both computed values."""
    return (f"each child has {v['cch130 R21']} times (cch130) and {v['cch158 R21']} times (cch158) as much "
            f"chromosome 21 DNA as {word(len(FIXED))} individuals sequenced alongside them")


def clauses(v):
    """The clauses that must appear whole, lead-in and computed values together, in the source and
    in the PDF's extracted text: the abstract's dosages, Section 6's and Appendix B's counts."""
    return [abstract_clause(v),
            f"The observed values, {v['cch130 R21']} and {v['cch158 R21']}, lie at or slightly above 1.5",
            f"read pairs from the {word(len(CASES))} libraries disagreed at {v['X read pairs']} within cch158 and within cch130"]


# ---- The PDF layer -------------------------------------------------------------------------
# It reads `pdftotext -layout` output of the pinned PDF and checks it against the verified source:
#   phrases  every listed phrase (all kinds), every clause and every typeset row, rendered as plain
#            text, appears in the PDF as often as in the source (compared without spaces or
#            hyphens, so line breaks and hyphenation do not matter);
#   numbers  every decimal, comma-grouped number and integer of 23 or more appears in the PDF exactly
#            as often as in the source, plus the figure's y-axis tick labels (LaTeX generates
#            pages, sections, citation numbers and the x-axis ticks 1-22, so smaller integers are
#            checked through the phrases and rows instead);
#   tables   the PDF's tables, in printed order, each its header row, rows and numbered caption,
#            equal the source's, and no other line begins a table caption;
#   signs    no number, leading-dot decimal or number word follows a sign: a minus, hyphen, dash,
#            plus, plus-minus or unmapped control character, or the word minus or negative, unless
#            a letter, digit or closing bracket comes directly before it (a range, an exponent or
#            an identifier); after a space, an underscore, any opening quote or bracket, or
#            punctuation it counts. Spaces, line breaks, dashes, underscores and opening quotes or
#            brackets may come between sign and number, and the text is read again with each
#            word a line break hyphenated made whole.
# It sees what the PDF's text layer encodes, however the source produced it; a sign or digit
# drawn as a graphic rather than a character would not be seen.
PDF_SIGN = ("(?<![^\\W_])(?<![)\\]}])(?:[-+\u2212\u2010-\u2015\u00b1\ufe63\uff0d\x00-\x08\x0b\x0e-\x1f]"
            "|minus(?![^\\W_])|negative(?![^\\W_]))"  # the same left boundary for marks and words
            "[\\s_\\-\u00ad\u2010-\u2015\u2212'\"\u2018\u201c(\\[{]*"  # then spaces, breaks, dashes, quotes
            "(?:\\d|\\.\\d|")  # and a number, leading-dot decimal or number word (PDF_NUMBER_WORD, below)
TOKEN = re.compile(r"(?<![\d.])\d+(?:,\d{3})*(?:\.\d+)?|(?<![\d])\.\d+")
YTICKS = re.compile(r"ytick=\{([\d.]+),([\d.]+),\.\.\.,([\d.]+)\}")


def pdf_text(pdf):
    """The PDF's text layer, as Poppler's pdftotext extracts it with its layout."""
    try:
        return subprocess.run(["pdftotext", "-enc", "UTF-8", "-layout", str(pdf), "-"], check=True,
                              capture_output=True, text=True).stdout
    except FileNotFoundError:
        raise SystemExit("the PDF check needs Poppler's pdftotext")


# Typographic ligatures, which a font may leave unmapped in the PDF's text, as their letters.
LIGATURES = {0xfb00: "ff", 0xfb01: "fi", 0xfb02: "fl", 0xfb03: "ffi", 0xfb04: "ffl", 0xfb05: "st", 0xfb06: "st"}


def pdf_lines(text):
    """The PDF's lines, page by page, without each page's closing page number, ligatures spelled out."""
    lines = []
    for page in text.translate(LIGATURES).split("\f"):
        rows = page.rstrip().split("\n")
        if rows and rows[-1].strip().isdigit():
            rows = rows[:-1]
        lines += rows + [""]  # a page ends a paragraph
    return lines


def tight(x):
    """Text without spaces or hyphens, quotes made straight."""
    x = x.translate({0x2019: "'", 0x2018: "'", 0x201c: '"', 0x201d: '"', 0xad: None})
    return re.sub(r"[\s\-]", "", x)


def plain(x, strict=True):
    """A listed phrase or row as the PDF's text shows it, or None if it is not simple LaTeX
    (strict); otherwise any remaining command is dropped, as for the whole source body."""
    x = x.replace("``", '"').replace("''", '"').replace("---", "\u2014").replace("--", "\u2013")
    x = x.replace("\\_", "\x00").replace("\\%", "%").replace("~", " ").replace("\\\\", " ")
    x = re.sub(r"\\(?:le|leq)(?![A-Za-z])", "\u2264", x)
    x = re.sub(r"\\(?:ge|geq)(?![A-Za-z])", "\u2265", x)
    x = x.replace("\\times", "\u00d7")
    x = re.sub(r"\$([^$]*)\$", lambda mm: mm.group(1).replace("-", "\u2212"), x)
    x = re.sub(r"\\(?:textbf|emph|textit|texttt|mathrm)\{", "{", x)
    x = re.sub(r"\\[,;:! ]", " ", x)
    if re.search(r"\\[A-Za-z]", x):
        if strict:
            return None
        x = re.sub(r"\\[A-Za-z]+\*?", " ", x)
    return re.sub(r"[{}_^&]", " ", x).replace("\x00", "_")


def source_tokens(text):
    """Numbers the verified source shows: body, references and captions, without labels,
    cross-references, comments, the figure's coordinates and axis options, or link targets."""
    b = text[text.index(r"\title{"):text.index(r"\end{document}")]
    b = re.sub(r"(?<!\\)%.*", " ", b)
    b = re.sub(r"\\(?:label|ref|cite|eqref|pageref)\{[^}]*\}", " ", b)
    b = re.sub(r"coordinates \{[^}]*\}", " ", b)
    b = re.sub(r"\\begin\{axis\}\[.*?\]\s*(?=\\addplot)", " ", b, flags=re.S)
    b = re.sub(r"\\addplot\[[^\]]*\]", " ", b)
    b = re.sub(r"\{(1\.0|1\.5)\};", " ", b)
    b = re.sub(r"\\href\{[^}]*\}", " ", b)  # a link's target is not printed, its text is
    b = re.sub(r"\\(?:usepackage|begin|end|documentclass)(?:\[[^\]]*\])?\{[^}]*\}", " ", b)
    b = re.sub(r"\\[A-Za-z]+", " ", b)
    counts = Counter(TOKEN.findall(" ".join(b.split())))
    tick = YTICKS.search(text)
    if tick:  # the y-axis labels, printed to one decimal
        lo, step, hi = (Q(x) for x in tick.groups())
        step -= lo
        y = lo
        while y <= hi:
            counts[str(int(y)) if y.denominator == 1 else f"{float(y):.1f}"] += 1  # pgfplots prints 1.0 as 1
            y += step
    return counts


def braced(s, i):
    """The text inside the brace group that opens at s[i]."""
    depth = 0
    for j in range(i, len(s)):
        if s[j] in "{}" and s[j - 1] != "\\":
            depth += 1 if s[j] == "{" else -1
            if depth == 0:
                return s[i + 1:j]
    return s[i + 1:]


def tables(source):
    """Each tabular of the source, in order, as one sequence: its rows of LaTeX (rules dropped,
    spaces collapsed), then the label and the caption of the table float that holds it."""
    floats = [(mm.start(), mm.end()) for mm in
              re.finditer(r"\\begin\{table\*?\}.*?\\end\{table\*?\}", source, flags=re.S)]
    found = []
    for mm in re.finditer(r"\\begin\{tabular\}\{[^}]*\}(.*?)\\end\{tabular\}", source, flags=re.S):
        body = re.sub(r"\\(?:toprule|midrule|bottomrule|hline)(?![A-Za-z])", " ", mm.group(1))
        rows = [" ".join(r.split()) for r in body.split("\\\\") if r.strip()]
        env = next((source[a:b] for a, b in floats if a < mm.start() < b), "")
        labels = re.findall(r"\\label\{([^}]*)\}", env)
        captions = [" ".join(braced(env, c.end() - 1).split())
                    for c in re.finditer(r"\\caption(?:\[[^\]]*\])?\{", env)]
        found.append(rows + [f"label: {' | '.join(labels) or 'none'}",
                             f"caption: {' | '.join(captions) or 'none'}"])
    return found


def canonical(groups, captions):
    """The computed tables, in the paper's order, each as one sequence: header row, rows, then
    its label and caption, so a grid stays bound to its own caption."""
    return [[" ".join(r.removesuffix("\\\\").split()) for r in rows] + [f"label: {label}", f"caption: {caption}"]
            for rows, (label, caption) in zip(groups, captions)]


def _caption(row):
    """A caption row without the number the PDF prints before it."""
    return re.sub(r"^Table\d+:", "", row[0] if isinstance(row, list) else row)


def _cells(row):
    return " | ".join(row) if isinstance(row, list) else row


def table_failures(found, expected, where):
    """One ordered comparison for the source and the PDF alike: the same number of tables, in the
    order they appear, each exactly its own sequence of rows and caption (and, in the source, label),
    none missing, moved, repeated, added or exchanged with another table's."""
    out = []
    if len(found) != len(expected):
        out.append(f"{where}: {len(found)} tables, {len(expected)} expected")
    for n, (got, want) in enumerate(zip(found, expected), start=1):
        if got == want:
            continue
        k = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b), min(len(got), len(want)))
        note = ""
        grid = [i for i, e in enumerate(expected, start=1) if got[:1] == e[:1]]
        caption = [i for i, e in enumerate(expected, start=1) if got and _caption(got[-1]) == _caption(e[-1])]
        if grid and grid != [n]:
            note += f"; it holds table {grid[0]}'s grid"
        if caption and caption != [n]:
            note += f"; it has table {caption[0]}'s caption"
        out.append(f"{where} table {n}: {len(got)} rows, {len(want)} expected; row {k + 1} is "
                   f"{_cells(got[k]) if k < len(got) else 'missing'}, "
                   f"expected {_cells(want[k]) if k < len(want) else 'nothing'}{note}")
    return out


CAPTION_LINE = re.compile(r"\s*Table \d+:")


def pdf_tables(lines, headers):
    """The PDF's tables in the order they are printed, each as a grid of cells (the layout separates
    cells by two or more spaces) followed by its caption: a grid starts at a line whose first cell is
    an expected header's first cell and takes every following line that splits into two or more
    cells, blank lines skipped, up to the first that does not; its caption is that line, which must
    begin "Table N:", and the lines after it up to a blank line."""
    split = [[c for c in re.split(r"\s{2,}", line.strip()) if c] for line in lines]
    starts = [i for i, cells in enumerate(split) if len(cells) >= 2 and tight(cells[0]) in headers]
    found = []
    for i in starts:
        grid = []
        while i < len(lines) and not CAPTION_LINE.match(lines[i]) and (not split[i] or len(split[i]) >= 2):
            if split[i]:
                grid.append([tight(c) for c in split[i]])
            i += 1
        caption = []
        while i < len(lines) and lines[i].strip():
            caption.append(lines[i])
            i += 1
        found.append(grid + [[tight(" ".join(caption)) if caption else "no caption after the grid"]])
    return found


def reported(token):
    return "." in token or "," in token or int(token) >= 23


def pdf_signs(lines):
    """Signed numbers in the PDF's text, read with the lines joined, and again with each word that
    a line break hyphenated made whole (so mi-/nus two is seen as minus two)."""
    flat = " ".join(" ".join(lines).split())
    unbroken = re.sub(r"(?<=[^\W\d_])[-\u00ad\u2010]\s+(?=[^\W\d_])", "", flat)
    out = []
    for s in dict.fromkeys((flat, unbroken)):
        for mm in re.finditer(PDF_SIGN + PDF_NUMBER_WORD + ")", s, flags=re.I):
            out.append(f"PDF signed number: ...{s[max(0, mm.start() - 60):mm.end() + 20]}...")
    return list(dict.fromkeys(out))


_EXPECTED = {}


def pdf_expected(source, phrases, groups, captions):
    """What the PDF's text must show, from the verified source: each phrase as plain text with its
    count in the rendered source, the reported numbers' counts and the tables' sequences. Computed
    once per source, since the self-tests compare many copies of the text with the same source."""
    key = (source, tuple(phrases), repr(groups), repr(captions))
    if key not in _EXPECTED:
        body = source[source.index(r"\title{"):source.index(r"\end{document}")]
        body = re.sub(r"(?<!\\)%.*", " ", body)
        body = re.sub(r"\\(?:label|ref|cite|eqref|pageref|href|usepackage|begin|end)\{[^}]*\}", " ", body)
        rendered = tight(plain(body, strict=False))
        listed = []
        for x in dict.fromkeys(phrases):
            p = plain(x)
            listed.append((x, None if p is None else tight(p), None if p is None else rendered.count(tight(p))))
        tokens = {k: n for k, n in source_tokens(source).items() if reported(k)}
        grids = [[[tight(plain(c, strict=False)) for c in r.removesuffix("\\\\").split("&")] for r in g]
                 + [[f"Table{n}:" + tight(plain(caption, strict=False))]]
                 for n, (g, (_, caption)) in enumerate(zip(groups, captions), start=1)]
        _EXPECTED[key] = listed, tokens, grids
    return _EXPECTED[key]


def pdf_check(text, source, phrases, groups, captions):
    """The PDF layer's failures, and how many phrases, numbers and rows it compared."""
    lines = pdf_lines(text)
    flat = " ".join(" ".join(lines).split())
    whole = tight(" ".join(lines))
    missing = []
    listed, want, want_grids = pdf_expected(source, phrases, groups, captions)
    compared = 0
    for x, p, n in listed:
        if p is None:
            missing.append(f"PDF phrase not comparable (LaTeX the checker cannot render): {x}")
            continue
        got = whole.count(p)
        compared += 1
        if got != n:
            missing.append(f"PDF phrase: {x!r} appears {got} times in the PDF's text, {n} in the source")
    got = {k: n for k, n in Counter(TOKEN.findall(flat)).items() if reported(k)}
    for k in sorted(set(want) | set(got)):
        if want.get(k, 0) != got.get(k, 0):
            missing.append(f"PDF number: {k} appears {got.get(k, 0)} times in the PDF's text, "
                           f"{want.get(k, 0)} in the source")
    # Every table whole and in its place: the computed tables, each its header, rows and numbered
    # caption in order, against the PDF's tables in printed order (the comparison the source makes).
    found = pdf_tables(lines, {g[0][0] for g in want_grids})
    missing += table_failures(found, want_grids, "PDF")
    n_captions = sum(1 for x in lines if CAPTION_LINE.match(x))
    if n_captions != len(want_grids):
        missing.append(f"PDF: {n_captions} table captions, {len(want_grids)} expected")
    missing += pdf_signs(lines)
    return missing, (compared, sum(want.values()), sum(map(len, want_grids)))


# The source layer's own table-identity controls: tabulars, captions or labels exchanged between
# tables, or a caption removed, each of which must fail the ordered comparison above.
def _spans(source, part):
    """The spans of each table float's tabular body (0), caption text (1) or label (2), in order."""
    out = []
    for f in re.finditer(r"\\begin\{table\*?\}.*?\\end\{table\*?\}", source, flags=re.S):
        env, a = f.group(), f.start()
        if part == 0:
            mm = re.search(r"\\begin\{tabular\}\{[^}]*\}(.*?)\\end\{tabular\}", env, flags=re.S)
            out.append((a + mm.start(1), a + mm.end(1)))
        elif part == 1:
            mm = re.search(r"\\caption\{", env)
            out.append((a + mm.end(), a + mm.end() + len(braced(env, mm.end() - 1))))
        else:
            mm = re.search(r"\\label\{([^}]*)\}", env)
            out.append((a + mm.start(1), a + mm.end(1)))
    return out


def _source_permute(source, order, part):
    spans = _spans(source, part)
    texts = [source[a:b] for a, b in spans]
    for n in sorted(range(len(spans)), key=lambda n: -spans[n][0]):
        a, b = spans[n]
        source = source[:a] + texts[order[n]] + source[b:]
    return source


def source_table_controls(source, expected):
    """Each exchange of tabulars, captions or labels between tables, in every pair and in rotation,
    and each caption removed, must fail the source's ordered table comparison, naming the table."""
    n_failed = 0
    names = {0: ("tabulars", "it holds table {}'s grid"), 1: ("captions", "it has table {}'s caption"),
             2: ("labels", "expected label: ")}
    for order in ((1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0)):
        first = next(n for n in range(3) if order[n] != n)
        for part, (what, reason) in names.items():
            failures = "\n".join(table_failures(tables(_source_permute(source, order, part)), expected, "source"))
            for want in (f"source table {first + 1}: ", reason.format(order[first] + 1)):
                if want not in failures:
                    raise SystemExit(f"the source check passed {what} in the order {order} without {want!r}:\n{failures}")
            n_failed += 1
    for n, (a, b) in enumerate(_spans(source, 1)):
        failures = "\n".join(table_failures(tables(source[:a] + source[b:]), expected, "source"))
        if f"source table {n + 1}: " not in failures:
            raise SystemExit(f"the source check passed table {n + 1} without its caption")
        n_failed += 1
    return n_failed


# Edits of the PDF's text that must not depend on where its lines break.
def prose_pattern(old):
    """old as a pattern that also matches it typeset across lines: any run of white space for each
    space, and an optional line break, hyphenated or not, after any other character."""
    brk = r"(?:[-\u00ad\u2010]?[ \t]*\n\s*)?"
    out = [r"\s+" if ch == " " else re.escape(ch) for ch in old]
    return brk.join(out[i] for i in range(len(out))).replace(brk + r"\s+" + brk, r"\s+")


def edit_prose(text, old, new):
    """text with its one occurrence of old, however its lines break, replaced by new; the line
    breaks inside it are kept, after new."""
    found = list(re.finditer(prose_pattern(old), text))
    if len(found) != 1:
        raise ValueError(f"{old!r} is in the text {len(found)} times, not once")
    mm = found[0]
    return text[:mm.start()] + new + "\n" * mm.group().count("\n") + text[mm.end():]


def reflows(text, old):
    """Layout-only rebuilds of text around old: a line break at each space of old in turn, and a
    hyphenated break inside each of its words of four letters or more in turn."""
    mm = list(re.finditer(prose_pattern(old), text))
    assert len(mm) == 1, old
    a, span = mm[0].start(), old  # old's own words: a break already in the text is not kept
    out = []
    for i, ch in enumerate(span):
        if ch == " ":
            out.append(span[:i] + "\n" + span[i + 1:])
    for w in re.finditer(r"[^\W\d_]{4,}", span):
        cut = w.start() + len(w.group()) // 2
        out.append(span[:cut] + "-\n" + span[cut:])
    return [text[:a] + x + text[mm[0].end():] for x in out]


# The PDF layer's own corrupted copies of the extracted text, each with the failure it must cause.
def _lines(edit):
    """A control that edits the PDF's text line by line."""
    def apply(text):
        lines = text.split("\n")
        edit(lines)
        return "\n".join(lines)
    return apply


def _at(lines, start):
    return next(i for i, x in enumerate(lines) if x.strip().startswith(start))


def _move_row(lines):  # Table 2's last row moved to the bottom of Table 1
    row = lines.pop(_at(lines, "Comparison without cch176"))
    lines.insert(_at(lines, "Meets the criteria for trisomy 21?") + 1, row)


def _reverse_rows(lines):  # Table 2's last two rows in reverse order
    i, j = _at(lines, "Flow cell HYLNNDSXX"), _at(lines, "Comparison without cch176")
    lines[i], lines[j] = lines[j], lines[i]


def _repeat_row(lines):  # Table 2's final row twice
    i = _at(lines, "Comparison without cch176")
    lines.insert(i + 1, lines[i])


HEADERS = ("Measurement", "Reads used for R21", "Autosome")


def _blocks(lines):
    """Each table's grid and caption as line ranges [start, end), in printed order."""
    out = []
    for h in HEADERS:
        g = next(i for i, x in enumerate(lines) if re.match(r"\s*" + re.escape(h) + r"\s{2,}", x))
        c = next(i for i in range(g, len(lines)) if CAPTION_LINE.match(lines[i]))
        e = next(i for i in range(c, len(lines)) if not lines[i].strip())
        out.append(((g, c), (c, e)))
    return out


def _permute(order, part):
    """Put the tables' grids (part 0) or caption texts (part 1) in the given order, the rest in place."""
    def edit(lines):
        blocks = _blocks(lines)
        texts = []
        for b in blocks:
            a, e = b[part]
            chunk = lines[a:e]
            if part == 1:  # the caption's text, without its number
                chunk = [" ".join(" ".join(chunk).split())]
                chunk = [CAPTION_LINE.sub("", chunk[0]).strip()]
            texts.append(chunk)
        for n, b in sorted(enumerate(blocks), key=lambda x: -x[1][part][0]):
            a, e = b[part]
            new = texts[order[n]]
            lines[a:e] = [f"Table {n + 1}: {new[0]}"] if part == 1 else new
    return edit


def _drop_caption(n):
    def edit(lines):
        a, e = _blocks(lines)[n][1]
        del lines[a:e]
    return edit


def _extra_caption(lines):  # a fourth table caption in the running text
    i = _at(lines, "Both individuals meet every criterion")
    lines[i:i] = ["", "Table 4: The confirmation test.", ""]


TABLE_IDENTITY = []
for _order, _what in (((1, 0, 2), "Tables 1 and 2"), ((2, 1, 0), "Tables 1 and 3"), ((0, 2, 1), "Tables 2 and 3"),
                      ((1, 2, 0), "all three tables in rotation")):
    _first = next(n for n in range(3) if _order[n] != n)
    TABLE_IDENTITY += [
        (f"the grids of {_what} exchanged, captions in place", _lines(_permute(_order, 0)), None,
         [f"PDF table {_first + 1}: ", f"it holds table {_order[_first] + 1}'s grid"]),
        (f"the caption texts of {_what} exchanged, grids in place", _lines(_permute(_order, 1)), None,
         [f"PDF table {_first + 1}: ", f"it has table {_order[_first] + 1}'s caption"])]
TABLE_IDENTITY += [(f"Table {n + 1}'s caption removed", _lines(_drop_caption(n)), None,
                    [f"PDF table {n + 1}: ", "PDF: 2 table captions, 3 expected"]) for n in range(3)]
TABLE_IDENTITY.append(("an extra table caption in the running text", _lines(_extra_caption), None,
                       ["PDF: 4 table captions, 3 expected"]))

PDF_CONTROLS = TABLE_IDENTITY + [
    ("Table 2's last row moved to the bottom of Table 1", _lines(_move_row), None,
     ["PDF table 1: 10 rows, 9 expected", "PDF table 2: 7 rows, 8 expected"]),
    ("Table 2's last two rows reversed", _lines(_reverse_rows), None,
     ["PDF table 2: 8 rows, 8 expected; row 6 is Comparisonwithoutcch176 | 1.546 | 1.518, expected FlowcellHYLNNDSXX"]),
    ("Table 2's final row repeated", _lines(_repeat_row), None, ["PDF table 2: 9 rows, 8 expected"]),
    ("a signed number word after an underscore (_\u2212two)", "the usual two copies of 14q",
     "the usual two copies of 14q. A copy count of _\u2212two is impossible",
     ["PDF signed number: ...", "_\u2212two is impossible"]),
    ("a spelled sign after an underscore (_minus two)", "the usual two copies of 14q",
     "the usual two copies of 14q. A copy count of _minus two is impossible",
     ["PDF signed number: ...", "_minus two is impossible"]),
    ("a spelled sign after an underscore (_negative two)", "the usual two copies of 14q",
     "the usual two copies of 14q. A copy count of _negative two is impossible",
     ["PDF signed number: ...", "_negative two is impossible"]),
    ("a spelled sign hyphenated across a line break (_mi-/nus two)", "the usual two copies of 14q",
     "the usual two copies of 14q. A copy count of _mi-\n   nus two is impossible",
     ["PDF signed number: ...", "_minus two is impossible"]),
    ("an expected value changed (Section 6's 1.40 to 1.41)", "would give 1.40", "would give 1.41",
     ["PDF phrase: 'The observed values,", "PDF number: 1.41 appears 1 times"]),
    ("Table 1's cch130 and cch158 read counts swapped in place",
     re.compile(r"(Chromosome 21 reads\s+)100,916(\s+)49,890"), r"\g<1>49,890\g<2>100,916",
     ["PDF table 1: ", "expected Chromosome21reads | 100,916 | 49,890"]),
    ("Table 1's sample headings cch130 and cch158 swapped, rows untouched",
     re.compile(r"(Measurement\s+)cch130(\s+)cch158"), r"\g<1>cch158\g<2>cch130",
     ["PDF table 1: ", "expected Measurement | cch130 | cch158"]),
    ("Table 2's sample headings cch130 and cch158 swapped, rows untouched",
     re.compile(r"(Reads used for R21\s+)cch130(\s+)cch158"), r"\g<1>cch158\g<2>cch130",
     ["PDF table 2: ", "expected ReadsusedforR21 | cch130 | cch158"]),
    ("Appendix A's column headings for cch130 and cch158 swapped",
     re.compile(r"cch130 reads(\s+)cch130 Rc(\s+)cch158 reads(\s+)cch158 Rc"),
     r"cch158 reads\g<1>cch158 Rc\g<2>cch130 reads\g<3>cch130 Rc", ["PDF table 3: ", "expected Autosome | cch130reads | cch130Rc | cch158reads"]),
    ("a count negated in words inside quotes (\u2018\u2212two\u2019 copies)", "the usual two copies",
     "the usual \u2018\u2212two\u2019 copies", ["PDF signed number: ...", "the usual \u2018\u2212two\u2019 copies"]),
    ("a signed number inside double quotes and brackets (\u201c[\u22127 of 64]\u201d)", "disagreed at 7 of 64",
     "disagreed at \u201c[\u22127 of 64]\u201d", ["PDF signed number: ...", "\u201c[\u22127 of 64"]),
    ("a count negated in words (minus two copies of 14q)", "the usual two copies", "the usual minus two copies",
     ["PDF signed number: ...", "minus two copies", "PDF phrase: 'the usual two copies of 14q'"]),
    ("a leading-dot decimal signed (0.5 to \u2212.5)", "exceed 0.5 in both", "exceed \u2212.5 in both",
     ["PDF signed number: ...", "exceed \u2212.5 in both"]),
    ("Section 6's dosage signed", "The observed values, 1.545", "The observed values, \u22121.545",
     ["PDF phrase: 'The observed values, 1.545 and 1.518", "PDF signed number: ...", "values, \u22121.545"]),
    ("Appendix B's count spaced and signed", "disagreed at 7 of 64", "disagreed at \u2212 7 of 64",
     ["PDF phrase: 'read pairs from the two libraries disagreed at 7 of 64", "disagreed at \u2212 7 of 64"]),
    ("Section 6's two dosages removed", "The observed values, 1.545 and 1.518, lie", "The observed values lie",
     ["PDF phrase: 'The observed values, 1.545 and 1.518"]),
    ("Appendix B's counts reversed (64 of 7)", "disagreed at 7 of 64", "disagreed at 64 of 7",
     ["PDF phrase: 'read pairs from the two libraries disagreed at 7 of 64"]),
]

# Signs, as a class: every planted variant below must be reported, every exempt one must not.
SIGN_PREFIXES = (" ", " _", "_", " x_", " (", " [", " {", " \u2018", " \u201c", ' "', " /", " :", " \u2014")
SIGN_MARKS = ("\u2212", "-", "\u2010", "\u2013", "\u2014", "+", "\u00b1", "\ufe63", "\uff0d")
SIGN_WORDS = ("minus", "Minus", "MINUS", "negative", "Negative", "NEGATIVE",
              "mi-\n  nus", "nega-\n  tive", "nega\u00ad\n tive", "mi\u00ad\nnus")
SIGN_GAPS = ("", " ", "\n  ", "_", "-", " \u2018", " (")
SIGN_NUMBERS = ("two", "Two", "twenty", "half", "7", "64", "1.545", ".5", "0.5")
UNSIGNED = ("ranges over 1.504\u20131.644 and 0.93\u20130.98", "a difference of 2.06 \u00d7 10\u22129",
            "X- and Y-chromosome statistics", "cch130 and 21q", "the (a)\u22122 term", "f(x)+1 copies",
            "a negative control", "minus signs", "negatives of these", "x\u22122 and n\u22121")


def sign_variants():
    """Every planted sign: each prefix, then each sign mark or word, gap and number."""
    for p in SIGN_PREFIXES:
        for s in SIGN_MARKS + SIGN_WORDS:
            for g in SIGN_GAPS:
                if s in SIGN_WORDS and g == "":
                    continue  # minustwo is one word, not a signed number
                for n in SIGN_NUMBERS:
                    yield f"A copy count of{p}{s}{g}{n} is impossible."


HYPHEN_BREAK = re.compile(r"(?<=[^\W\d_])[-\u00ad\u2010][ \t]*\n\s*(?=[^\W\d_])")


def _break_each(text, kind):
    """text with every prose control's text broken once, as typesetting might: at its first space
    (wrap) or inside its first word of four letters or more (hyphen), where it stands; a hyphenated
    break already in its text (the PDF's own, or an overlapping control's) is kept as its break."""
    for old in dict.fromkeys(o for _, o, _, _ in PDF_CONTROLS if isinstance(o, str)):
        mm = re.search(prose_pattern(old), text)
        span = mm.group()
        if kind == "wrap":
            cut = span.index(" ")
            span = span[:cut] + "\n    " + span[cut + 1:]
        elif not HYPHEN_BREAK.search(span):  # a hyphenated break already there is kept
            w = re.search(r"[^\W\d_]{4,}", span)
            cut = w.start() + len(w.group()) // 2
            span = span[:cut] + "-\n    " + span[cut:]
        text = text[:mm.start()] + span + text[mm.end():]
    return text


def _ligatures(text):
    """text with ff, fi, fl, ffi and ffl printed as single ligature characters, as an unmapped font gives."""
    for letters, glyph in (("ffi", "\ufb03"), ("ffl", "\ufb04"), ("ff", "\ufb00"), ("fi", "\ufb01"), ("fl", "\ufb02")):
        text = text.replace(letters, glyph)
    return text


def ligature_layout(text):
    """The other ligature form of text: ligatures printed, or, if text already prints all it can
    (applying them changes nothing), every ligature spelled out."""
    printed = _ligatures(text)
    return printed if printed != text else text.translate(LIGATURES)


# Layout-only rebuilds of the whole PDF text, from which every control must run as from the clean one.
LAYOUTS = (("every control's text wrapped at its first space", lambda x: _break_each(x, "wrap")),
           ("every control's text hyphenated at a line break", lambda x: _break_each(x, "hyphen")),
           ("ligatures throughout", _ligatures),
           ("ligatures, and every control's text wrapped and hyphenated",
            lambda x: _ligatures(_break_each(_break_each(x, "hyphen"), "wrap"))),
           ("the usual two copies of 14q hyphenated as us-/ual, then each control's text broken",
            lambda x: _break_each(_break_each(edit_prose(x, "the usual two", "the us-\n    ual two"), "hyphen"), "wrap")),
           ("the usual two copies of 14q hyphenated as cop-/ies, then each control's text broken",
            lambda x: _break_each(_break_each(edit_prose(x, "usual two copies of", "usual two cop-\n    ies of"), "hyphen"), "wrap")))


def pdf_controls(text, source, phrases, groups, captions, layouts=True):
    """Run the PDF layer's self-tests on the (clean) extracted text, and again from each layout-only
    rebuild of it in LAYOUTS (wrapped, hyphenated, ligatures), which must itself pass; return how
    many corrupted copies failed and how many layout-only rebuilds and unsigned forms passed."""
    text = "\n".join(pdf_lines(text))
    n_failed = n_passed = 0

    def must_fail(name, bad, reasons):
        failures = "\n".join(pdf_check(bad, source, phrases, groups, captions)[0])
        if not failures:
            raise SystemExit(f"the PDF check passed {name}")
        for reason in reasons:
            if reason not in failures:
                raise SystemExit(f"the PDF check rejected {name} without {reason!r}:\n{failures}")

    def must_pass(name, good):
        failures = pdf_check(good, source, phrases, groups, captions)[0]
        if failures:
            raise SystemExit(f"the layout-only rebuild {name} fails:\n" + "\n".join(failures))

    def corrupt(text, old, new):
        if callable(old):
            return old(text)
        if isinstance(old, str):
            return edit_prose(text, old, new)
        bad, n = old.subn(new, text)
        if n != 1:
            raise SystemExit(f"its row is in the PDF {n} times, not once")
        return bad

    for name, old, new, reasons in PDF_CONTROLS:
        bad = corrupt(text, old, new)
        if bad == text:
            raise SystemExit(f"PDF control {name}: it did not change the PDF's text")
        must_fail(name, bad, reasons)
        n_failed += 1
        # Line breaks, as a class: every layout-only rebuild of a prose control's text must pass,
        # and the same control applied to it must still fail for the same reasons.
        if isinstance(old, str):
            for i, rebuilt in enumerate(reflows(text, old)):
                must_pass(f"of {old!r} ({i + 1})", rebuilt)
                n_passed += 1
                must_fail(f"{name}, rebuilt ({i + 1})", corrupt(rebuilt, old, new), reasons)
                n_failed += 1
    if layouts:
        # The other ligature form of a text that already prints every ligature it can is the text
        # spelled out, never the text itself; and the PDF check reads both forms alike.
        printed = _ligatures(text)
        if ligature_layout(text) != printed or ligature_layout(printed) != text or printed == text:
            raise SystemExit("ligature_layout does not give the other ligature form of the text")
        if pdf_lines(printed) != pdf_lines(text):
            raise SystemExit("the PDF check reads a text with ligatures differently from the same text spelled out")
        n_passed += 1
        # Whole-document layouts: each must pass, and every control above must run from it alike.
        for name, rebuild in LAYOUTS:
            rebuilt = rebuild(text)
            if rebuilt == text:
                raise SystemExit(f"the layout {name} did not change the PDF's text")
            must_pass(name, rebuilt)
            n_passed += 1
            f, p = pdf_controls(rebuilt, source, phrases, groups, captions, layouts=False)
            n_failed, n_passed = n_failed + f, n_passed + p
        for bad in sign_variants():
            lines = bad.split("\n")
            if not pdf_signs(lines):
                raise SystemExit(f"the PDF sign check passed {bad!r}")
            n_failed += 1
        for good in UNSIGNED:
            if pdf_signs([good]):
                raise SystemExit(f"the PDF sign check rejected the unsigned {good!r}: {pdf_signs([good])}")
            n_passed += 1
    return n_failed, n_passed


MINUS = re.compile(r"\\\(\s*-\s*\\\)|\$\s*-\s*\$|\\(?:ensuremath|text|mbox|hbox|textrm|mathrm)\{\s*-\s*\}"
                   r"|\\textminus(?:\{\})?|\{-\}")


def normalize(text):
    """Every LaTeX form of the minus sign, as the Unicode minus it prints."""
    return MINUS.sub("\u2212", text)


def expectations(v, m):
    """expectation: expected ratios and date differences, recomputed from their assumptions."""
    # Three copies of chromosome 21 against two: the ideal R21 is 3/2. Another autosome of average
    # size (1/22 of the autosomal reads) loses the extra chromosome 21 reads from its denominator.
    x = median(Q(m[s]["chr21"], m[s]["autosomal"]) for s in FIXED)
    other = f3((1 - Q(1, 22)) / (1 - Q(1, 22) + x / 2))
    mosaic = f"{float(1 + Q(4, 5) / 2):.2f}"
    for s in CASES:
        if not Q(3, 2) <= m[s]["R"][21] < Q(8, 5):
            raise SystemExit(f"{s}: R21 is not at or slightly above 1.5")
    # Ages before present (1950 to 2026) of the cited intervals, rounded as stated.
    def about(stated, lo, hi, step):
        if not lo - step / 2 <= stated <= hi + step / 2:
            raise SystemExit(f"date statement {stated} does not round from {lo}-{hi}")
    about(8700, 6700 + 1950, 6775 + 2026, 100)
    about(5500, 3371 + 1950, 3629 + 2026, 100)
    about(3000, 6700 - 3629, 6775 - 3371, 1000)
    # Derrien et al.'s 50-mer mappability is 1/k for a 50-mer found at k places in the genome, so a
    # window mean below 1, such as the 0.90 threshold, requires some 50-mer with k >= 2.
    if not max(Q(1, k) for k in range(2, 100)) < Q(1, 1) or not Q(9, 10) < 1:
        raise SystemExit("a mean mappability of 0.90 would not require a 50-mer at more than one place")
    return [
        "close to the 3:2 ratio expected for three copies", "about 1.5 times its usual share",
        "is 1.5, and that of $R_c$ for another autosome is slightly below 1", f"(about {other} for an average-sized one; Appendix",
        f"The value of about {other} in Section", "$(1-p_c)/(1-p_c+p_{21}/2)$ for an average-sized autosome, with a share $p_c=1/22$ of autosomal reads",
        f"where $p_{{21}}={float(x):.5f}$ is the reference individuals' median chromosome 21 share",
        "every ideal $R_c$ is 1.", "close to the two-copy expectation of 1", "the one autosome near 1.5 in both cases and stays near 1",
        "Dashed lines mark 1.0 (two copies) and 1.5 (three copies", "the excess remains about 1.5-fold",
        "(mosaicism when $f<1$)", "the ideal $R_{21}$ is $1+f/2$",
        f"The observed values, {v['cch130 R21']} and {v['cch158 R21']}, lie at or slightly above 1.5, the value for $f=1$; "
        f"$f=0.8$ would give {mosaic}",
        "keeps $R_{21}$ near 1, while",
        "would add $f/2$", "the mean of about 1.5 expected for a full third copy",
        "about 8,700 years ago", "8,700-year-old", "about 3,000 years older than", "about 3,000 years earlier than",
        "about 5,500 years ago",
        "three copies instead of two", "about one and a half times the expected share",
        "with chromosome 21 in three copies and every other autosome in two,", "With two copies of every autosome",
        "calling three copies of chromosome 21", "(two copies) and 1.5 (three copies of one autosome)",
        "the usual two copies of 14q", "A free third chromosome 21", "made of two copies of one long arm",
        "own genome has two copies", "also has two copies", "a source with three copies",
        "each male carries one copy",
        "a mean of 0.90 still allows some 50-mers to map to more than one place",
    ]


def textual(d, v, m, others, part, post, gm):
    """computed and validation phrases for the running text."""
    with open(d / "batch-membership.tsv") as f:
        members = list(csv.DictReader(f, delimiter="\t"))
    batch = [r for r in members if r["flowcells"] == "H3YGVDSXY,HYLNNDSXX" and r["merge_dates"] == "200522"]
    if set(m) != {r["sample"] for r in batch} | {"cch135"}:
        raise SystemExit("the comparison set is not the batch plus cch135")
    data_w = load(d / "batch-windows.tsv")
    gc = gc_table(d / "reference.tsv")
    spans = set()
    for s in CASES:
        for rows in profile(data_w, gc, s):
            spans.add((len(rows), rows[0][0] // 1_000_000, rows[-1][0] // 1_000_000 + 1))
    if len(spans) != 1:
        raise SystemExit("the 21q windows differ between the cases or before and after adjustment")
    (nwin, first, last), = spans
    with open(d / "index-shares.tsv") as f:
        indexed = sum(1 for _ in f) - 1
    with open(d / "index-counts.tsv") as f:
        merged = sum(1 for _ in f) - 1
    # Case values below the lowest reference individual for the partner chromosomes.
    below = {(s, c, k): min(part[t, c, k] for t in FIXED) - part[s, c, k]
             for (s, c, k) in part if s in CASES and part[s, c, k] < min(part[t, c, k] for t in FIXED)}
    if set(below) != {("cch130", 14, "whole"), ("cch158", 14, "whole"), ("cch130", 15, "whole"),
                      ("cch130", 13, "proximal"), ("cch158", 15, "proximal")} or max(below.values()) > Q(5, 1000):
        raise SystemExit(f"partner values below the reference range differ from the text: {below}")
    near_one = sorted((int(r["autosomal_reads"]), r["sample"]) for r in post
                      if int(r["autosomal_reads"]) < 100_000 and float(r["posterior_trisomy21"]) > 0.5)
    if [s for _, s in near_one] != ["cch068", "cch185"] or max(n for n, _ in near_one) >= 10_000:
        raise SystemExit("the individuals scored near one below 100,000 reads differ from the text")
    g = gm["cch130", "0.900"]
    rich = [m[s]["R"][c] for s in CASES for c in (16, 17, 19, 20, 22)]
    gc_rich = f"{min(rich):.2f}--{max(rich):.2f}"
    if sorted(r["sample"] for r in post if int(r["autosomal_reads"]) >= 100_000
              and float(r["posterior_trisomy21"]) > 0.5) != list(CASES):
        raise SystemExit("the model flags other individuals with at least 100,000 reads")
    with open(d / "rohrlach-validation.tsv") as f:
        val = {r["quantity"]: r["value"] for r in csv.DictReader(f, delimiter="\t")}
    if val["rows_same_side_of_0.5"] != val["rows_matched_by_identifier"] or val["rows_above_0.5_in_table"] != "2":
        raise SystemExit("the validation summary differs from the text")
    mant, exp = val["largest_scaled_BF21_difference"].split("e")
    if any(float(r["posterior_trisomy21"]) != 1.0 for r in post if r["sample"] in CASES):
        raise SystemExit("a case's posterior is distinguishable from one")
    # Counts written as words: the cases, the reference group and the checks that do the work.
    two, four, three = word(len(CASES)), word(len(FIXED)), word(len(FIXED) - 1)
    partners = word(len({c for _, c, _ in part}))
    ratios = word(len(gm["cch130", "0.900"]["per_control"].split(",")))
    loop = re.search(r"for result in (.*?); do", (HERE / "check.sh").read_text(), flags=re.S)
    tables = word(len(loop.group(1).replace("\\", " ").split()))
    scripts = word(len(list(HERE.glob("reproduce*.sh"))))
    named = int(val["named_cases_reproduced"]) - 1  # the trisomy 18 case is counted apart
    words = [
        f"{two} related 8,700-year-old perinatal", f"Türkiye, {two} related children",
        f"inferred that the {two} were second-degree", f"The public genomes of {two} perinatal individuals",
        f"The {two} were buried beneath", f"the chromosome 21 excess in {two} Building 6 relatives",
        f"The {two} burials", f"regarded the {two} children", f"How the {two} were found and tested",
        f"How the {two} individuals were found and tested", f"The reference group is {four} individuals chosen",
        f"scored against the other {three} and included in the reference group for the {two} cases",
        f"is scored against the other {three} and is included in the reference group for the {two} cases",
        f"names all {four} and gives the details", f"the median running over the {four} reference individuals",
        f"reference individual itself, over the other {three}.",
        f"the median of the {four} reference individuals; cch135, one of them, is compared with the other {three}.",
        f"the {four} reference individuals, each compared with the other {three}.",
        f"(each reference individual against the other {three})", f"(a reference individual against the other {three})",
        f"reads, the {two} included, we divided", f"support {two} distinct males rather than one library counted twice",
        f"{two.capitalize()} distinct individuals.", f"None of the {partners} nonhomologous partners",
        f"whether the {two} individuals carry", f"In {two} relatives, the gain", f"or from {two} independent events",
        f"The {four} closest, {', '.join(FIXED[:-1])} and {FIXED[-1]},",
        f"the largest $|z|$ among the {four} reference individuals",
        f"is the median of the {ratios} observed-to-expected ratios",
        f"below the lowest of the {four} reference individuals",
        f"the {two}-library comparison of cch130 and cch158",
        f"the model also scores {word(len(near_one))} individuals with under 10,000 reads",
        f"receive posteriors indistinguishable from one", f"it regenerates {tables} supporting tables",
        f"{scripts.capitalize()} scripts download public files",
        f"the {word(len(SAMPLES))} alignments of the confirmation test",
        f"counts for all {word(named)} named trisomy 21 cases: {word(named - 1)} under their library names",
        f"For all {word(named)}, and for the trisomy 18 case",
    ]
    return words + [
        f"Every other autosome lies {v['both, other autosomes']}",
        f"{len(batch)}, including the two cases,",
        f"chromosomes 16, 17, 19, 20 and 22 ({gc_rich})",
        f"flags cch130 and cch158 and no other individual with at least 100,000 reads",
        f"cluster identifiers ({v['cluster identifiers']})", f"uses the same {nwin} windows",
        f"the index files of the {merged} merged alignments",
        f"they form a comparison set of {len(m)}",
        f"the {len(others)} others of this set give $R_{{21}}$ between {v['26 others R21']} "
        f"(standard deviation {v['26 others R21 SD']}), and all {len(others)} fall below the read-count criteria",
        f"The AADR measure could be evaluated for {v['26 others AADR evaluable']} of them: "
        f"{v['26 others AADR missing']} are not in the AADR, and {v['26 others AADR under 500 calls']} have fewer than 500 "
        f"chromosome 21 positions with a genotype. Those {v['26 others AADR evaluable']} give AADR ratios from "
        f"{v['26 others AADR range']}",
        f"in the project, {merged}, the two cases included,", f"the other {384 - merged}, some with millions",
        f"The index files of the {merged} record",
        f"For each of the {indexed} with at least", f"median share among the other {indexed - 1}",
        f"the next highest is {v['next index']}", f"compares with {indexed - 1} individuals rather than",
        f"The {len(others)} others include the four reference individuals",
        f"{{{len(others)} other individuals of the comparison set}}", f"other {len(others)}, range of $R_c$",
        f"among the {len(others)} other individuals of the comparison set",
        f"over the {nwin} eligible 1-megabase windows on 21q ({first}--{last}~Mb)",
        f"{nwin} windows on 21q, from {first} to {last}~Mb, remain in both cases",
        f"reach {last}~Mb", f"applied to the same {merged} merged alignments",
        f"the project's {merged} merged alignments", f"Among the {v['posterior individuals']} such individuals",
        f"the largest of the others is ${v['largest other posterior']}$",
        f"with under 10,000 reads, {v['low-read individuals']}",
        f"classes with at least five windows on other autosomes: {g['chr21_windows']} chromosome 21 windows and "
        f"{g['non21_windows']} others", f"the estimate, {v['cch130 GC and mappability']}, is the median",
        f"gives {v['cch130 GC and mappability']}. Appendix",
        f"Over chromosomes 13, 14, 15 and 22, the two cases give {v['partner whole, cases']} for whole chromosomes "
        f"(reference individuals {v['partner whole, comparison']}), and {v['partner proximal, cases']} over the",
        f"(reference individuals {v['partner proximal, comparison']}). A few case values lie up to 0.005 below",
        f"$|z|$ was {v['cch130 split |z| raw']} in cch130", f"whose largest values range from {v['split |z| comparison']}",
        f"with {v['cch158 AADR calls']} such positions, could not have been flagged",
        f"This index ratio is {v['cch130 index']}",
        f"for all {int(val['rows_matched_by_identifier']):,} anonymous rows matched by identifier, two of which exceed 0.5 in both",
        f"the largest difference observed is ${mant}\\times10^{{{int(exp)}}}$",
        f"under an anonymous identifier, {val['HKI002_counts_row'].replace('_', chr(92) + '_')}, the one row matching its "
        f"protocol, autosomal total ({int(val['HKI002_autosomal_reads']):,} reads)",
    ]


# A sign before a run of digits belongs to the number, so a phrase must cover it too, with any of
# these between them: white space, ~, $, braces, any control word (\kern, \scriptspace, \hspace,
# \thinspace, ...) or control symbol (\, \; \( ...), and a dimension written after one of them or
# after a brace (0.5pt, .15em). A sign made by other means (a user-defined macro that prints a
# minus, a box saved earlier) is not seen here; the PDF layer below checks the typeset text.
SPACE = (r"(?:\s|~|\$|[{}]|\\[A-Za-z]+\*?|\\[^A-Za-z]"
         r"|(?<=[A-Za-z{\s])-?(?:\d+\.?\d*|\.\d+)\s*(?:pt|em|ex|mu|mm|cm|in|bp|sp|dd|pc|cc|nd|nc)(?![A-Za-z]))")
SIGN = (r"(?:(?:[-+\u2212\u2013\u2014\u00b1]|\\textminus\b|\\textpm\b|\\pm\b|\\mp\b|(?<![^\W_])minus(?![^\W_])|(?<![^\W_])negative(?![^\W_]))"
        + SPACE + "*)")
# Numbers written as words.
NUMBER_WORD = (r"\b(?:" + "|".join(WORDS) + r"|thirty|forty|fifty|sixty|seventy|eighty|ninety|hundreds?|thousands?"
               r"|millions?|billions?|twice|thrice|half|halves|thirds?|quarters?|dozens?|single|double|triple)\b")
# In the PDF's text, a number word bounded by anything but a letter or digit (an underscore too).
PDF_NUMBER_WORD = "(?<![^\\W_])" + NUMBER_WORD[2:-2] + "(?![^\\W_])"


def account(text, phrases, extra_missing):
    """Mark the digits covered by the listed phrases and identifiers; return the failures."""
    start, end = text.index(r"\title{"), text.index(r"\end{appendices}")
    body = text[start:end]
    body = re.sub(r"\\begin\{thebibliography\}.*?\\end\{thebibliography\}", " ", body, flags=re.S)
    # Figure 1: the coordinates are checked verbatim; drop them and the axis layout options.
    body = re.sub(r"coordinates \{[^}]*\}", " ", body)
    body = re.sub(r"\\begin\{axis\}\[.*?legend style=\{[^}]*\}\]", " ", body, flags=re.S)
    body = re.sub(r"\\addplot\[[^\]]*\]", " ", body)
    body = re.sub(r"\{(1\.0|1\.5)\};", " ", body)  # the dashed reference lines, named in the caption
    body = re.sub(r"\\(?:label|ref|cite)\{[^}]*\}", " ", body)
    body = re.sub(r"\\(?:usepackage|begin|end)\{[^}]*\}(?:\{[^}]*\})?", " ", body)
    flat = " ".join(body.split())
    covered = [False] * len(flat)
    missing = list(extra_missing)
    for x in phrases:
        hits = [mm.start() for mm in re.finditer(re.escape(x), flat)]
        if not hits:
            missing.append(f"phrase: {x}")
        for h in hits:
            covered[h:h + len(x)] = [True] * len(x)
    for pattern in IDENTIFIERS:
        for mm in re.finditer(pattern, flat):
            covered[mm.start():mm.end()] = [True] * (mm.end() - mm.start())
    for mm in re.finditer(SIGN + r"?\d+|" + NUMBER_WORD, flat, flags=re.I):
        if not all(covered[mm.start():mm.end()]):
            missing.append(f"number not tied to a source: ...{flat[max(0, mm.start() - 60):mm.end() + 20]}...")
    return missing


def main(data, paper=None, *pdf_args):
    v, t, st, app, fig, ph, sentences, bound, captions = compute(data)
    for k, x in v.items():
        print(f"{k}\t{x}")
    print("\n".join(["", "% Table 1"] + t + ["", "% Table 2"] + st + ["", "% Appendix A"] + app))
    if paper:
        text = normalize(Path(paper).read_text())
        flat = " ".join(text.split())
        abstract = " ".join(text[text.index(r"\begin{abstract}"):text.index(r"\end{abstract}")].split())
        missing_abstract = [] if abstract_clause(v) in abstract else [f"abstract clause: {abstract_clause(v)}"]
        missing = missing_abstract + [f"{k}: {x}" for k, x in v.items() if x not in flat]
        missing += [f"Table 1 row: {x}" for x in t if x not in text]
        missing += [f"Table 2 row: {x}" for x in st if x not in text]
        missing += [f"Appendix A row: {x}" for x in app if x not in text]
        missing += table_failures(tables(text), canonical([t, st, app], captions), "source")
        missing += [f"Figure 1 points for {k}" for k, x in fig.items() if "coordinates {" + x + "}" not in text]
        missing += [f"phrase: {x}" for x in ph if x not in flat]
        split = re.split(r"(?<=[.?!])\s+(?=[A-Z\\])", flat)
        missing += [f"{x} in a sentence naming {who}" for x, who in sentences
                    if not any(x in u and who in u for u in split)]
        for x, script, literal in SETTINGS:
            if literal not in (HERE / script).read_text():
                missing.append(f"setting {x!r}: {script} does not contain {literal!r}")
        for x, literal in FILE_LIST:
            if literal not in (HERE / "reproduce_batch.sh").read_text():
                missing.append(f"file-list count {x!r}: reproduce_batch.sh does not assert {literal!r}")
        missing = list(dict.fromkeys(account(text, [x for kind in bound.values() for x in kind] + t + st + app, missing)))
        missing += [f"clause: {x}" for x in clauses(v) if x not in flat]
        # The negative controls run only once every real check has passed, so a failure of the
        # paper or its PDF is always the one reported.
        n_source = 0 if missing else source_table_controls(text, canonical([t, st, app], captions))
        pdf_note = ""
        if pdf_args:
            # --pdf PAPER.pdf SHA256: the committed PDF, pinned by its hash; --pdf-text FILE: a text
            # layer already extracted (for the corrupted-copy controls).
            if pdf_args[0] == "--pdf":
                pdf, pin = Path(pdf_args[1]), pdf_args[2]
                digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
                if digest != pin:
                    missing.append(f"PDF SHA-256 {digest} is not the pinned {pin}")
                extracted = pdf_text(pdf)
            elif pdf_args[0] == "--pdf-text":
                extracted = Path(pdf_args[1]).read_text()
            else:
                raise SystemExit("usage: paper_numbers.py DATA PAPER.tex [--pdf PAPER.pdf SHA256 | --pdf-text TEXT]")
            phrases = [x for kind in bound.values() for x in kind] + clauses(v)
            pdf_missing, (n_phrases, n_numbers, n_rows) = pdf_check(extracted, text, phrases, [t, st, app], captions)
            missing += pdf_missing
            n_failed, n_passed = (0, 0) if missing else pdf_controls(extracted, text, phrases, [t, st, app], captions)
            pdf_note = (f"; in the PDF's text, {n_phrases} phrases and clauses, {n_numbers} reported numbers and "
                        f"{n_rows} table rows and captions match the source, no number is signed, {n_failed} "
                        f"corrupted copies of that text fail and {n_passed} layout-only rebuilds and unsigned "
                        "forms pass")
        if missing:
            raise SystemExit("not in the paper as computed:\n" + "\n".join(missing))
        counts = ", ".join(f"{len(x)} {k}" for k, x in bound.items())
        print(f"paper: all {len(v)} values, {len(ph) + len(sentences)} individual attributions, "
              f"{len(t)} Table 1 rows, {len(st)} Table 2 rows, {len(app)} Appendix A rows and the figure agree; "
              f"every number in the text lies in a listed phrase ({counts}); {n_source} exchanges of tabulars, "
              f"captions or labels between tables and removed captions fail{pdf_note}")


if __name__ == "__main__":
    main(*sys.argv[1:])
