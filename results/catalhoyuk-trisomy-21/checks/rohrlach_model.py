"""Rohrlach et al.'s (2024) chromosome 21 posterior, ported from their R code.

This is a line-by-line Python port of the trisomy 21 part of
Rohrlach_Trisomy_analysis.R (github.com/BenRohrlach/TrisomyAncientDNAStudy,
commit 6e48e12, MIT License, copyright (c) 2023 Ben Rohrlach): a beta-binomial model of
the chromosome 21 read count, fitted within each protocol group to individuals
with at least 100,000 autosomal reads and scored for every individual with more
than 1,000, against a shifted model for three copies, with prior probability 1/705.

--validate CHRCOUNT FIGURE1: run on the authors' released counts and compare
  with the posterior and the log posterior odds (their column BF.21) in their
  Figure 1 source table, for the 12,318 anonymous rows matched by identifier and
  separately for the named cases. With --summary PATH, also write the counts and the
  largest difference that the paper quotes (data/rohrlach-validation.tsv).
--apply COUNTS: treat the rows of index_shares.py --counts as one protocol group
  (one BAM per individual, the largest). As in the original code, individuals with at
  least 100,000 reads fit the model and every individual with more than 1,000 reads is
  scored; all are printed.
"""
import argparse
import csv
import math
from statistics import median

PRIOR = 1 / 705


def digamma(x):
    r = 0.0
    while x < 8:
        r -= 1 / x
        x += 1
    f = 1 / (x * x)
    return r + math.log(x) - 0.5 / x - f * (1 / 12 - f * (1 / 120 - f * (1 / 252 - f * (1 / 240 - f / 132))))


def trigamma(x):
    r = 0.0
    while x < 8:
        r += 1 / (x * x)
        x += 1
    f = 1 / (x * x)
    return r + 1 / x + f / 2 + f / x * (1 / 6 - f * (1 / 30 - f * (1 / 42 - f * (1 / 30 - f * 5 / 66))))


def lbeta(a, b):
    return math.lgamma(a) + math.lgamma(b) - math.lgamma(a + b)


def quantile7(s, p):
    h = (len(s) - 1) * p
    i = math.floor(h)
    return s[i] + (h - i) * (s[min(i + 1, len(s) - 1)] - s[i])


def beta_mle_filter(y, tol=1e-9):
    """R's beta.mle_filter: Newton's method from moment estimates, after a 10-IQR filter."""
    z = sorted(v for v in y if v is not None and v > 0)
    m, iqr = median(z), quantile7(z, 0.75) - quantile7(z, 0.25)
    x = [v for v in z if m - 10 * iqr < v < m + 10 * iqr]
    n = len(x)
    sly1, sly2 = sum(map(math.log, x)) / n, sum(math.log(1 - v) for v in x) / n
    sy, sy2 = sum(x), sum(v * v for v in x)
    iniphi = (sy - sy2) / (sy2 - sy * sy / n) * (n - 1) / n
    a = sy * iniphi / n
    b = iniphi - a

    def lik(a, b):
        return -n * lbeta(a, b) + (a - 1) * n * sly1 + (b - 1) * sly2 * n

    def step(a, b):
        phi = a + b
        dera, derb = sly1 - digamma(a) + digamma(phi), sly2 - digamma(b) + digamma(phi)
        derab = trigamma(phi)
        dera2, derb2 = -trigamma(a) + derab, -trigamma(b) + derab
        det = dera2 * derb2 - derab ** 2
        return a - (derb2 * dera - derab * derb) / det, b - (-derab * dera + dera2 * derb) / det

    lik1 = lik(a, b)
    a, b = step(a, b)
    lik2 = lik(a, b)
    while lik2 - lik1 > tol:
        lik1 = lik2
        a, b = step(a, b)
        lik2 = lik(a, b)
    return a, b


def shifted(a, b):
    """R's shiftpca and shiftpcb: the beta parameters used for three copies."""
    return (3 * a * (-3 * a ** 2 + 3 * a * (b - 1) + 2 * b * (3 * b + 1)) / (8 * b * (a + b)),
            (3 * a ** 3 + a ** 2 * (3 - 9 * b) - 8 * a * b + 4 * b ** 2 * (3 * b + 1)) / (8 * b * (a + b)))


def ldbbinom(k, n, a, b):
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) + lbeta(k + a, n - k + b) - lbeta(a, b)


def posteriors(rows):
    """rows: (name, group, chr21, total). Returns name -> (share, factor, posterior, log Bayes factor)."""
    fits, kept = {}, [r for r in rows if r[3] > 1000]
    for g in {r[1] for r in kept}:
        fits[g] = beta_mle_filter([r[2] / r[3] if r[3] >= 1e5 else None for r in kept if r[1] == g])
    mid = median(r[2] / r[3] for r in kept if r[3] >= 1e5)
    out = {}
    for name, g, k, n in kept:
        a, b = fits[g]
        at, bt = shifted(a, b)
        num0 = math.log(1 - PRIOR) + ldbbinom(k, n, a, b)
        num1 = math.log(PRIOR) + ldbbinom(k, n, at, bt)
        top = max(num0, num1)
        denom = top + math.log(math.exp(num0 - top) + math.exp(num1 - top))
        out[name] = (k / n, k / n / mid, math.exp(num1 - denom), num1 - num0)
    return out


def validate(chrcount, figure1, summary=None):
    """Compare the port with the authors' Figure 1 source table.

    The table's BF.21 column is num.t21 - num.21 in the R code: the natural log of the
    posterior odds of three copies against two, prior included. The port's fourth
    output is the same quantity. Rows are matched by identifier; the anonymous rows
    share identifiers between the two files, and the named cases carry a library
    suffix in the counts file (CRU001.A0101.SG1.1), matched by the part before the
    first dot. HKI002's counts are released under an anonymous identifier and are
    matched by protocol, autosomal total and chromosome 13, 18 and 21 fractions,
    which must pick out exactly one row (Individual_4988).
    """
    with open(chrcount) as f:
        raw = list(csv.DictReader(f, delimiter="\t"))
    rows = [(r["sample"], r["protocol"], int(r["chr21"]), sum(int(r[f"chr{c}"]) for c in range(1, 23)))
            for r in raw]
    total = {r["sample"]: n for (_, _, _, n), r in zip(rows, raw)}
    ours = posteriors(rows)
    with open(figure1) as f:
        table = {r["sample"]: r for r in csv.DictReader(f, delimiter="\t")}
    matched = sorted(set(ours) & set(table))
    if len(matched) != 12_318:
        raise SystemExit(f"expected 12,318 rows matched by identifier, found {len(matched)}")
    agree = sum((ours[s][2] > 0.5) == (float(table[s]["post.t21"]) > 0.5) for s in matched)
    above = sorted(s for s in matched if float(table[s]["post.t21"]) > 0.5)
    scaled = max(abs(ours[s][3] - float(table[s]["BF.21"])) / max(1.0, abs(float(table[s]["BF.21"]))) for s in matched)
    print(f"rows matched by identifier: {len(matched)}; same side of posterior 0.5: {agree}; "
          f"rows above 0.5 in the table: {', '.join(above)}")
    print(f"BF.21 (natural-log posterior odds): largest |difference| / max(1, |BF.21|) = {scaled:.3e}")
    named = {s.split(".")[0]: s for s in ours if not s.startswith("Individual_")}
    worst_named = 0.0
    anonymous = {}
    cases = sorted(n for n in table if not n.startswith("Individual_"))
    for case in cases:
        t = table[case]
        how = "library name"
        if case not in named:
            # A case released under an anonymous identifier: the unique counts row with the
            # same protocol, the same autosomal total and the same chromosome 13, 18 and 21
            # fractions as the table's row.
            hits = [r["sample"] for r in raw
                    if r["protocol"] == t["protocol"] and total[r["sample"]] == int(t["total"])
                    and all(abs(int(r[f"chr{c}"]) / total[r["sample"]] - float(t[f"CHR{c}"])) < 1e-12
                            for c in (13, 18, 21))]
            if len(hits) != 1:
                raise SystemExit(f"{case}: {len(hits)} count rows match its protocol, total and fractions")
            named[case] = hits[0]
            anonymous[case] = (hits[0], total[hits[0]])
            how = f"unique count match, {hits[0]}"
        o = ours[named[case]]
        worst_named = max(worst_named, abs(o[3] - float(t["BF.21"])) / max(1.0, abs(float(t["BF.21"]))))
        print(f"{case}\t{how}\tposterior {o[2]:.6g} (table {float(t['post.t21']):.6g})"
              f"\tlog posterior odds {o[3]:.10f} (table {float(t['BF.21']):.10f})")
        # The chromosome 21 posterior itself, as a relative difference, so that it means as much
        # for CRU013's posterior near 3e-199 as for the others' near 1.
        post = float(t["post.t21"])
        if not post > 0 or abs(o[2] - post) / post > 1e-6:
            raise SystemExit(f"{case}: posterior {o[2]!r} against the table's {post!r}")
    print(f"named cases reproduced: {len(cases)}; largest scaled BF.21 difference {worst_named:.2e}")
    # Pass tolerance 1e-6: far above the observed differences (about 2e-9), which come from
    # numerical differences between R and Python, and far below any change of conclusion.
    if agree != len(matched) or scaled > 1e-6 or worst_named > 1e-6:
        raise SystemExit("port does not reproduce the published table")
    if summary:
        lines = [("rows_matched_by_identifier", len(matched)), ("rows_same_side_of_0.5", agree),
                 ("rows_above_0.5_in_table", len(above)), ("largest_scaled_BF21_difference", f"{scaled:.2e}"),
                 ("named_cases_reproduced", len(cases))]
        for case, (row, n) in sorted(anonymous.items()):
            lines += [(f"{case}_counts_row", row), (f"{case}_autosomal_reads", n)]
        with open(summary, "w") as f:
            f.write("quantity\tvalue\n" + "".join(f"{k}\t{v}\n" for k, v in lines))


def apply(counts):
    best = {}
    with open(counts) as f:
        for r in csv.DictReader(f, delimiter="\t"):
            total = sum(int(r[f"chr{c}"]) for c in range(1, 23))
            if total > best.get(r["sample"], (0, 0))[1]:
                best[r["sample"]] = (int(r["chr21"]), total)
    ours = posteriors([(s, "project", k, n) for s, (k, n) in best.items()])
    print("sample\tautosomal_reads\tchr21_share\tfactor\tposterior_trisomy21\tlog_posterior_odds")
    for s, (share, factor, post, bf) in sorted(ours.items(), key=lambda kv: -kv[1][3]):
        print(f"{s}\t{best[s][1]}\t{share:.6f}\t{factor:.4f}\t{post:.6g}\t{bf:.2f}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--validate", nargs=2, metavar=("CHRCOUNT", "FIGURE1"))
    g.add_argument("--apply", metavar="COUNTS")
    p.add_argument("--summary", metavar="PATH", help="with --validate: write the summary table")
    a = p.parse_args()
    validate(*a.validate, a.summary) if a.validate else apply(a.apply)
