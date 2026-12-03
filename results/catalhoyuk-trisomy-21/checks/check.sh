#!/usr/bin/env bash
# Quick check from the recorded counts in ../data (Python 3.11 or later, no packages).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
data="$here/../data"
cd "$here"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

# Every TSV in data/ first: listed with its key, full rows, no unexpected empty field, one row per
# key; corrupted copies of the posterior table (a contradictory second row, a short row) must fail.
python3 data_schema.py --controls "$data"

# The fixed test on cch130 and the held-out individual, from the five-individual counts.
python3 assess.py "$data" cch130
python3 assess.py "$data" cch135 --expect-sham
if sham=$(python3 assess.py "$data" cch135); then
    echo "the held-out individual was called trisomic" >&2; exit 1
fi
[[ $sham == *'trisomy call failed: BAM chr21 ratio'* ]]
cp "$data/aadr.tsv" "$data/damage-counts.tsv" "$scratch/"
python3 corruption.py "$data/bam-windows.tsv" "$scratch/bam-windows.tsv"
if thinned=$(python3 assess.py "$scratch" cch130); then
    echo "removing a third of the chromosome 21 reads did not change the call" >&2; exit 1
fi
[[ $thinned == *'trisomy call failed: BAM chr21 ratio'* ]]

# Sensitivity tables for cch130.
python3 panel_bounds.py "$data/aadr.tsv" > "$scratch/panel-bounds.tsv"
python3 flowcells.py "$data/flowcells.tsv" > "$scratch/within-flowcell.tsv"
python3 gc_sensitivity.py "$data" > "$scratch/gc-sensitivity.tsv"
python3 damage_sensitivity.py "$data" > "$scratch/damage-sensitivity.tsv"
for sample in cch130 cch135 cch146 cch176 cch131; do
    python3 assess.py "$data" "$sample" --table
done | awk 'NR == 1 || $1 != "sample"' > "$scratch/dosage.tsv"

# The whole sequencing batch, cch158 included, and the structure of the gain.
python3 batch_table.py "$data/batch-windows.tsv" "$data/batch-aadr.tsv" > "$scratch/batch.tsv"
python3 call.py "$data/batch-windows.tsv" "$data/batch-aadr.tsv" cch130
python3 call.py "$data/batch-windows.tsv" "$data/batch-aadr.tsv" cch158
for sample in $(cut -f1 "$scratch/batch.tsv" | tail -n +2); do
    [[ $sample == cch130 || $sample == cch158 ]] && continue
    python3 call.py "$data/batch-windows.tsv" "$data/batch-aadr.tsv" "$sample" --expect-fail
done > "$scratch/calls.txt"
[[ $(grep -c 'read-count gates fail' "$scratch/calls.txt") -eq 26 ]]
echo "all 26 other individuals of the comparison set fail the read-count criteria;" \
    "$(grep -c 'AADR evaluable yes' "$scratch/calls.txt") of them have enough AADR data to evaluate"
python3 structure.py "$data/batch-windows.tsv" "$data/reference.tsv" cch130 cch158 cch135 cch146 cch176 cch131 \
    > "$scratch/structure.tsv"

python3 strata.py "$data" > "$scratch/strata.tsv"

# The project-wide index comparison and Rohrlach et al.'s model.
python3 index_shares.py --table "$data/index-counts.tsv" > "$scratch/index-shares.tsv"
python3 rohrlach_model.py --apply "$data/index-counts.tsv" > "$scratch/rohrlach-posterior.tsv"

for result in panel-bounds within-flowcell gc-sensitivity damage-sensitivity dosage batch structure \
        strata index-shares; do
    diff -u "$data/$result.tsv" "$scratch/$result.tsv"
done

# The posterior model uses floating-point special functions whose last digits can vary by
# platform: compare its table by sample within a relative tolerance of 1e-4, accepting the
# last-digit differences seen between runners and rejecting 1% shifts and changed counts.
python3 posterior_table.py --controls "$data/rohrlach-posterior.tsv" "$scratch/rohrlach-posterior.tsv"

python3 figure.py "$data/batch-windows.tsv" "$scratch/dosage.svg"
cmp "$data/dosage.svg" "$scratch/dosage.svg"

# The paper's tables, figure, decisions and quoted values, from the counts: in the LaTeX source
# and in the text of the committed PDF, pinned by its SHA-256 (Poppler's pdftotext required).
pdf="$here/../paper/paper.pdf"
pdf_sha256=aa5b042cb8859898b8e75daba43d6ccdd3039590ddd84a8da3674f19cf344f7e
python3 paper_numbers.py "$data" "$here/../paper/paper.tex" --pdf "$pdf" "$pdf_sha256" | tail -1
# The paper check must fail if cch130's and cch158's values are swapped in the abstract,
# if cch130's chromosome 15 value is attributed to cch158 in Appendix D, if Table 1's
# decisions are reversed, if Appendix D's mappability window counts or Appendix C's
# validation difference are changed, or if an untied number is added.
paper="$here/../paper/paper.tex"
sed 's/1\.545 times (cch130) and 1\.518 times (cch158)/1.518 times (cch130) and 1.545 times (cch158)/' "$paper" > "$scratch/swapped.tex"
sed 's/trisomy 21? & yes & yes & no/trisomy 21? \& no \& yes \& yes/' "$paper" > "$scratch/reversed.tex"
sed 's/whole chromosome 15 in cch130 (0\.982/whole chromosome 15 in cch158 (0.982/' "$paper" > "$scratch/moved.tex"
sed 's/18 chromosome 21 windows and 655 others/17 chromosome 21 windows and 999 others/' "$paper" > "$scratch/windows.tex"
sed 's/is \$2\.06\\times10^{-9}\$ of/is $8.99\\times10^{-9}$ of/' "$paper" > "$scratch/validation.tex"
sed 's/No remains were sampled or handled for it\./No remains were sampled or handled for it in 2 years./' "$paper" > "$scratch/untied.tex"
for mutant in swapped reversed moved windows validation untied; do
    if cmp -s "$scratch/$mutant.tex" "$paper"; then
        echo "the $mutant mutation did not change the paper" >&2; exit 1
    fi
    if python3 paper_numbers.py "$data" "$scratch/$mutant.tex" > /dev/null 2>&1; then
        echo "the paper check passed a paper with $mutant values" >&2; exit 1
    fi
done
echo "the paper check rejects swapped abstract values, a moved Appendix D value, reversed decisions," \
    "changed Appendix C and D results and an untied number"
# A sign before a quoted value, in any form, and a count written in words are numbers too: a
# negative abstract dosage, typed as a hyphen or as LaTeX's \(-\), a changed extent threshold, and
# a negative Appendix B count with TeX spacing after its minus must each fail, for its own reason.
sed 's/1\.545 times (cch130)/-1.545 times (cch130)/' "$paper" > "$scratch/negative.tex"
sed 's/at least five of the six 21q/at least two of the six 21q/' "$paper" > "$scratch/extent.tex"
sed 's/each child has 1\.545/each child has \\(-\\)1.545/' "$paper" > "$scratch/latex-minus.tex"
grep -qF 'each child has \(-\)1.545 times (cch130)' "$scratch/latex-minus.tex"
# Appendix B's between-library count, signed with TeX spacing between the minus and the digits.
sed 's/disagreed at 7 of 64/disagreed at \\ensuremath{-}\\,7 of 64/' "$paper" > "$scratch/thin-space.tex"
grep -qF 'disagreed at \ensuremath{-}\,7 of 64' "$scratch/thin-space.tex"
sed 's/disagreed at 7 of 64/disagreed at \\textminus\\thinspace 7 of 64/' "$paper" > "$scratch/named-space.tex"
grep -qF 'disagreed at \textminus\thinspace 7 of 64' "$scratch/named-space.tex"
# Section 6's first dosage, signed with a kern given by a dimension register.
sed 's/The observed values, 1\.545/The observed values, \\ensuremath{-}\\kern\\scriptspace 1.545/' "$paper" > "$scratch/scriptspace.tex"
grep -qF 'The observed values, \ensuremath{-}\kern\scriptspace 1.545' "$scratch/scriptspace.tex"
sed 's/The observed values, 1\.545/The observed values, \\ensuremath{-}\\kern\\smallskipamount 1.545/' "$paper" > "$scratch/skipamount.tex"
grep -qF 'The observed values, \ensuremath{-}\kern\smallskipamount 1.545' "$scratch/skipamount.tex"
# Table 1's sample headings swapped, its rows untouched.
sed 's/^Measurement & cch130 & cch158 &/Measurement \& cch158 \& cch130 \&/' "$paper" > "$scratch/headings.tex"
grep -qF 'Measurement & cch158 & cch130 &' "$scratch/headings.tex"
for case in 'negative|number not tied to a source: .*-1\.545 times (cch130)' \
        'extent|phrase: Extent: at least five of the six 21q interval ratios' \
        'latex-minus|abstract clause: each child has 1\.545 times (cch130) and 1\.518 times (cch158)' \
        'thin-space|phrase: read pairs from the two libraries disagreed at 7 of 64 pairs|number not tied to a source: .*disagreed at −\\,7 of 64' \
        'named-space|phrase: read pairs from the two libraries disagreed at 7 of 64 pairs|number not tied to a source: .*disagreed at −\\thinspace 7 of 64' \
        'scriptspace|clause: The observed values, 1\.545 and 1\.518, lie at or slightly above 1\.5|number not tied to a source: .*values, −\\kern\\scriptspace 1\.545' \
        'skipamount|clause: The observed values, 1\.545 and 1\.518, lie at or slightly above 1\.5|number not tied to a source: .*values, −\\kern\\smallskipamount 1\.545' \
        'headings|Table 1 row: Measurement & cch130 & cch158 & negative control cch135'; do
    IFS='|' read -r mutant reasons <<< "$case"
    if cmp -s "$scratch/$mutant.tex" "$paper"; then
        echo "the $mutant mutation did not change the paper" >&2; exit 1
    fi
    if python3 paper_numbers.py "$data" "$scratch/$mutant.tex" > /dev/null 2> "$scratch/$mutant.err"; then
        echo "the paper check passed a paper with the $mutant mutation" >&2; exit 1
    fi
    IFS='|' read -r -a wanted <<< "$reasons"
    for reason in "${wanted[@]}"; do
        if ! grep -q -- "$reason" "$scratch/$mutant.err"; then
            echo "the paper check rejected the $mutant mutation for another reason" >&2; exit 1
        fi
    done
done
echo "the paper check rejects a negative abstract dosage, as a hyphen or as LaTeX's \\(-\\)," \
    "a changed extent threshold, a negative Appendix B count with TeX spacing after its minus," \
    "and a negative Section 6 dosage spaced by a dimension register"

# Tables in the source: one ordered comparison per table of its rows, label and caption, so a row
# moved to another table, two rows reversed, a row repeated, or Tables 1 and 2's tabulars or their
# captions exchanged must each fail, even though every row and caption is still present.
python3 - "$paper" "$scratch" <<'PY'
import sys
from pathlib import Path
paper, out = Path(sys.argv[1]).read_text().split("\n"), Path(sys.argv[2])
at = lambda lines, start: next(i for i, x in enumerate(lines) if x.startswith(start))
moved = list(paper)
row = moved.pop(at(moved, "Comparison without cch176 &"))
moved.insert(at(moved, "Meets the criteria for trisomy 21? &") + 1, row)
reversed_rows = list(paper)
i, j = at(reversed_rows, "Flow cell HYLNNDSXX &"), at(reversed_rows, "Comparison without cch176 &")
reversed_rows[i], reversed_rows[j] = reversed_rows[j], reversed_rows[i]
repeated = list(paper)
repeated.insert(at(repeated, "Comparison without cch176 &") + 1, repeated[at(repeated, "Comparison without cch176 &")])
for name, lines in (("row-moved", moved), ("rows-reversed", reversed_rows), ("row-repeated", repeated)):
    (out / f"{name}.tex").write_text("\n".join(lines))
import re
text = "\n".join(paper)
for name, pattern in (("tabulars-exchanged", r"(\\begin\{tabular\}\{[^}]*\})(.*?)(\\end\{tabular\})"),
                      ("captions-exchanged", r"(\\caption\{)([^\n]*?)(\}\\label\{tab:)")):
    spans = [m.span(2) for m in re.finditer(pattern, text, flags=re.S)][:2]
    (a, b), (c, d) = spans
    (out / f"{name}.tex").write_text(text[:a] + text[c:d] + text[b:c] + text[a:b] + text[d:])
PY
for case in 'row-moved|source table 1: 11 rows, 10 expected|source table 2: 8 rows, 9 expected' \
        'rows-reversed|source table 2: 9 rows, 9 expected; row 6 is Comparison without cch176' \
        'row-repeated|source table 2: 10 rows, 9 expected' \
        "tabulars-exchanged|source table 1: |it holds table 2's grid|source table 2: |it holds table 1's grid" \
        "captions-exchanged|source table 1: |it has table 2's caption|source table 2: |it has table 1's caption"; do
    IFS='|' read -r mutant reasons <<< "$case"
    if cmp -s "$scratch/$mutant.tex" "$paper"; then
        echo "the $mutant mutation did not change the paper" >&2; exit 1
    fi
    if python3 paper_numbers.py "$data" "$scratch/$mutant.tex" > /dev/null 2> "$scratch/$mutant.err"; then
        echo "the paper check passed a paper with the $mutant mutation" >&2; exit 1
    fi
    IFS='|' read -r -a wanted <<< "$reasons"
    for reason in "${wanted[@]}"; do
        grep -qF -- "$reason" "$scratch/$mutant.err" || {
            echo "the paper check rejected the $mutant mutation for another reason" >&2; exit 1; }
    done
done
echo "the paper check rejects a table row moved to another table, two rows reversed, a row repeated," \
    "and two tables' tabulars or captions exchanged"

# Layout changes no content: the PDF's text rebuilt with a line break before Section 6's "lie" or
# after its "The observed values,", with "observed", Appendix B's "disagreed", or "usual" or
# "copies" in Section 3's overlapping control texts hyphenated across a line break, or with ff, fi,
# fl, ffi and ffl printed as ligatures and that text spelled out again, must pass the whole check, its
# self-tests included (which also run every control from wrapped, hyphenated and ligature layouts).
# A real failure is reported before any negative control: with Section 6's two dosages removed,
# Appendix B's counts reversed, or Section 6's dosage signed with the line breaking after the sign,
# in both the source and the PDF's text (as extracted and in each rebuild), the check must name
# that failure, not a control. Edits match their text across line breaks.
pdftotext -enc UTF-8 -layout "$pdf" "$scratch/paper.txt"
edit() {  # a literal \n in the new text is a line break
    python3 -c 'import sys; from paper_numbers import edit_prose; old, new, src, dst = sys.argv[1:]
open(dst, "w").write(edit_prose(open(src).read(), old, new.replace("\\n", "\n")))' "$@"
}
edit '1.518, lie' $'1.518,\n    lie' "$scratch/paper.txt" "$scratch/break-lie.txt"
edit 'The observed values, 1.545' $'The observed values,\n    1.545' "$scratch/paper.txt" "$scratch/break-values.txt"
edit 'The observed values' $'The ob-\n    served values' "$scratch/paper.txt" "$scratch/hyphen-observed.txt"
edit 'disagreed at 7 of 64' $'dis-\n    agreed at 7 of 64' "$scratch/paper.txt" "$scratch/hyphen-disagreed.txt"
edit 'the usual two' $'the us-\n    ual two' "$scratch/paper.txt" "$scratch/hyphen-usual.txt"
edit 'usual two copies of' $'usual two cop-\n    ies of' "$scratch/paper.txt" "$scratch/hyphen-copies.txt"
# The other ligature form: printed, or spelled out if the PDF's text already prints them all.
ligatures() {
    python3 -c 'import sys; from paper_numbers import ligature_layout
open(sys.argv[2], "w").write(ligature_layout(open(sys.argv[1]).read()))' "$@"
}
ligatures "$scratch/paper.txt" "$scratch/ligatures.txt"
ligatures "$scratch/ligatures.txt" "$scratch/ligatures-spelled.txt"
layouts="break-lie break-values hyphen-observed hyphen-disagreed hyphen-usual hyphen-copies ligatures ligatures-spelled"
for layout in $layouts; do
    base=paper; [ "$layout" = ligatures-spelled ] && base=ligatures  # rebuilt from the ligatured text
    if cmp -s "$scratch/$layout.txt" "$scratch/$base.txt"; then
        echo "the $layout rebuild did not change its text" >&2; exit 1
    fi
    if ! python3 paper_numbers.py "$data" "$paper" --pdf-text "$scratch/$layout.txt" > /dev/null 2> "$scratch/$layout.err"; then
        echo "the paper check failed the layout-only rebuild $layout" >&2; cat "$scratch/$layout.err" >&2; exit 1
    fi
done
for case in 'dosages-removed|The observed values, 1.545 and 1.518, lie|The observed values lie|The observed values lie|clause: The observed values, 1.545 and 1.518' \
        'counts-reversed|disagreed at 7 of 64|disagreed at 64 of 7|disagreed at 64 of 7|clause: read pairs from the two libraries disagreed at 7 of 64' \
        'signed-wrapped|The observed values, 1.545|The observed values, $-$1.545|The observed values, −\n    1.545|clause: The observed values, 1.545 and 1.518|PDF signed number: ...'; do
    IFS='|' read -r mutant old tex_new text_new reasons <<< "$case"
    edit "$old" "$tex_new" "$paper" "$scratch/$mutant.tex"
    for layout in paper $layouts; do
        edit "$old" "$text_new" "$scratch/$layout.txt" "$scratch/$mutant-$layout.txt"
        if python3 paper_numbers.py "$data" "$scratch/$mutant.tex" --pdf-text "$scratch/$mutant-$layout.txt" > /dev/null 2> "$scratch/$mutant.err"; then
            echo "the paper check passed the $mutant mutation ($layout)" >&2; exit 1
        fi
        IFS='|' read -r -a wanted <<< "$reasons"
        for reason in "${wanted[@]}"; do
            grep -qF -- "$reason" "$scratch/$mutant.err" || {
                echo "the $mutant failure ($layout) was not reported as itself" >&2; exit 1; }
        done
        if grep -q "PDF control\|the PDF check\|the source check\|layout-only" "$scratch/$mutant.err"; then
            echo "the $mutant failure ($layout) reported a control" >&2; exit 1
        fi
    done
done
echo "eight layout-only rebuilds (wrapped, hyphenated, overlapping hyphenated, ligatures printed and spelled out) pass;" \
    "three real errors are reported," \
    "in each layout, before the negative controls run"

# The run above also confirmed paper_numbers.py's built-in self-tests, each of which must fail:
# tabulars, captions or labels exchanged between the source's tables (every pair and a rotation)
# and each caption removed; and, on the PDF's text, the same exchanges of grids and caption texts,
# a removed or extra caption, moved, reversed and repeated rows, swapped headings and read counts,
# changed and signed values (PDF_CONTROLS), each prose control again on every layout-only rebuild
# of its text (a line break at each space, a hyphenated break in each word), which must itself
# pass, all of these again from whole-text layouts with every control's text wrapped, hyphenated,
# printed with ligatures, all three, or us-/ual or cop-/ies already broken in overlapping control
# texts (LAYOUTS), each of which must pass, and every planted sign variant (symbols and spelled minus or negative, after a space,
# underscore, quote or bracket, wrapped or hyphenated across lines, before a number or number word).
# A PDF that is not the pinned one must fail too.
cp "$pdf" "$scratch/other.pdf"
printf '%%%% not the pinned PDF\n' >> "$scratch/other.pdf"
if python3 paper_numbers.py "$data" "$paper" --pdf "$scratch/other.pdf" "$pdf_sha256" > /dev/null 2> "$scratch/other.err"; then
    echo "the PDF check passed a PDF that is not the pinned one" >&2; exit 1
fi
grep -q -- "is not the pinned $pdf_sha256" "$scratch/other.err"
echo "the PDF check rejects a PDF that is not the pinned one"

# A BAM whose digest does not match stops the batch reproduction before counting.
bash test_digest_stop.sh
echo "all checks passed"
