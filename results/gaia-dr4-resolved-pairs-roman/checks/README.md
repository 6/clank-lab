# Replay and Archive Notes

## Pure-stdlib verification

Run from the result root directory:

```sh
python3 -B checks/replay.py
```

`checks/replay.py` uses only the Python 3 standard library and finishes in under one second. Version 2 is a correction notice, and the verifier checks the counts it reports at four levels.

1. **Recomputed from the per-frame and per-pair tables.** For the 201 detected DA/DJ pairs, using `data/e1-per-frame-obs.csv` and `data/e1-dadj-pairs.csv`, it:
   - derives each frame's fixed and linear residuals from the recorded Roman offset, the frame epoch and Gaia's J2017.5 separation and relative proper motion;
   - recomputes the inverse-variance combination, diagonal variances, $\chi^2$ scores, lever arm and curvature gate;
   - requires the archived class, and recomputes the Table 1 medians.
2. **Recomputed from the archived candidates.** `data/e1-candidates.csv` holds up to two of the retained two-star fits for each attempted DA/DJ frame: the fit nearest a prediction and the strongest of the others. The remaining retained fits are not archived. From these candidates and the per-frame control scales in the frame catalog, the verifier recomputes detection and class for all 222 attempted DA/DJ pairs under two associations:
   - **Nearest prediction, used in the analysis.** The archived nearest fit must be no farther from a prediction (either component order, either endpoint) than the archived alternative. A built-in corruption that moves the alternative onto the fixed prediction must fail this check. The association must also reproduce every archived frame, offset and class: 28 linear of 151 tested, none fixed. Whether the archived nearest fit was nearest among all retained fits rests on the production step.
   - **Strongest fit, the plan's ranking.** It gives 23 linear of 112 tested, none fixed. Pair 88 shares its primary with pair 83: in each of its three frames its strongest archived candidate equals pair 83's (offset, $\Delta\chi^2$ and tier), and matching to each pair's predictions orients it oppositely. Pair 83 is tested and inconclusive, so the count is 22 without pair 88.

   It also recomputes both blocks of Table 1, the pairs that differ between the associations (five undetected and one inconclusive under the strongest fit, with the eight contributing frames of those six pairs whose archived alternative is stronger), the fixed-compatible counts, the reclassification with doubled $\sigma_R$, and the programs and dates of the contributing frames.
3. **Checked against the paper.** These must appear in `paper/paper.tex` as recomputed: the count and median columns of Table 1 and the pair named in its strongest-fit heading; the first-column program identifiers, pre-focus marks, frame and exposure counts, totals and caption of Table 2; and the text fragments of the abstract and the measurements section listed in `expected_text` in `replay.py`. Other text is not machine-checked. Table 2 (frames and exposures per program, totals and pre-focus programs) is recomputed from the frame records in `data/protocol-and-queries.json`.
4. **Decision rule re-applied to stored scores.** For the other 800 detected pairs of other classes in `data/all-pairs-summary.csv`, it re-applies the rule to the stored scores. For the 69 undetected pairs of other classes, it checks only the label.

Each frame's $\sigma_R$ is recomputed from the control summaries in the frame catalog and must match the archived value: the same-frame value with at least five controls, else the median over frames of the same program, filter and tier with at least three controls, both clipped to 3–25 mas (Tier U) or 6–35 mas (Tier W), else the global median floored at 3 or 8 mas. A frame is accepted when the Gaia separation meets the band minimum (200 mas F062/F087, 220 F106, 250 F129/F158, 300 F184/F213) and the used fit is within 350 mas of a prediction with $\Delta\chi^2 \ge 25$.

It takes the per-frame Roman offsets, the control-star scatter per frame, the archived Monte Carlo probabilities $P(R>2)$ and Gaia catalog values as given. The DA/DJ total of 945,523 is an archived query result, not recomputed.

## Public data provenance

- **Gaia DR4 Archive (`gaiadr4.nss_resolved_pair`, `gaiadr4.gaia_source`):** queried via ESA Gaia TAP (`https://gea.esac.esa.int/tap-server/tap/sync`).
- **Roman WFI Commissioning Level-2 (`_cal.asdf`) detector images:** 493 detector frames from 49 exposures across 12 commissioning programs (paper Table 2), retrieved from STScI's public AWS S3 mirror of MAST Roman commissioning data (`https://stpubdata.s3.amazonaws.com/roman/public/`).
- **Pixel stage:** the production pixel extraction is not exactly reproducible. Its PSF calibration stars came from unordered, row-capped Gaia queries. Its fits are bounded least-squares runs whose convergence was not separately verified. A partial live re-extraction selected different calibration stars, and class stability under re-extraction is untested.

## Data files in `data/`

- `e1-dadj-pairs.csv`: the 222 attempted DA/DJ pairs with Gaia position, proper-motion, acceleration and jerk parameters, archived classes and the archived $P(R>2)$.
- `e1-per-frame-obs.csv`: the 309 per-frame Roman observations used under the nearest-prediction association, with per-frame $\sigma_R$, control count and fallback source.
- `e1-candidates.csv`: 414 attempted DA/DJ pair-frames with up to two archived two-star fits each (offsets in mas, pixel $\Delta\chi^2$ and tier).
- `all-pairs-summary.csv`: 1,091 attempted Gaia DR4 pairs of all classes with stored scores and classes.
- `protocol-and-queries.json`: a retrospective summary of the internally frozen protocol and its deviations (not the full plan), with all 493 frame records.
- `allsky-gaia-dr4-summary.json`: archived all-sky TAP query results. Only the DA/DJ total is used, and it is not recomputed.
- `diagnostics-summary.json` and `e2-completeness.csv`: archived from version 1's withdrawn diagnostics; they support no claim of version 2.
