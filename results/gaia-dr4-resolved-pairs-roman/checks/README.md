# Replay and Archive Notes

## Pure-stdlib verification

Run from the result root directory:

```sh
python3 -B checks/replay.py
```

`checks/replay.py` uses only the Python 3 standard library and finishes in under one second. It distinguishes two levels of checking:

1. **Direct recomputation from supplied per-frame and per-pair tables:**
   - Recomputes every E1 inverse-variance combined Roman uncertainty $\sigma_{R,\mathrm{comb}}$, weighted residual vector, diagonal variances $V_{\mathrm{fixed},j}$ and $V_{\mathrm{linear},j}$, operational scores $\chi^2_{\mathrm{fixed}}$ and $\chi^2_{\mathrm{linear}}$, lever arm, $2\times\sigma_R$ sensitivity, and corrected Gaia DR4 cubic polynomial residual ($j\Delta t(\Delta t^2 - T_B^2)/6$ with $T_B = 2.0$ yr) directly from `data/e1-per-frame-obs.csv` and `data/e1-dadj-pairs.csv`.
   - Recomputes all 1,091 row-level classifications in `data/all-pairs-summary.csv` at full precision with zero skipped rows, including high-lever inconclusive counts excluding pair 220 (`lever_sigma = 4.99959`).
   - Recomputes E2 Tier U blind-miss counts (both original tier-assigned 53/672 and independent same-frame Tier U eligibility 68/666 with 15 Tier W rescues), sub-arcsecond FX-only and FX+LN medians, the F062 contrast flow (195 to 123 to 67 to 25), and per-bin / per-program filtered radial-coincidence fractions and Wilson 95% intervals directly from `data/e2-completeness.csv`.
2. **Summary cross-checks (trusted upstream inputs or archived summaries, not re-extracted from raw pixels or live TAP):**
   - Accepts upstream per-frame Roman centroids and Monte Carlo $P(R>2)$ probabilities as inputs, and cross-checks all-sky Gaia DR4 TAP counts and predicate definitions in `data/allsky-gaia-dr4-summary.json`, the 493-frame manifest and STScI focus-timeline counts in `data/protocol-and-queries.json`, and the matched rotated-angle null (53 targets, 17 frames, 530 valid fixed-angle best-of-two trials with 0 masked/edge-dropped), Table 3 standardized residual scatter and OP-only comparisons, Appendix Table 4 signed PA summaries, E3 exploratory summaries, and all 28 discriminating pairs' `gaia_source` component parallaxes in `data/diagnostics-summary.json`.

## Figure regeneration

Regenerate `data/kinematics-audit.pdf` and `data/kinematics-audit.svg` (requires `matplotlib` and `numpy`):

```sh
python3 checks/make_figure.py
```

## Public data provenance and commissioning programs

- **Gaia DR4 Archive (`gaiadr4.nss_resolved_pair`, `gaiadr4.optical_pair`, `gaiadr4.gaia_source`):** Queried via ESA Gaia TAP (`https://gea.esac.esa.int/tap-server/tap/sync`). Exact ADQL predicates and optical-pair `acceleration_flag` counts (9,915,773 flag 0; 163,452 flag 1; 408,078 flag 2) are archived in `data/allsky-gaia-dr4-summary.json`.
- **Roman WFI Commissioning Level-2 (`_cal.asdf`) detector images:** 493 detector frames from 49 distinct `(program, exposure)` combinations covering 14 distinct $1^\circ$-separated sky fields (25 exposure-centroid sub-pointings at $0.25^\circ$) across 12 commissioning programs retrieved from STScI's public AWS S3 mirror of MAST Roman commissioning data (`https://stpubdata.s3.amazonaws.com/roman/public/`), spanning September 28 to November 12, 2026 (MJD 61311.81–61356.06):
  - High latitude: programs 1012 (58 frames, $|b| \ge 29.5^\circ$), 1015 (52), 1023 (19), 1049 (35, COSMOS), 1060 (12), 1061 (38, EDF-S), 1062 (38, EDF-S/Fornax), 1089 (31).
  - Carina Galactic plane: program 1059 (66 frames).
  - Inner Galactic plane ($b = +0.4^\circ$): program 1053 (78 frames).
  - Large Magellanic Cloud: program 1008 (56 frames).
  - Globular cluster M13: program 1055 (10 frames).
- **Focus timeline:** Per STScI Commissioning Data Considerations (Focus Evolution), mirror focus adjustments occurred on October 3, 8, and 12, 2026. Of the 493 frames, 126 precede final focus (106 before October 3: all 78 in 1053, all 10 in 1055, and 18 in 1062; plus 20 in 1062 on October 3–11). All 28 discriminating E1 pairs come from post-final-focus exposures in programs 1059 (October 23, 2026), 1008 (October 24, 2026), and 1012 (October 30, 2026).
- **Live pixel-stage reproducibility caveat:** The production pixel-extraction step queried per-frame Gaia PSF calibration stars with an unordered `SELECT TOP N`. Re-running live extraction on seven frames (161 pair-frame fits) returned 142 of 500 overlapping stars on one Carina detector and shifted pair offsets by a median of 1.94 mas, up to 11.6 mas on Tier U DA/DJ fits, with one 971 mas Tier W discrepancy. Direct inspection confirms that zero of the 14 discriminating Tier W pairs appear on those seven frames (the 971 mas case is a non-E1 `ResolvedPairLinear` pair), and both discriminating Tier U pairs on those frames (pairs 30 and 157) shifted by under 5.1 mas with no change in component identity, tier, or class; the remaining 14 discriminating Tier W pairs on other frames were not re-extracted. Ordering future queries by `source_id` makes fresh runs deterministic but cannot recover the original unordered subset.

## Data files in `data/`

- `all-pairs-summary.csv`: 1,091 active Gaia DR4 pairs on Roman detector pixels with full-precision scores, `optical_acceleration_flag`, and independent Tier U eligibility flags.
- `e1-dadj-pairs.csv`: 222 active DA/DJ pairs with full Gaia position, proper-motion, acceleration, and jerk parameters.
- `e1-per-frame-obs.csv`: 309 matched per-frame Roman observations for E1 pairs with per-frame `sig_r_frame_mas`, control count, fallback source, and pixel-fit reduced $\chi^2_\nu$.
- `e2-completeness.csv`: 1,137 blind Roman companion detections around selected Gaia primaries.
- `allsky-gaia-dr4-summary.json`: all-sky Gaia DR4 TAP counts, predicates, and `optical_pair` flag breakdown.
- `protocol-and-queries.json`: release-safe dated internally frozen protocol summary, all 493 frame metadata records, and full deviations log.
- `diagnostics-summary.json`: corrected DJ polynomial summaries ($T_B = 2.0$ yr), Table 3 standardized scatter and OP-only comparisons, matched rotated-angle null, signed PA Table 4, and E3 summaries.
- `kinematics-audit.pdf` / `kinematics-audit.svg`: vector Figure 1 generated by `checks/make_figure.py`.
