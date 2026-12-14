# Roman images of DR4 stellar pair motions 9.3 years later

[![Checks](https://github.com/6/clank-lab/actions/workflows/gaia-dr4-resolved-pairs-roman.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/gaia-dr4-resolved-pairs-roman.yml)

The [Gaia](https://en.wikipedia.org/wiki/Gaia_(spacecraft)) space telescope's fourth data release (DR4) includes, for the first time, a catalog of [resolved pairs](https://arxiv.org/abs/2612.05719): stars up to 4 arcseconds apart whose relative motion was fitted jointly. For each pair the catalog picks the simplest of six motion models that fits, from fixed relative motion to curved motion. The labels `DiverseAcceleration` (DA) and `DiverseJerk` (DJ) mark pairs whose fitted relative motion curves. Gaia's team uses such pairs to find candidate triple stars, since the curve can come from a hidden third star rather than the visible companion. The motion of the light center of an unresolved pair, and blended images, can also enter these fits. Whether the fitted motions are real therefore matters to anyone who uses the labels.

Commissioning images from NASA's [Nancy Grace Roman Space Telescope](https://en.wikipedia.org/wiki/Nancy_Grace_Roman_Space_Telescope), released in December 2026, were taken about 9.3 years after Gaia DR4's mid-2017 reference epoch. A single later image can give an estimate of the companion's position relative to the primary, if the stars are correctly identified. It cannot trace the path between the two epochs. We compared Roman positions of DA/DJ pairs with two simple predictions from the catalog: the companion still at its 2017 offset (fixed), or moved along a straight line at Gaia's relative proper motion (linear). We tested pairs whose catalog relative motion is large compared with a rough escape-speed scale, a yardstick used only to choose pairs. A pair counts as decisive when the Roman positions clearly favor one prediction, the straight-line motion is large compared with the uncertainties, and the catalog's own acceleration moves the companion less than half as far as its straight-line motion does.

The archived measurements, read as exploratory, show the same pattern under both rules we used for matching Roman detections to pairs. Of the tested DA/DJ pairs, every decisive one looks linear: 28 of 151 with the matching used in the analysis. With the matching rule in the plan, 23 of 112 tested pairs look linear. The count falls to 22 if we exclude one pair that shares its strongest fit in all three images with another pair. None meets the complete fixed rule; the rest are inconclusive.

These counts are not a confirmatory test. The analysis departed in several ways from a plan frozen internally, not publicly preregistered, including the matching rule, and the release cannot date when each choice was made. Most tested pairs are inconclusive, and the counts move by several pairs when the Roman uncertainties are doubled. Failing the fixed rule does not exclude fixed offsets: 23 of the 151 tested pairs meet the fixed prediction's score threshold but are inconclusive through the other conditions. One later epoch measures only the net displacement, not the path in between. The 28 linear pairs of the matching used lie in a few commissioning fields, 19 in Carina, 8 in the Large Magellanic Cloud and one at high galactic latitude, not a sample of the whole sky.

This is version 2, a correction that withdraws version 1's claim that these measurements were a prespecified test that met its sample gate; [Section 2 of the paper](paper/paper.pdf) lists the departures from the plan, and its Appendix B the other changes.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25185465](https://doi.org/10.5281/zenodo.25185465)

## Abstract

This is a correction notice. Version 1 presented its primary endpoint, a comparison of Roman Space Telescope images taken 9.3 years after Gaia's J2017.5 epoch with two reference predictions built from Gaia DR4 coefficients, the fixed catalog separation and a linear extrapolation of the relative proper motion, as a prespecified test that met its sample gate. That claim is withdrawn. The implementation departed from the internally frozen analysis plan in how Roman fits were associated with pairs, how candidates were searched, how masked cores were fitted, how uncertainties were estimated and which acceptance cuts were applied, so the counts are exploratory, not a confirmatory test. Applying the per-pair classification thresholds descriptively, with no sample-level pass or fail decision claimed, the archived measurements classify 28 of 151 tested pairs with the catalog labels `DiverseAcceleration` and `DiverseJerk` as linear with the nearest-prediction association used, and 23 of 112 with the plan's strongest-fit ranking, or 22 excluding a pair that shares its strongest fit in each of its three frames with another pair. Among the tested DA/DJ pairs, every decisive pair is classified linear under either association, and none meets the complete fixed rule. Version 1's exploratory diagnostics, all-sky table and figure are withdrawn.

This work has not yet been reviewed by experts. The measurements, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Run from this directory with Python 3 and its standard library. The verifier recomputes the class of each of the 222 attempted accelerating pairs from the recorded Roman offsets and the archived candidate fits, under both associations. It checks the count and median columns of Table 1 and the pair named in its heading, Table 2's program identifiers, pre-focus marks, frame and exposure counts, totals and caption, and text fragments of the abstract and the measurements section listed in the verifier against the recomputed values; other text is not machine-checked. It re-applies the decision rule to the stored scores of the other detected pairs. It takes the Roman offsets, each frame's control-star scatter and the archived Monte Carlo probabilities as given, and recomputes the frame uncertainties from that scatter. [checks/README.md](checks/README.md) states the scope of each check. It runs in under a second.

```sh
python3 -B checks/replay.py
```

Version 2 is a correction notice. Version 1's claim that its primary endpoint was a prespecified test that met its sample gate is withdrawn. The implementation departed from the internally frozen plan in several ways, listed in Section 2 of the paper, and the measurements are reported as exploratory. Version 2 also corrects six median distances in version 1's Table 2 and withdraws the exploratory diagnostics, the all-sky table and the figure. Appendix B of the paper lists the main changes. Independent referee checks carried out with AI models from OpenAI found these errors.

## Credits

This work has made use of data from the European Space Agency (ESA) mission Gaia, processed by the Gaia Data Processing and Analysis Consortium (DPAC), with funding provided by national institutions participating in the Gaia Multilateral Agreement. K. Dsilva, A. Jorissen, G. Sadowski, C. Siopis, J. Sahlmann, J. Portell i Mora, F. Arenou, C. Babusiaux, P. Gavras, U. Bastian, N. Leclerc, B. Holl, and P. Panuzzo produced the Gaia DR4 resolved-pair and optical-pair catalogs and documented the model selection, photocenter velocity effects, and edge-outlier caveats cited here. [Dsilva et al.](https://arxiv.org/abs/2612.05719), [Gaia DR4 content](https://arxiv.org/abs/2612.06191), [Gaia mission](https://doi.org/10.1051/0004-6361/201629272), [Gaia DR4 documentation](https://gea.esac.esa.int/archive/documentation/GDR4/)

This work is based on publicly released commissioning observations made with the NASA Nancy Grace Roman Space Telescope Wide Field Instrument (12 programs listed in [Table 2 of the paper](paper/paper.pdf), page 7), supported by NASA's Science Mission Directorate and obtained from MAST at the Space Telescope Science Institute, operated by AURA under NASA contract NAS5-26555 (retrieved via STScI's public AWS S3 mirror). [MAST release announcement](https://archive.stsci.edu/blog/2026/12-Dec/roman-release.html), [WFI documentation](https://roman-docs.stsci.edu/roman-instruments/the-wide-field-instrument), [Focus evolution](https://roman-docs.stsci.edu/roman-news-hub/roman-commissioning-datasets/commissioning-data-considerations)

Concurrent December 2026 public work on Gaia DR4 resolved pairs: orbital co-rotation in wide triples (Chen), blending behind implausible companion masses in DA/DJ solutions (Russell) and a Newtonian velocity-scale control (Zimmerman): [Chen (December 10, 2026)](https://github.com/macrogrants/skydex/blob/22ea7da82a40be1cb9af1ac73de256489bdb457f/findings/code/gaia-dr4-wide-triple-coherence/paper.tex), [Russell (December 9, 2026)](https://doi.org/10.5281/zenodo.25082098), and [Zimmerman (December 2, 2026)](https://github.com/carlzimmerman/zimmerman-formula/blob/dd8b86a7fcc98aa419f4dc4ee94c1cb8b3b69f6c/closure_2026_12_02/RPC1_resolved_pair_newtonian_control/RESULT.md).

Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamGaiaDr4ResolvedPairsRoman2026,
  author = {Graham, Peter},
  title = {{Roman images of DR4 stellar pair motions 9.3 years later}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/gaia-dr4-resolved-pairs-roman-v2/results/gaia-dr4-resolved-pairs-roman}},
  doi          = {10.5281/zenodo.25185465}
}
```
