# Roman images of DR4 stellar pair motions 9.3 years later

[![Checks](https://github.com/6/clank-lab/actions/workflows/gaia-dr4-resolved-pairs-roman.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/gaia-dr4-resolved-pairs-roman.yml)

<img src="data/kinematics-audit.svg" width="820" alt="Unclipped Roman 9.3-year offsets for Gaia DR4 accelerating pairs next to linear displacement projection ratios across optical, accelerating, and linear pair populations">

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25138647](https://doi.org/10.5281/zenodo.25138647)

## Abstract

Roman Space Telescope commissioning images taken 9.3 years after Gaia's $J2017.5$ epoch distinguish fixed separation from constant relative motion for 28 of 151 detected Gaia DR4 accelerating resolved-pair candidates (`DiverseAcceleration` and `DiverseJerk`; Dsilva et al. 2026 and the Gaia Data Processing and Analysis Consortium) with probability at least 0.90 of exceeding twice the three-solar-mass escape speed. All 28 discriminating pairs—from three non-representative programs in Carina, the Large Magellanic Cloud, and one high-latitude field—agreed with Gaia's linear endpoint rather than fixed separation; 123 were inconclusive. All-sky, 67.6% (638,865 of 945,523) of accelerating pairs exceed twice this proxy. As Dsilva et al. noted, inner-binary photocenter motion can inflate velocity; single-epoch agreement disfavors a stationary pair with small bounded wobble alone while leaving open curved paths or inner-binary motion. In an exploratory check, 78 of 84 primary-identified (76 of 82 rematched) usable-core pairs lie closer to linear than to Gaia's published polynomial extrapolation.

This work has not yet been reviewed by experts. The measurements, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Run from this directory with Python 3 and its standard library. The verifier recomputes all 1,091 row-level classifications (zero skipped rows), every E1 combined residual, diagonal variance, $\chi^2$ score, lever arm, $2\times\sigma_R$ sensitivity check, and corrected Gaia DR4 cubic polynomial residual directly from the supplied per-frame and per-pair tables, plus E2 sub-arcsecond medians, independent Tier U blind-miss counts, and radial-coincidence intervals, and cross-checks the archived all-sky TAP, frame-manifest, matched rotated-angle null, and Table 3 summaries in under a second.

```sh
python3 -B checks/replay.py
```

## Credits

This work has made use of data from the European Space Agency (ESA) mission Gaia, processed by the Gaia Data Processing and Analysis Consortium (DPAC), with funding provided by national institutions participating in the Gaia Multilateral Agreement. K. Dsilva, A. Jorissen, G. Sadowski, C. Siopis, J. Sahlmann, J. Portell i Mora, F. Arenou, C. Babusiaux, P. Gavras, U. Bastian, N. Leclerc, B. Holl, and P. Panuzzo produced the Gaia DR4 resolved-pair and optical-pair catalogs and documented the model selection, photocenter velocity effects, and edge-outlier caveats examined here. [Dsilva et al.](https://arxiv.org/abs/2612.05719), [Gaia DR4 content](https://arxiv.org/abs/2612.06191), [Gaia mission](https://doi.org/10.1051/0004-6361/201629272), [Gaia DR4 documentation](https://gea.esac.esa.int/archive/documentation/GDR4/)

This work is based on publicly released commissioning observations made with the NASA Nancy Grace Roman Space Telescope Wide Field Instrument (12 programs listed in [checks/README.md](checks/README.md)), supported by NASA's Science Mission Directorate and obtained from MAST at the Space Telescope Science Institute, operated by AURA under NASA contract NAS5-26555 (retrieved via STScI's public AWS S3 mirror). [MAST release announcement](https://archive.stsci.edu/blog/2026/12-Dec/roman-release.html), [WFI documentation](https://roman-docs.stsci.edu/roman-instruments/the-wide-field-instrument), [Focus evolution](https://roman-docs.stsci.edu/roman-news-hub/roman-commissioning-datasets/commissioning-data-considerations)

Concurrent December 2026 public studies examining Gaia DR4 resolved-pair velocities and accelerating pairs: [Chen (December 10, 2026)](https://github.com/macrogrants/skydex/blob/22ea7da82a40be1cb9af1ac73de256489bdb457f/findings/code/gaia-dr4-wide-triple-coherence/paper.tex), [Russell (December 9, 2026)](https://doi.org/10.5281/zenodo.25082098), and [Zimmerman (December 2, 2026)](https://github.com/carlzimmerman/zimmerman-formula/blob/dd8b86a7fcc98aa419f4dc4ee94c1cb8b3b69f6c/closure_2026_12_02/RPC1_resolved_pair_newtonian_control/RESULT.md).

Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamGaiaDr4ResolvedPairsRoman2026,
  author = {Graham, Peter},
  title = {{Roman images of DR4 stellar pair motions 9.3 years later}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/gaia-dr4-resolved-pairs-roman-v1/results/gaia-dr4-resolved-pairs-roman}},
  doi          = {10.5281/zenodo.25138647}
}
```
