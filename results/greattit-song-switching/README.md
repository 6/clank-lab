# Post-switch singing rebound and pause-inclusive song occupancy in wild great tits

[![Checks](https://github.com/6/clank-lab/actions/workflows/greattit-song-switching.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/greattit-song-switching.yml)

Wild [great tits](https://en.wikipedia.org/wiki/Great_tit) often repeat a song type before switching to another. Marcel Lambrechts and André Dhondt reported that the birds sang more densely when they resumed after a switch. A held-out analysis of Wytham Woods recordings found the same pattern. In an exploratory comparison with repeated song types, a 20-second window after the pause had 4.13 percentage points more song after a switch. Starting the window before the pause gave an estimate of −0.77 percentage points. The estimate including the pause was +0.75 percentage points over 40 seconds and +3.01 percentage points over 20 seconds when the matched pauses differed by half a second or less.

<img src="data/figure.svg" width="640" alt="Four estimates with interval bars. Not counting the pause: about 4.1 points at 20 seconds and 2.4 at 40. Counting it: about minus 0.8 and plus 0.7.">

How much more great tits sang after switching songs than after repeating one. The increase is clear when timing starts after the pause, and much smaller or reversed when the pause counts. Bars show 95% confidence intervals.

Computer-assisted; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25164611](https://doi.org/10.5281/zenodo.25164611)

## Abstract

Lambrechts and Dhondt reported that wild great tits sang longer songs or paused less between songs after switching song types. We developed the analysis on Wytham Woods recordings from 2020 and tested it on 2021–2022 recordings. Across 665 matched pairs, the share of time spent singing between successive songs after the pause was 5.05 percentage points higher after switches (95% confidence interval 3.72 to 6.35), adjusting for typical song-type timing. Switch pauses averaged 8.64 seconds versus 4.39 at continuations. In an exploratory analysis of 20-second windows, switches had 4.13 percentage points more annotated song when the window began after the pause (3.09 to 5.17). Starting the same comparison at the onset of the last song before the pause gave −0.77 percentage points (−1.46 to −0.08). The pause-inclusive estimate was positive over 40 seconds and over 20 seconds among pairs with pauses within half a second of each other.

This work has not yet been reviewed by experts. The analyses, computations, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Run from this directory with Python 3.12 and its standard library (under one second) to check internal consistency of the released summary tables and run deterministic unit tests of the clean-duty and fixed-window occupancy logic:

```sh
python3 -B checks/replay.py
```

To replay the primary, strict ringed-father, and fixed-window analyses from the original public recordings table, download the Wytham Great Tit Song Dataset (OSF `n8ac9`), install `checks/requirements.txt`, and run `python3 -B checks/replay.py --wytham-dir /path/to/osf_n8ac9` (about 10 seconds once downloaded). Details and download links are in [checks/README.md](checks/README.md).

## Credits

This note builds directly on [Marcel Lambrechts and André A. Dhondt (1988)](https://doi.org/10.1016/S0003-3472(88)80002-2), who described within-bout pause lengthening and post-switch rebound in wild great tits and proposed the anti-exhaustion hypothesis as context, and on [Angelika Poesel and Bart Kempenaers (2000)](https://etoecoevo.org/cont/publicaciones/etologia/Etologia_vol.8_pp.1-7.pdf), who measured post-switch performance increases across adjacent bouts in blue tits. All acoustic data come from the public [Wytham Great Tit Song Dataset](https://doi.org/10.17605/OSF.IO/N8AC9) collected, annotated, and openly released by Nilo Merino Recalde, Andrea Estandía, Loanne Pichot, Antoine Vansse, Ella F. Cole, and Ben C. Sheldon (2024). Additional historical and recent studies are listed in [checks/README.md](checks/README.md).

Analyses and verification scripts use Python, NumPy, and SciPy.

Apache-2.0 (see the repository's LICENSE), except the third-party material listed in [THIRD_PARTY.md](THIRD_PARTY.md).

## Cite

```bibtex
@misc{GrahamGreattitSongSwitching2026,
  author = {Graham, Peter},
  title = {{Post-switch singing rebound and pause-inclusive song occupancy in wild great tits}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/greattit-song-switching-v1/results/greattit-song-switching}},
  doi          = {10.5281/zenodo.25164611}
}
```
