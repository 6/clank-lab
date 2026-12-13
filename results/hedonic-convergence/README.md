# Convergence of individually stable moves in symmetric hedonic games

[![Checks](https://github.com/6/clank-lab/actions/workflows/hedonic-convergence.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/hedonic-convergence.yml)

Suppose people form clubs and each person wants a larger fraction of friends in their club. Friendships are mutual. In this [hedonic game](https://en.wikipedia.org/wiki/Hedonic_game), someone can move if they gain and nobody in the new club loses. [Felix Brandt, Martin Bullinger and Anaëlle Wilczynski](https://pub.dss.in.tum.de/brandt-research/individual.pdf) proved in 2021 that the moves end if everyone starts alone. In the [extended paper](https://arxiv.org/abs/2211.09571v1) in 2022 they asked whether the moves end when clubs already exist. We prove that the moves always end, in fewer than $n^3$ steps for $n>0$ people. We also determine which rules for adjusting a sum of mutual scores by club size guarantee that moves always end when scores can be any real numbers.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25162840](https://doi.org/10.5281/zenodo.25162840)

## Abstract

In a hedonic game, players care about their own coalition. A move is individually stable if the mover gains and nobody in the receiving coalition loses. Suppose friendship is mutual and payoffs equal the number of friends divided by coalition size, including oneself. Brandt, Bullinger and Wilczynski proved convergence from singletons and asked about arbitrary starts. We prove that every sequence of individually stable moves from any partition has fewer than $n^3$ moves for $n>0$ players. For each coalition our new potential records the fewest friendships inside a subset of each size.

More generally, multiply each player's sum of internal edge weights by a positive function of coalition size. For binary symmetric weights, strict decrease guarantees convergence, meaning every path from every partition is finite. For symmetric real weights, convergence in every game holds exactly when the function is constant on sizes two and above. This extends to nonnegative weights under Demeulemeester and Peters' hospitality condition, which limits the decrease and allows $1/s$. Explicit cycles on three coalitions prove necessity. Lean checks all three results.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Git and [Elan](https://github.com/leanprover/elan). From this folder run

```sh
cd lean
lake exe cache get
lake build
```

Allow several minutes and space for Lean and the Mathlib cache on the first run. The build checks the theorem, examples and allowed axioms. See the [guide to the formal statement](lean/README.md).

## Credits

[Felix Brandt, Martin Bullinger and Anaëlle Wilczynski](https://doi.org/10.1145/3588753) posed the question after Proposition 5.4 and proved the bound for singleton starts. Their Theorems 5.1 and 5.3 already imply cycles with real and nonnegative weights, respectively. [Haris Aziz, Felix Brandt and Paul Harrenstein](https://www.ifaamas.org/Proceedings/aamas2014/aamas/p5.pdf) introduced fractional hedonic games. We use the simple symmetric model they developed with [Florian Brandl, Martin Olsen and Dominik Peters](https://doi.org/10.1145/3327970). Counting friendships in sparse subsets lets us handle arbitrary starts.

[Tom Demeulemeester and Jannik Peters](https://doi.org/10.4230/LIPIcs.MFCS.2023.41) proposed classifying convergence for size-dependent payoffs. We use their [model and hospitality condition](https://arxiv.org/abs/2412.01666v2). Individual stability goes back to [Jacques Drèze and Joseph Greenberg](https://doi.org/10.2307/1912943). The constant case uses the internal edge sum of [Anna Bogomolnaia and Matthew Jackson](https://doi.org/10.1006/game.2001.0877), generalized by [Warut Suksompong](https://doi.org/10.1016/j.mathsocsci.2015.07.004). We construct cycles for the converse. Lean and Mathlib check the arguments from the definitions.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamHedonicConvergence2026,
  author       = {Graham, Peter},
  title        = {{Convergence of individually stable moves in symmetric hedonic games}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/hedonic-convergence-v1/results/hedonic-convergence}},
  doi          = {10.5281/zenodo.25162840}
}
```
