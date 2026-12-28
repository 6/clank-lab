# The exact price of anarchy under presumed costs in multidimensional congestion games with affine costs, proving a conjecture of Bilò, Flammini, Gallotti and Vinci

[![Checks](https://github.com/6/clank-lab/actions/workflows/multidimensional-congestion.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/multidimensional-congestion.yml)

In a [congestion game](https://en.wikipedia.org/wiki/Congestion_game) each player picks a set of resources, such as the roads of a route, and a resource costs more the more it is used. The [price of anarchy](https://en.wikipedia.org/wiki/Price_of_anarchy) compares the worst stable outcome, in which nobody gains by switching alone, with the best outcome. What happens when players know only about some of the others? Vittorio Bilò, Michele Flammini, Vasco Gallotti and Cosimo Vinci studied games in which one group sees everybody and each of $d$ other groups sees only itself and the first. The players always act on the use they know of, and so on the costs they presume. In [2020](https://doi.org/10.3390/a13100261) the authors conjectured that, if outcomes are compared by the weighted sum of these presumed costs, the price of anarchy grows in proportion to $d$, even if all players have equal weight. We prove this for costs that are affine in the load, as in their paper, and find the exact price for every $d\ge2$, with equal and with arbitrary positive weights. It always lies between $d+1$ and $d+2$. If the same outcomes are compared by the weighted sum of the true costs instead, the price grows like a constant times $d^{4/3}$, and we find the constant.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25666006](https://doi.org/10.5281/zenodo.25666006)

## Abstract

In a $d$-dimensional congestion game the players form $d+1$ groups, of which one sees everybody and each of the others sees only itself and the first. For affine costs and pure Nash equilibria we determine the price of anarchy with respect to the weighted sum of the costs that the players presume, for every $d\ge2$, both for unweighted and for weighted players. Both values lie between $d+1$ and $d+2$, which proves a conjecture of Bilò, Flammini, Gallotti and Vinci, who had found the unweighted value for $d=2$ and the upper bound for weighted players. With respect to the weighted sum of the costs that the players actually pay, we show that the price of anarchy is asymptotic to $(2^{2/3}/3)d^{4/3}$ in both cases, where the known upper bound was quadratic. The upper bounds come from weighted sums of the equilibrium conditions. For unweighted players and presumed costs, the price of anarchy is attained by a game. All numbered statements are checked in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command downloads Lean and the compiled Mathlib library, which takes a few minutes. The build takes about a minute more and needs about 4 GB of memory. [Challenge.lean](lean/Challenge.lean) states each result, and the [Lean notes](lean/README.md) match them to the paper.

Every theorem and corollary of our own, and every statement of ours headed "Observation", is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements.

## Credits

Vittorio Bilò, Michele Flammini, Vasco Gallotti and Cosimo Vinci introduced these games and posed the conjecture in [On multidimensional congestion games](https://doi.org/10.3390/a13100261). They proved the upper bound for presumed costs and weighted players, which our lower bound matches, and found both prices for $d=2$ and unweighted players. Their quadratic upper bound for perceived costs rests on a theorem of Dimitris Fotakis, Vasilis Gkatzelis, Alexis Kaporis and Paul Spirakis ([2012](https://doi.org/10.1007/s00224-011-9355-2)).

The games for weighted players adapt a path of resources used by Kshipra Bhawalkar, Martin Gairing and Tim Roughgarden ([2014](https://doi.org/10.1145/2629666)) for players who all see each other. The mathematics and its formalization were produced by models from OpenAI, and the statement file and the text by a model from Anthropic. The formal proof uses Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamMultidimensionalCongestion2026,
  author = {Graham, Peter},
  title = {{The exact price of anarchy under presumed costs in multidimensional congestion games with affine costs, proving a conjecture of Bilò, Flammini, Gallotti and Vinci}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/multidimensional-congestion-v2/results/multidimensional-congestion}},
  doi          = {10.5281/zenodo.25666006}
}
```
