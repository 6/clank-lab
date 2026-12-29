# Breaker wins the Chvátal–Erdős triangle game once the bias passes about √2·√n

[![Checks](https://github.com/6/clank-lab/actions/workflows/triangle-game.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/triangle-game.yml)

In the [complete graph](https://en.wikipedia.org/wiki/Complete_graph) on n vertices, Maker takes one unused edge and Breaker takes q, or all that remain. They repeat, with Maker trying to own a triangle. How large must q be to stop Maker? [Chvátal and Erdős](https://users.renyi.hu/~p_erdos/1978-06.pdf) posed the problem in 1978 and gave a lower bound. We match it to leading order. For any fixed ε > 0 and all sufficiently large n, Breaker wins if q ≥ (√2 + ε)√n and loses if q ≤ (√2 − ε)√n. The exact threshold remains open.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25735000](https://doi.org/10.5281/zenodo.25735000)

## Abstract

In 1978 Chvátal and Erdős asked how many edges per turn Breaker needs to stop Maker, who takes one edge per turn, from building a triangle in the complete graph on $n$ vertices. We prove that with Maker moving first the least such number is $(\sqrt2+o(1))\sqrt n$, matching the lower bound from their star strategy. This answers a question of Lüderssen, Nießen and Rathke by showing that letting Breaker save unused moves for later turns leaves the leading constant unchanged. Following a suggestion of Glazik and Srivastav, we allow Maker to build large stars and, like Nesan, study edges joining their centers. Breaker uses a potential to control Maker's edges across all pairs of vertex sets simultaneously, so we can apply Scott's regularity theorem after a star has grown. Lean checks both bounds and the limit.

This work has not yet been reviewed by experts. The proof, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Every statement of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement.

Install [elan](https://github.com/leanprover/elan) and Git. From this folder run

```sh
cd lean
lake exe cache get
lake build
```

Allow about ten minutes after downloads on a multicore machine. The build checks both bounds, the limit and their axioms. The [guide to the Lean proof](lean/README.md) links the game rules to the statements. Lean proves the partition directly and uses its own choices of constants.

## Credits

Chvátal and Erdős gave the star strategy for Maker. [Balogh and Samotij](https://doi.org/10.37236/559) improved the bound for Breaker. [Glazik and Srivastav](https://doi.org/10.1016/j.ejc.2022.103536) improved it to √(8/3) times √n and suggested allowing larger stars. [Lüderssen, Nießen and Rathke](https://arxiv.org/abs/2609.38138v1) determined the threshold when Breaker can save moves and asked whether saving matters to leading order. Our answer is no.

In concurrent work [Sri Nesan](https://github.com/snesan821/triangle-game/blob/ccd7bc62ee574a0662667ffff2e7bafabd046044/paper.pdf) obtained a constant of about 1.6125 by studying cuts and the growth of two stars. Our argument uses a potential to count edges across many sets at once and [Scott's regularity theorem](https://arxiv.org/abs/1010.0628v2) to analyze those counts. We use Lean and Mathlib. See [further credits](checks/README.md) for related games and earlier methods.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTriangleGame2026,
  author = {Graham, Peter},
  title = {{Breaker wins the Chvátal--Erdős triangle game once the bias passes about √2·√n}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/triangle-game-v1/results/triangle-game}},
  doi          = {10.5281/zenodo.25735000}
}
```
