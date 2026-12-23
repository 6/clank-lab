# Stability under best-response dynamics does not characterize zero-sum games

[![Checks](https://github.com/6/clank-lab/actions/workflows/best-response-stability.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/best-response-stability.yml)

Two players repeat a [game](https://en.wikipedia.org/wiki/Bimatrix_game), and each keeps shifting toward a [best reply](https://en.wikipedia.org/wiki/Best_response) to what the other has been doing. In a [zero-sum game](https://en.wikipedia.org/wiki/Zero-sum_game), where one player's gain is the other's loss, this process approaches the set of equilibria. Can an isolated equilibrium that mixes all actions be stable under this process when no rescaling of the payoffs makes the game zero-sum? Josef Hofbauer conjectured in 1995 that it cannot, and called the question one of the main open problems in evolutionary game dynamics in [2011](https://doi.org/10.1090/psapm/069/2882634). We give such a game with three actions per player, in which the process approaches the equilibrium from every starting point, and a four-parameter family of such games around it; other arbitrarily small payoff changes destroy the stability. Cezary Olszowiec, Sebastian van Strien and Dmitry Turaev had announced in [2017](https://www.impan.pl/~feliksp/str/170605.html) that the conjecture is false.

The game has the payoffs

```math
A=\begin{pmatrix}70&35&128\\0&1400&0\\0&0&210\end{pmatrix},\qquad
B=\begin{pmatrix}0&480&464\\0&0&5\\150&0&0\end{pmatrix}
```

for the row and the column player. Its only equilibrium is $p=(5,16,16)/37$, $q=(307,42,280)/629$.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25579724](https://doi.org/10.5281/zenodo.25579724)

Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements.

This means that the three theorems of the paper are proved in Lean. That solutions exist from every start, and what the paper says about earlier work, is cited.

## Abstract

In the best-response dynamics of a two-player game, each player's mixed strategy moves toward a best reply to the other's. Josef Hofbauer conjectured that an isolated, completely mixed equilibrium can be stable under these dynamics only if the game is a rescaled zero-sum game (zero-sum after rescaling payoffs and adding constants that do not affect best replies). We give a $3\times3$ game with integer payoffs that is not a rescaled zero-sum game, whose only equilibrium is completely mixed, Lyapunov stable, and approached by all solutions uniformly. Every pair of mixed strategies near this equilibrium is the only equilibrium of a nearby game with the same properties, so the game belongs to a four-parameter family of counterexamples. Other arbitrarily small changes of the payoffs destroy the stability. Cezary Olszowiec, Sebastian van Strien and Dmitry Turaev had announced, without giving a game, that the conjecture is false. The proof removes the damping and finds a conserved quantity for the first-return map of the resulting system. All three theorems are checked in Lean.

This work has not yet been reviewed by experts. The proofs, the computations, the Lean formalization and the text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). A network connection is needed to download the pinned dependencies and their compiled files. After the download, allow a few minutes and about 7 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

The build checks the proofs, the statements and the axioms they use. [lean/README.md](lean/README.md) explains how the statements match the paper.

## Credits

Josef Hofbauer posed the conjecture; it is stated in his survey with Karl Sigmund and in his 2011 survey. Georg Ostrovski and Sebastian van Strien state it for a unique equilibrium, and Hofbauer and Ed Hopkins with asymptotic stability. Our game disproves each of these versions for the best-response dynamics, but says nothing about the replicator dynamics. That half of the 2011 version stays open. Hofbauer and Hopkins also prove that only rescaled zero-sum games are stable under all their perturbed best-response dynamics. That does not conflict with our game, whose equilibrium is stable under the dynamics without a perturbation.

Cezary Olszowiec, van Strien and Dmitry Turaev suspected before us that the conjecture fails. Olszowiec announced in 2017, for their joint work, that it is false. The abstract of that talk gives no game.

Olszowiec's 2018 thesis, whose third chapter is based on that joint work, still calls the conjecture open. It lists their joint manuscript as in preparation; we could not find it, and do not know whether it contains a counterexample. It says that the conjecture “might be incorrect” and gives evidence: a family of games, not equivalent to zero-sum games, in which an open cone of starting points converges to the equilibrium.

Vijay Krishna and Tomas Sjöström proved in [1998](https://doi.org/10.1287/moor.23.2.479) that for almost all games, play that follows one fixed cycle from an open set of starting points cannot converge to an equilibrium in which each player uses more than two actions. They also reduced such play to a map from one round to the next. Recursions like the one in our proof were studied by A. F. Beardon, S. R. Bullett and P. J. Rippon ([1995](https://doi.org/10.1017/S0308210500030286)) and by Jeffrey Lagarias and Eric Rains ([2005](https://arxiv.org/abs/math/0303007)).

Our proof covers all starting points and all solutions for one explicit game and a family around it. It is written in Lean with Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamBestResponseStability2026,
  author = {Graham, Peter},
  title = {{Stability under best-response dynamics does not characterize zero-sum games}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/best-response-stability-v1/results/best-response-stability}},
  doi          = {10.5281/zenodo.25579724}
}
```
