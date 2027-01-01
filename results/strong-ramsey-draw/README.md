# A strong Ramsey draw on one infinite board for four triangles sharing an edge, answering David, Hartarsky and Tiba

[![Checks](https://github.com/6/clank-lab/actions/workflows/strong-ramsey-draw.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/strong-ramsey-draw.yml)

Two players take turns drawing a line between two dots that are not yet joined, each in their own color, and the first to finish a chosen figure in their color wins. This is the strong Ramsey game, a [positional game](https://en.wikipedia.org/wiki/Positional_game) related to [Ramsey theory](https://en.wikipedia.org/wiki/Ramsey_theory). With enough dots, but finitely many, the first player can always win. With infinitely many dots the second player might be able to hold out forever. The figure here has six dots: two joined to each other and both joined to each of the other four. In 2020 Stefan David, Ivailo Hartarsky and Marius Tiba showed that the second player can hold out when there are two separate infinite boards, and asked what happens on one. We prove that the second player can hold out there too, so the game is a draw. Jiangdong Ai and Xin Yan had already answered a question of Dan Hefetz and coauthors by proving draws on this board for a family of bipartite graphs.

![Nine blue lines form the winning figure. Four triangles share the line from x to y, with a, b, c and d as their tips.](target.svg)

Our strategy shows that on a board with $n$ dots the first player needs at least $n/4$ of her own moves to force a win, so the number of moves grows without limit. Whether the same can happen for complete graphs, a question of József Beck, is not settled here.

Checked in Lean from the definitions, except the standard strategy-stealing step; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25878027](https://doi.org/10.5281/zenodo.25878027)

Lean checks that the second player has a strategy under which the first player never finishes the figure first, and that a first player who can force a win on $n$ dots within $N$ moves has $N\ge n/4$. In the corollary to Theorem 1, the paper applies the strategy-stealing result of Hefetz and coauthors to rule out a winning strategy for the second player too, giving the draw.

The passage headed "Connecting step" in the paper is a short linking argument. It was read in review, before the last fixes, by an AI model from a different company than the one whose model wrote it, or by a separate AI session that had no part in writing it, not by machine proof. Every theorem of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements.

## Abstract

In the strong Ramsey game, two players alternately claim free edges, and the first to own a copy of the target graph wins. We prove a draw on the countably infinite complete graph for $G=K_6\setminus K_4$, four triangles sharing an edge. This answers a question of David, Hartarsky and Tiba, who proved the same for two disjoint infinite boards. Ai and Yan had already shown that draws occur on this board for an infinite family of bipartite graphs. The second player combines a finite table of replies with two ways of making repeated threats, showing that the first player needs at least $n/4$ of her own moves to force a win on $K_n$. Lean verifies the finite bound and the second player's strategy for avoiding defeat, while the strategy-stealing result of Hefetz and coauthors for graphs ($k=2$) with target $H=G$ lets the first player avoid defeat too.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). The proof uses only Lean's core library. Allow about 15 minutes on two processor cores and 3 GB of memory.

```sh
cd lean
lake build
```

The build checks the proofs of the two Lean statements and every entry of the table of positions, compares the statements with definitions written out in one file and checks the axioms used. [Lean details](lean/README.md) explain how the formal statements match the paper.

## Credits

Stefan David, Ivailo Hartarsky and Marius Tiba posed the question in [*Strong Ramsey games in unbounded time*](https://arxiv.org/abs/1710.09955), after proving the draw on two boards, and we adapt one of their lemmas to a single board. The argument that lets the second player make threats forever comes from [Nathan Bowler and Henri Ortmüller](https://arxiv.org/abs/2512.16722), who proved a draw for a version of this figure with triples in place of edges. They also proved that [the first player wins](https://arxiv.org/abs/2512.03664) for the smaller figure with three outer dots.

[Jiangdong Ai and Xin Yan](https://arxiv.org/abs/2612.48438) proved draws on the countably infinite complete graph for an infinite family of bipartite graphs and gave a lower bound of $n-3$ moves on sufficiently large finite boards for each of those graphs. The question whether such graphs exist was asked by [Dan Hefetz, Christopher Kusch, Lothar Narins, Alexey Pokrovskiy, Clément Requilé and Amir Sarid](https://arxiv.org/abs/1605.05443), and goes back to József Beck's [question about complete graphs](https://doi.org/10.1016/S0012-365X(01)00224-2). The proof, apart from the strategy-stealing step, is formalized in [Lean 4](https://lean-lang.org).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamStrongRamseyDraw2026,
  author = {Graham, Peter},
  title = {{A strong Ramsey draw on one infinite board for four triangles sharing an edge, answering David, Hartarsky and Tiba}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/strong-ramsey-draw-v1/results/strong-ramsey-draw}},
  doi          = {10.5281/zenodo.25878027}
}
```
