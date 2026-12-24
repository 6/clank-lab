# Two linked triangles delay sandpile recurrence

[![Checks](https://github.com/6/clank-lab/actions/workflows/sandpile-delay.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/sandpile-delay.yml)

In a [sandpile model](https://en.wikipedia.org/wiki/Abelian_sandpile_model), a site holding at least as many grains as it has edges topples and sends one along each of them, and a sink swallows the grains that reach it. A settled pile is recurrent if it can be reached from every other pile by adding grains and letting sites topple. Zoran Šunić asked, in [a 2010 paper of László Babai and Evelin Toumpakari](https://people.cs.uchicago.edu/~laci/REU10/evelin.pdf), about models whose edges between sites are undirected. Can the largest number of grains that leaves the pile not yet recurrent be more than twice as large when the grains are spread out as when they are all stacked on one site? It can. We give a family of models with six sites in which the ratio tends to three, and exceeds two from the sixth model on. So a bound for single stacks extends to all inputs, by a constant factor valid for every undirected model, only if that factor is at least three.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25608542](https://doi.org/10.5281/zenodo.25608542)

Every statement of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; some supporting lemmas' wording was not separately compared. 5 Lean statements are too long to print with our definitions written out in full, so that form of each is left out of the check's output: Challenge.classes, Challenge.question, Challenge.additive, Challenge.process and Challenge.stabilization. The Lean files state each with the definitions by name.

## Abstract

In a sandpile model, a site holding at least as many grains as it has outgoing edges topples, sending one grain along each, and grains that reach a sink are lost. Once no site can topple, the state is transient if some state cannot lead to it by adding grains and toppling. The transience class is the largest number of grains that can be put in with a transient state as the result. Zoran Šunić asked whether, in an undirected model, it is at most twice the largest such number for grains put on a single site. We show that it is not. For every integer $s\ge1$ we give an undirected model with six sites whose transience class is $6s+42$ and whose single-site maximum is $2s+26$. The ratio exceeds two for $s\ge6$ and tends to three. The same models refute the literal form of a conjecture of Ayush Choure and Sundar Vishwanathan, that the two maxima differ by at most the size of the graph, with size read as the number of edges. All numbered statements are checked in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization, figure and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this directory with [Elan](https://github.com/leanprover/elan), run the following commands. The build takes seconds once the toolchain is downloaded.

```sh
cd lean
lake build
```

## Credits

Zoran Šunić posed the question, recorded as Question 8.6 by [László Babai and Evelin Toumpakari](https://people.cs.uchicago.edu/~laci/REU10/evelin.pdf), whose definitions we use. Šunić also gave a two-site example with ratio two, which refuted a conjecture of [László Babai and Igor Gorodezky](https://people.cs.uchicago.edu/~laci/papers/bg-sandpile-soda07.pdf) that a single site always does as well. [Ayush Choure and Sundar Vishwanathan](https://arxiv.org/abs/1105.3368v3) conjectured the additive bound. Our models refute its literal form. They don't refute a bound with a constant times the number of edges, and they say nothing about graphs without repeated edges.

The least action principle is stated by [Anne Fey, Lionel Levine and Yuval Peres](https://doi.org/10.1007/s10955-009-9899-6), who credit the name to Deepak Dhar. Uniqueness of the stable result is due to [Deepak Dhar](https://doi.org/10.1103/PhysRevLett.64.1613) and to [Anders Björner, László Lovász and Peter Shor](https://doi.org/10.1016/S0195-6698(13)80111-4), and our tests for recurrence are forms of Dhar's burning test. The proof is checked in [Lean](lean/README.md).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamSandpileDelay2026,
  author       = {Graham, Peter},
  title        = {{Two linked triangles delay sandpile recurrence}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/sandpile-delay-v1/results/sandpile-delay}},
  doi          = {10.5281/zenodo.25608542}
}
```
