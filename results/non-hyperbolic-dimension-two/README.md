# A finitely presented non-hyperbolic group of cohomological dimension two without Baumslag–Solitar subgroups

[![Checks](https://github.com/6/clank-lab/actions/workflows/non-hyperbolic-dimension-two.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/non-hyperbolic-dimension-two.yml)

A [hyperbolic group](https://en.wikipedia.org/wiki/Hyperbolic_group) is a finitely generated group whose large-scale geometry is negatively curved. The [Baumslag–Solitar groups](https://en.wikipedia.org/wiki/Baumslag%E2%80%93Solitar_group) $\mathrm{BS}(p,q)$, with two generators and one relation, where $p$ and $q$ are nonzero integers, are a standard obstruction to hyperbolicity. In their [survey of one-relator groups](https://arxiv.org/abs/2501.18306) (2025), Marco Linton and Carl-Fredrik Nyberg-Brodda recorded as open whether a finitely presented group of [cohomological dimension](https://en.wikipedia.org/wiki/Cohomological_dimension) two can avoid all of these groups without being hyperbolic. We construct such a group. The construction modifies a cube complex of Robert Kropholler.

Two related questions are not settled here: Gersten's, on one-relator groups, and [Bestvina's](https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf), on fundamental groups of non-positively curved 2-complexes.

Written proof, with Lean assuming four published theorems; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25717577](https://doi.org/10.5281/zenodo.25717577)

Every theorem, proposition and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement; some supporting results' wording was not separately compared. 6 Lean statements are too long to print with our definitions written out in full, so that form of each is left out of the check's output: CdTwo.Paper.count, CdTwo.Paper.level, CdTwo.Paper.group_a, CdTwo.Paper.group_b, CdTwo.Paper.group_c and CdTwo.Paper.group_d. The Lean files state each with the definitions by name.

## Abstract

We construct a finitely presented group of integral cohomological dimension two that is not hyperbolic and contains no Baumslag–Solitar subgroup $\mathrm{BS}(p,q)$ with $p$ and $q$ nonzero. This answers a question recorded as open by Marco Linton and Carl-Fredrik Nyberg-Brodda. The group is a subgroup of a hyperbolic group. The construction modifies a cube complex of Robert Kropholler by restricting its defining graphs with binary labels. This makes all ascending and descending links simply connected and acyclic and bounds the shorter side of every flat rectangle, and a count of cubes gives a level whose quotient has Euler characteristic greater than one. The main theorem is proved in Lean on the assumption of four published theorems.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With elan installed, run the following from this result directory. After the Mathlib download it takes a few minutes and about 8 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

[Challenge.lean](lean/Challenge.lean) displays the main theorem, its four hypotheses and the definitions in its conclusion, and checks the axioms used. [Statements.lean](lean/CdTwo/Statements.lean) has one theorem for each lemma and proposition of the paper, or lettered part. [LEAN.md](LEAN.md) explains the definitions used inside the four hypotheses.

Lean checks the statements by its own proofs, which do not always follow the paper. For Lemmas 6(c), 7(b), 9 and 10 and Proposition 12(d) the two arguments differ, and there the printed argument is not machine-checked. Section 10 of the paper says how they differ.

These connections between the Lean statements and the paper are also outside the Lean check:

- Hyperbolic groups. Lean's definition, by an action on a graph, agrees with the usual one by the Švarc–Milnor lemma.
- Cube complexes. Lean describes a cube complex by its cubes, colors and faces. Its conditions for flag links, the homology of a point and flat rectangles are the usual ones written out for this description. For a connected complex, its condition for simple connectivity agrees with the usual one, because the fundamental group is the group of edge loops modulo squares.
- Universal covers. The universal cover is unique up to isomorphism.
- Cohomological dimension. Lean proves that $\mathbb{Z}$ has a finite free resolution of length two and no projective resolution of length one. By definition, this gives cohomological dimension two.

Section 9 of the paper, which compares the group with known results, is not checked in Lean.

With a standard TeX Live installation, rebuild the PDF from the paper folder by running

```sh
cd paper
latexmk -pdf paper.tex
```

## Credits

Marco Linton and Carl-Fredrik Nyberg-Brodda state the question just after Remark 2.6.2 of their [survey](https://arxiv.org/abs/2501.18306). Without the restriction on dimension, Noel Brady [first answered it](https://doi.org/10.1112/S0024610799007644), with a finitely presented subgroup of a torsion-free hyperbolic group of dimension three. Giovanni Italiano, Bruno Martelli and Matteo Migliorini gave [an example of finite type](https://arxiv.org/abs/2105.14795), of dimension four. Bruno Martelli gave [a CAT(0) example in dimension four](https://arxiv.org/abs/2511.10530) without $\mathbb{Z}^2$ subgroups. S. M. Gersten proved that finitely presented subgroups of a hyperbolic group [of cohomological dimension two](https://doi.org/10.1112/jlms/54.2.261) are hyperbolic. Here only the subgroup has dimension two. Giles Gardam, Dawid Kielak and Alan D. Logan discuss [two versions of the question](https://arxiv.org/abs/2112.01331) for groups with a finite classifying space, and note that they are open in cohomological dimension two. The cube complex modifies one of [Robert Kropholler](https://arxiv.org/abs/1808.09505), whose construction extends work of Yash Lodha.

The proof uses a hyperbolicity criterion of [Anthony Genevois](https://doi.org/10.5802/aif.3430), a theorem of [François Dahmani, Suraj Krishna Meda Satish and Jean Pierre Mutanguha](https://doi.org/10.2140/gt.2025.29.259), and two standard facts from the book of Martin Bridson and André Haefliger: the CAT(0) criterion for cube complexes, also stated by [Anna Vijayan](https://arxiv.org/abs/1510.05729), and the absence of $\mathbb{Z}^2$ and of unequal conjugate powers in torsion-free hyperbolic groups. The Morse theory is due to Mladen Bestvina and Noel Brady. The formal proof uses Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamNonHyperbolicDimensionTwo2026,
  author = {Graham, Peter},
  title = {{A finitely presented non-hyperbolic group of cohomological dimension two without Baumslag--Solitar subgroups}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/non-hyperbolic-dimension-two-v1/results/non-hyperbolic-dimension-two}},
  doi          = {10.5281/zenodo.25717577}
}
```
