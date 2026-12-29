# Groups with ET0L word problem are virtually free

[![Checks](https://github.com/6/clank-lab/actions/workflows/et0l-word.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/et0l-word.yml)

Fix finitely many moves, together with their reverses, that generate a [group](https://en.wikipedia.org/wiki/Group_(mathematics)), such as the turns of a puzzle. The [word problem](https://en.wikipedia.org/wiki/Word_problem_for_groups) asks which sequences of moves compose to the identity. For a group of puzzle moves this means leaving every possible state unchanged. How complicated must a grammar be to produce exactly these sequences? David Muller and Paul Schupp showed in 1983, with a later theorem of Martin Dunwoody, that [context-free grammars](https://en.wikipedia.org/wiki/Context-free_grammar) suffice exactly for the [virtually free groups](https://en.wikipedia.org/wiki/Virtually_free_group). ET0L grammars are stronger. They come from [L-systems](https://en.wikipedia.org/wiki/L-system), models of plant growth in which all symbols are rewritten at the same time. Laura Ciobanu, Murray Elder and Michal Ferov conjectured in [2018](https://doi.org/10.1142/S0218196718500145) that they give no further groups. We prove this second part of their conjecture. The first part concerns the smaller class of EDT0L grammars. Takao Yuyama has announced a Lean proof of that part.

Written proof, with the main theorem proved in Lean from four published theorems; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25772161](https://doi.org/10.5281/zenodo.25772161)

## Abstract

We prove that a finitely generated group has an ET0L word problem if and only if it is virtually free, as Laura Ciobanu, Murray Elder and Michal Ferov conjectured. Thus by the work of David Muller, Paul Schupp and Martin Dunwoody, ET0L and context-free word problems occur in exactly the same groups. Using the two-path theorem of Georgakopoulos and Papasoglu we construct closed walks in the Cayley graph tracing large binary trees. An ET0L grammar for the word problem would give an order for erasing the tree edges. By varying later parallel rewrites while preserving the group values of short pieces, we bound how many vertices meet both erased and remaining edges. No uniform bound holds for tall trees. The theorem is proved in Lean from four published theorems.

This work has not yet been reviewed by experts. The proofs, the Lean formalization, the text and the reviews were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install Lean using [elan](https://github.com/leanprover/elan). A network connection is needed to download the pinned dependencies and their compiled files. After the download, allow a few minutes and about 7 GB of memory.

```sh
cd lean
lake exe cache get
lake build
```

The build checks the main theorem, `et0l_iff_virtuallyFree` in [Challenge.lean](lean/Challenge.lean). It takes four published theorems as hypotheses: a growth theorem of Hrushovski, the theorem of Georgakopoulos and Papasoglu on two separated paths, the automorphism-invariant part of Hamann’s statement of the nested cut theorem, and a characterization of virtually free groups by Araújo and Silva. These four are not proved here. The proof has two parts. Theorem 3.1 says that a group that admits certain closed walks around binary trees has no ET0L word problem. Proposition 2.2 says that the groups in question admit such walks, and only this part uses the four theorems. The build also checks, without them, that virtually free groups have ET0L word problems and that no group that contains the plane lattice ℤ² has one. [lean/README.md](lean/README.md) explains how the statements match.

Every theorem, proposition, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; some supporting results' wording was not separately compared.

Lean proves the following five conclusions by other means. The printed arguments themselves are not machine-checked.

- Section 4 uses Muller and Schupp and the inclusion of context-free languages in ET0L. Lean constructs a grammar for a free subgroup and tracks cosets with a finite automaton.
- Lemma C.3 cites Culik on inverse homomorphisms. Lean uses the direct construction for nonerasing maps.
- Appendix C bounds pieces of a lattice walk. Lean uses different intermediate estimates to obtain the bounds needed for erasure.
- The proof of Proposition E.2 uses real radii, contractions and subdivisions. Lean rounds radii, adds paths in rounds, assigns zero lengths to edges and works in a geodesic space.
- Appendix K starts with no families. Lean adds an initial set of families assigned to no port to avoid empty lists.

The [Lean guide](lean/README.md) gives the details.

## Credits

Laura Ciobanu, Murray Elder and Michal Ferov posed the conjecture in their work on ET0L languages in group theory. The result extends the theorem of David Muller and Paul Schupp on context-free word problems, which uses Martin Dunwoody's accessibility theorem. Alex Bishop, Murray Elder, Alex Evetts, Paul Gallot and Alex Levine treated the smaller class of EDT0L languages. Our proof for the plane lattice uses nested words similar to theirs. In December 2026 Takao Yuyama announced, with a Lean proof, that the word problem of this lattice is not even indexed, which covers that case. Reusing the tables of a derivation for a word with the same set of symbols is standard. Max Rabkin uses this in the proof of Ogden's lemma for ET0L languages. For words indexed by a tree, Yuyama exchanges the remaining EDT0L tables by matching exit states and outputs of length at most one. We add that the new derivation keeps prescribed values in the group, a short consequence of the definition. Yuyama's use of unions of intervals resembles our argument for the lattice.

The closed walks rest on a theorem of Agelos Georgakopoulos and Panos Papasoglu on two separated paths, on a growth theorem of Ehud Hrushovski as given by Emmanuel Breuillard, Ben Green and Terence Tao, on the nested cut theorem of Warren Dicks and Martin Dunwoody, strengthened to a canonical construction by Dunwoody and stated in this form by Matthias Hamann, and on a characterization of virtually free groups by V. Araújo and Pedro V. Silva. Yago Antolín gave an earlier version of the path criterion for vertices. The use of nested cuts goes back to the work of John Stallings and Martin Dunwoody on groups with more than one end. The formal part is written in Lean with Mathlib. [Further credits](checks/README.md) list related work.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamEt0lWord2026,
  author = {Graham, Peter},
  title = {{Groups with ET0L word problem are virtually free}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/et0l-word-v1/results/et0l-word}},
  doi          = {10.5281/zenodo.25772161}
}
```
