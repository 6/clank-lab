# A counterexample to a conjecture of Madlener and Otto

[![Checks](https://github.com/6/clank-lab/actions/workflows/plain-group-conjecture.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/plain-group-conjecture.yml)

A [string-rewriting system](https://en.wikipedia.org/wiki/Semi-Thue_system) replaces pieces of a word by other pieces according to a fixed list of rules. If every rule shortens the word and the order of the replacements never affects the final result, the rules give a fast way to compute in the group they describe. Klaus Madlener and Friedrich Otto conjectured in [1987](https://doi.org/10.1007/3-540-17220-3_12) that every such group is built from finitely many finite groups and a free group by [free products](https://en.wikipedia.org/wiki/Free_product), which combine groups without adding relations between them. We give twelve rules on five letters whose group is not built in this way. The example builds on André Carvalho's [October 2026 preprint](https://arxiv.org/abs/2610.04491), which found a group with generators in which every element has a unique shortest word, except one element that has two. Two of our five letters have no inverse among the letters, and we do not settle the conjecture when every letter must have one. Carvalho proved that the group in the preprint is not built in this way either. We show that this group refutes a [version of the conjecture](https://arxiv.org/abs/0906.2223) recorded by Volker Diekert, Andrew Duncan and Alexei Miasnikov, in which each rule need only lower a weighted length.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25580433](https://doi.org/10.5281/zenodo.25580433)

Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements; some supporting lemmas' wording, and claims in the text that rest only on them, were not separately compared.

## Abstract

A group is plain if it is a free product of finitely many finite groups and a free group of finite rank. We give a finite confluent length-reducing string-rewriting system, with twelve rules on five letters, that presents a group that is not plain. This disproves a conjecture of Madlener and Otto that such systems present exactly the plain groups; we do not settle it for alphabets closed under inverses. Our group is the free product of an infinite cyclic group and $`H=C_4*_{C_2}S_3`$, the amalgam of a cyclic group of order four and the symmetric group on three points over a subgroup of order two. The construction starts from work of Carvalho, who proved that $`H`$ is not plain and described its shortest words for one set of generators. We also show that $`H`$ itself refutes a version of the conjecture, recorded by Diekert, Duncan and Miasnikov, in which the rules need only lower a weighted length, and both counterexamples are checked in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

Install Lean with [elan](https://github.com/leanprover/elan). The commands download a prebuilt Mathlib and then check the proof, which takes about a minute after the download.

```sh
cd lean
lake exe cache get
lake build
```

[Challenge.lean](lean/Challenge.lean) contains the definitions and statements for the twelve rules and the conjecture. [Main.lean](lean/Main.lean) proves the statement about the rules and that the conjecture is false, and also states and proves that two of the five letters, x and y, have no inverse among the letters. [Amalgam.lean](lean/Amalgam.lean) states and proves the result on Carvalho's group. Lean also proves the supporting lemmas: that both lists of rules are confluent, that they present the two groups, and what an involution forces in a free product. The [Lean notes](lean/README.md) say where each part is proved.

## Credits

Klaus Madlener and Friedrich Otto posed the conjecture, and Volker Diekert, Andrew Duncan and Alexei Miasnikov recorded the weight-reducing version. The example starts from André Carvalho's work. Carvalho proved that the amalgam of a cyclic group of order four and the symmetric group on three points is not plain, and that in suitable generators only one element has two shortest words. Carvalho also noted that a finite confluent length-reducing system for that group would disprove the conjecture. We do not find one: we add a free generator and split one of Carvalho's generators into two letters, which gives a system for a larger group. With suitable weights, Carvalho's group is also the counterexample to the weight-reducing version.

The case of rules that replace at most two letters by at most one was already a theorem of Jürgen Avenhaus, Klaus Madlener and Friedrich Otto. Andy Eisenberg and Adam Piggott later proved the case of right sides of at most one letter, which Robert Gilman had conjectured in 1984. Murray Elder and Adam Piggott proved the conjecture for alphabets closed under inverses and left sides of at most three letters. Joshua Abraham, Murray Elder, Adam Piggott and Kane Townsend also pass to free products, by subdividing every edge of a Cayley graph. The formal proof uses Lean 4 and its library Mathlib.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamPlainGroupConjecture2026,
  author = {Graham, Peter},
  title = {{A counterexample to a conjecture of Madlener and Otto}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/plain-group-conjecture-v1/results/plain-group-conjecture}},
  doi          = {10.5281/zenodo.25580433}
}
```
