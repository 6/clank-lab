# Embedding algebras in strongly clean rings

[![Checks](https://github.com/6/clank-lab/actions/workflows/strongly-clean-embedding.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/strongly-clean-embedding.yml)

A [ring](https://en.wikipedia.org/wiki/Ring_(mathematics)) is strongly clean when each of its elements is the sum of an [idempotent](https://en.wikipedia.org/wiki/Idempotent_(ring_theory)) and a [unit](https://en.wikipedia.org/wiki/Unit_(ring_theory)) that commute with each other. George Bergman asked whether any chosen element of an algebra over a field becomes such a sum in some larger algebra. The answer is yes, and one larger algebra works for all elements at once, including the new ones. Bergman had noted that this would follow from a positive answer to that question, and had considered the dual space used in the proof. The key step is that the transpose of any linear map from a space to itself is strongly clean on the dual space. We claim no novelty for it; see the work on pure-injective modules, which Burgess and Raphael used to embed every ring in a clean ring. The paper gives a direct proof. As a consequence, a strongly clean ring can contain elements with $xy=1$ and $yx\ne1$, and it can fail to have stable range one. This answers two questions W. K. Nicholson asked in 1999.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25544645](https://doi.org/10.5281/zenodo.25544645)

FULL: Every step of our own is proved in Lean and replayed by the Lean kernel. The supporting lemmas' wording, and remarks in the text that rest only on them, were not separately compared. No independent AI reader checked the wording of Theorem 1, the wording of Corollary 3, the wording of Corollary 4 or the list of claims; the owner accepted this.

This means that every numbered statement in the paper is proved in Lean. The remarks about earlier work are not, and no proof uses them.

## Abstract

Every associative unital algebra over a field embeds as a unital algebra in a strongly clean algebra over the same field. Bergman asked whether a prescribed element can be made strongly clean in an extension, and observed that a positive answer would give this embedding; we show that the answer is positive. The key step is that the transpose of every linear endomorphism is strongly clean on the full algebraic dual, and we give a direct proof. We claim no novelty for this step; see the work on pure-injective modules, which Burgess and Raphael used to embed every ring in a clean ring. As a consequence, there is a strongly clean ring that is not directly finite and does not have stable range one, which answers two questions of Nicholson negatively. The theorem and both corollaries are checked in Lean.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command downloads Lean and the compiled Mathlib library, which takes a few minutes. The first build can take a few minutes more. [Challenge.lean](lean/Challenge.lean) states each result, and the [Lean notes](lean/README.md) match them to the paper.

## Credits

George M. Bergman posed the question in [Strongly clean ring elements that are one-sided inverses](https://doi.org/10.1142/S0218196726410079). That paper gives a pair of strongly clean elements with $xy=1$ and $yx\ne1$, observes that a positive answer would embed every algebra over a field in a strongly clean one, explains how this would settle Nicholson's question on direct finiteness, and considers passing to the dual. The proof here follows that outline. The closest earlier result we know of is due to W. D. Burgess and R. Raphael, [On embedding rings in clean rings](https://doi.org/10.1080/00927872.2011.607873), who embed every ring in a clean ring by right multiplication on a pure-injective abelian group. Here the idempotent and unit commute, for algebras over a field. We claim no novelty for the key step: see the survey of Birge Huisgen-Zimmermann, [Purity, algebraic compactness, direct sum decompositions, and representation type](https://arxiv.org/abs/1407.2360), and the theorem that endomorphism rings of pure-injective modules are clean, which Burgess and Raphael credit to Camillo, Khurana, Lam, Nicholson and Zhou, [Continuous modules are clean](https://doi.org/10.1016/j.jalgebra.2006.06.032).

W. K. Nicholson asked both questions about strongly clean rings in [Strongly clean rings and Fitting's lemma](https://doi.org/10.1080/00927879908826649). That paper also gives the splitting criterion used in the last step of the key proposition. Victor Camillo, Thomas Dorsey and Pace Nielsen, [Dedekind-finite strongly clean rings](https://doi.org/10.1080/00927872.2012.746976), proved direct finiteness for endomorphism rings of quasi-continuous modules. The formal proof uses Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamStronglyCleanEmbedding2026,
  author = {Graham, Peter},
  title = {{Embedding algebras in strongly clean rings}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/strongly-clean-embedding-v1/results/strongly-clean-embedding}},
  doi          = {10.5281/zenodo.25544645}
}
```
