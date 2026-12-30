# A counterexample to the crossing-swap conjecture of Cimasoni, Ferretti, Harper, Kohli and Tahar

[![Checks](https://github.com/6/clank-lab/actions/workflows/alexander-swap.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/alexander-swap.yml)

Follow an [alternating knot](https://en.wikipedia.org/wiki/Alternating_knot) and you pass over, then under, then over again. Fox conjectured that the sizes of the coefficients of its [Alexander polynomial](https://en.wikipedia.org/wiki/Alexander_polynomial) rise to a flat or pointed top and fall again. In 2026 [Cimasoni, Ferretti, Harper, Kohli and Tahar](https://arxiv.org/abs/2612.39215v1) conjectured that one can build this shape by subtracting the polynomial of a simpler link obtained by swapping neighboring groups of crossings. In the 17-crossing knot below, every allowed swap on every diagram of minimum complexity gives a dip in the middle, refuting their single-swap Conjecture 3.10. Both the broader reading of Conjecture 1.5 and Fox's conjecture stay open.

![Four strands with three red middle crossings separating blocks of two, two and three crossings on each outer pair](braid.svg)

Read from left to right and connect each right end back to the left end at the same height without adding crossings. Either group in a bracket can move past the preceding or following red crossing, counting cyclically. The twelve choices give just three different lists of coefficients.

Written proof, with Lean and Python checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25792466](https://doi.org/10.5281/zenodo.25792466)

## Abstract

Cimasoni, Ferretti, Harper, Kohli and Tahar conjecture that every alternating link of positive complexity admits a crossing swap (their Figure 11) with a trapezoidal Alexander difference.
We give a 17-crossing alternating knot for which every such exchange on every diagram of minimum complexity fails.
The difference of the absolute Alexander coefficient sequences has the required span but drops by one at the center.
This refutes their single-swap Conjecture 3.10. We leave open Fox's 1962 conjecture and the broader reading of Conjecture 1.5 allowing any alternating $L'$ of smaller complexity with the same Alexander span, extremal coefficients and signature.
Theorem 1 and all supporting lemmas are proved in Lean 4 from combinatorial signed-rotation-system diagrams, taking five cited topological facts (diagram isotopy invariance, Menasco's primeness criterion, the flyping theorem, Bankwitz's unknot theorem, and Morton's closed-braid formula) as explicit hypotheses; an independent Python script checks the coefficients by counting directed trees.

This work has not yet been reviewed by experts.
The proof, Lean formalization, computations, review and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://lean-lang.org/install/) and Python installed, run from this directory.

```sh
(cd lean && lake build)
python3 checks/check.py
```

Allow about two minutes with the toolchain installed. Lean formalizes connected oriented alternating diagrams on the sphere as 4-regular signed rotation systems and proves Theorem 1 and every supporting lemma in [Challenge.lean](lean/Challenge.lean) without added axioms, taking five cited topological theorems as explicit hypotheses (diagram isotopy invariance and Alexander polynomial normalization, Menasco's primeness criterion, the Menasco–Thistlethwaite flyping theorem, Bankwitz's alternating unknot theorem, and Morton's closed-braid formula). The [Lean guide](lean/README.md) lists each declaration and hypothesis. Python counts directed trees independently and compares the coefficients with the paper.

Every theorem, proposition and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main result's wording with its Lean statement; some supporting lemmas' wording was not separately compared. 4 Lean statements are too long to print with our definitions written out in full, so that form of each is left out of the check's output: Challenge.main, Challenge.reduced_unique, Challenge.curl_step and Challenge.swaps_and_morton. The Lean files state each with the definitions by name.

## Credits

David Cimasoni, Livio Ferretti, Matthew Harper, Ben-Michael Kohli and Guillaume Tahar stated the conjecture in Section 3.2 of their preprint. They proved the proposed induction step for sums of length at most two and showed how a choice can fail even when another succeeds. Their description of a swap and their complexity measure are the starting points here.

The proof uses William Menasco's criterion for prime alternating diagrams and the flyping theorem of Menasco and Morwen Thistlethwaite, following Thomas Kindred's treatment. Carl Bankwitz's theorem on alternating diagrams of the unknot supplies the removable curls. The polynomial calculation uses Hugh Morton's closed-braid formula, and basic diagram isotopy and Alexander normalization follow W. B. R. Lickorish's textbook. See [further credits and related work](checks/README.md#further-credits) for the independent count and related six-run calculations.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamAlexanderSwap2026,
  author = {Graham, Peter},
  title = {{A counterexample to the crossing-swap conjecture of Cimasoni, Ferretti, Harper, Kohli and Tahar}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/alexander-swap-v1/results/alexander-swap}},
  doi          = {10.5281/zenodo.25792466}
}
```
