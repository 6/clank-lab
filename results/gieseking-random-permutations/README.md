# Gieseking's 3-manifold group: uniform random permutation representations do not converge to the regular representation

[![Checks](https://github.com/6/clank-lab/actions/workflows/gieseking-random-permutations.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/gieseking-random-permutations.yml)

The [Gieseking manifold](https://en.wikipedia.org/wiki/Gieseking_manifold) is a non-orientable finite-volume hyperbolic 3-manifold formed by gluing the faces of a single regular ideal tetrahedron, with fundamental group $G = \langle a, b \mid a^2 b^2 = b a \rangle$. In a 2025 survey on strong convergence, Ramon van Handel recorded as open whether sampling uniformly from the pairs of $n \times n$ permutation matrices satisfying $U_1^2 U_2^2 = U_2 U_1$ gives a strongly convergent model for the left regular representation. We answer this in the negative. Fixed norm and trace gaps appear with probability tending to 1 on the complement of the constants, so neither strong nor weak convergence holds. A ten-block cover produces more homomorphisms than approximately free actions can account for, by a counting argument following Dykema, Kerr and Pichot. Both gaps persist for uniform transitive actions along degrees divisible by 10. The sparse factor-of-i.i.d. graph on $G$ used in the proof, built from a Gaussian field on hyperbolic 3-space, also bounds the Bernoulli shift cost of $G$ strictly below 1.09. Gaboriau's results give cost 1 as an infimum over free actions. Whether the Bernoulli shift cost equals 1, and whether $G$ has fixed price 1, remain open. [van Handel's survey](https://arxiv.org/abs/2507.00346)

Written proof, with one conditional step of the norm-gap proof checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25329625](https://doi.org/10.5281/zenodo.25329625)

## Abstract

We show that uniform random permutation representations of the Gieseking hyperbolic 3-manifold group $G = \langle a, b \mid a^2 b^2 = ba \rangle$ fail to converge strongly, and even weakly, to the left regular representation, answering in the negative a question recorded as open by van Handel. Fixed group-algebra elements exhibit a strict spectral-norm gap and a positive normalized-trace gap on the complement of the constants with probability tending to 1, and both gaps persist for uniform transitive actions along degrees divisible by 10. Following the counting principle of Dykema, Kerr, and Pichot, we compare an explicit ten-block voltage lower bound on $`|\mathrm{Hom}(G, S_n)|`$ against an upper bound on approximately free actions derived from a sparse connected factor-of-i.i.d. graph on $G$, built from a Gaussian field on hyperbolic 3-space. This graph bounds the Bernoulli shift cost of $G$ strictly below 1.09. Lean checks only one conditional step, from three encoded bounds to an integer-vector form of the strong-convergence norm gap. The paper proves the bounds, the passage between integer-vector and operator-norm statements, the weak-convergence and transitive statements, and the Bernoulli cost remark.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install [Lean through elan](https://lean-lang.org/install/). From this result's directory, build the conditional Lean reduction:

```sh
cd lean
lake build
```

This checks only the conditional implication `Gieseking.main_of_inputs : Inputs -> Claim` in `Reduction.lean` from Lean encodings of three bounds (`voltage`, `morseEncoding` and `pingPong`) to an integer-vector form of the strong-convergence norm gap (with repeated words allowed in the group-algebra sum). The paper proves the three bounds, the passage between the integer-vector and operator-norm statements, the weak-convergence trace gap, the transitive statement along degrees divisible by 10 and the Bernoulli cost remark. No computer search or numerical pilot is a premise of the proof. The build takes a few seconds once the Lean toolchain is installed.

## Credits

Ramon van Handel recorded the strong-convergence question for the Gieseking group as open in Section 6.1 of a 2025 survey, contrasting it with the positive strong-convergence theorem of Michael Magee, Doron Puder, and Ramon van Handel for closed orientable hyperbolic surface groups. Our upper bound on approximately free homomorphisms implements the counting principle of Ken Dykema, David Kerr, and Mikaël Pichot relating sofic dimension to cost and Bernoulli actions. [van Handel, 2025](https://arxiv.org/abs/2507.00346) · [Magee, Puder, and van Handel, 2025](https://arxiv.org/abs/2504.08988) · [Dykema, Kerr, and Pichot, 2011](https://arxiv.org/abs/1102.2556) · [Dykema, Kerr, and Pichot, 2014](https://doi.org/10.1090/S0002-9947-2013-05987-9)

Damien Gaboriau's theory of cost frames the comparison with normal subgroups and cyclic covers, explaining why the rank-two free fiber gives no fixed-price-one shortcut. Wilhelm Magnus and John Milnor provide the ideal-tetrahedron description and volume bound for the Gieseking manifold; B. H. Neumann's coset covering lemma appears in the ping-pong step; Mikołaj Frączyk, Antoine Poulin and Konrad Wróbel, and Miklós Abért and Sam Mellick provide context on the open fixed-price and Bernoulli cost problems. [Gaboriau, 2000](https://doi.org/10.1007/s002229900019) · [Frączyk, 2025](https://arxiv.org/abs/2512.09301) · [Poulin and Wróbel, 2026](https://arxiv.org/abs/2606.23506) · [Abért and Mellick, 2022](https://arxiv.org/abs/2102.07710)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamGiesekingRandomPermutations2026,
  author = {Graham, Peter},
  title = {{Gieseking's 3-manifold group: uniform random permutation representations do not converge to the regular representation}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/gieseking-random-permutations-v1/results/gieseking-random-permutations}},
  doi          = {10.5281/zenodo.25329625}
}
```
