# Ahlfors regular spaces with regular maps to the real line admit bi-Lipschitz embeddings into Euclidean space

[![Checks](https://github.com/6/clank-lab/actions/workflows/heinonen-semmes-line.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/heinonen-semmes-line.yml)

Imagine folding a [metric space](https://en.wikipedia.org/wiki/Metric_space) into a line. Nearby points stay nearby, and the points landing in any interval fit in a fixed number of balls of comparable size. Can extra coordinates separate the points while keeping every distance within a fixed factor of its original value? In 1997 Juha Heinonen and Stephen Semmes asked the same question for maps into any Euclidean space, for spaces in which ball volumes grow like a fixed positive power of the radius. Guy C. David and Sylvester Eriksson-Bique showed that folding into a plane or higher dimensions gives no such guarantee. We prove that for these spaces a regular map to the line always suffices for a [bi-Lipschitz embedding](https://en.wikipedia.org/wiki/Lipschitz_continuity#Bi-Lipschitz_functions) into some Euclidean space, even when the map misses part of the line. The theorem with the supremum norm in place of the Euclidean norm is checked in Lean, while the norm conversion and the match to the Heinonen–Semmes and David–Semmes definitions are proved on paper.

Written proof, with the supremum-norm theorem checked in Lean; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25322754](https://doi.org/10.5281/zenodo.25322754)

## Abstract

Every Ahlfors $Q$-regular metric space ($Q > 0$) admitting a David–Semmes regular map into the real line embeds bi-Lipschitzly into some Euclidean space $\mathbb{R}^N$. This settles affirmatively the case of maps into the real line ($d = 1$) of Question 8 of Juha Heinonen and Stephen Semmes, complementing the negative answer for target dimensions $d \ge 2$ by Guy C. David and Sylvester Eriksson-Bique. The cases $Q \ne 1$ follow from short arguments (classical under the usual convention that metric balls have finite measure); the main case is $Q = 1$, where remote-ball mass transitions and balanced subtree jumps give, on every finite sample, a number of coordinates bounded independently of the sample, and compactness gives a global embedding. The theorem with the supremum norm in place of the Euclidean norm is formalized in Lean; the norm conversion and the match to the Heinonen–Semmes and David–Semmes definitions are on paper.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code, text and mathematical reviews were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

Install [elan](https://github.com/leanprover/elan) and Git. Allow several minutes for the first download and build. From this folder run

```sh
cd lean
lake exe cache get
lake build
```

[Challenge.lean](lean/Challenge.lean) states the supremum-norm theorem directly in terms of balls, measures and distances, checks the proof and its axioms, and checks that the identity map on the real line is regular. Lean uses the maximum coordinate distance. The paper gives the elementary comparison with Euclidean distance and the match to the Heinonen–Semmes and David–Semmes definitions.

See the [verification instructions](lean/README.md) for the tool versions and an optional independent kernel check.

## Credits

Juha Heinonen and Stephen Semmes posed [Question 8](https://doi.org/10.1090/S1088-4173-97-00012-X) in 1997, using the notion of regular mapping developed by Guy David and Stephen Semmes. Guy C. David and Sylvester Eriksson-Bique gave the [counterexample using Sergei Merenkov's slit carpet](https://arxiv.org/abs/1909.03273) in target dimensions at least two. Sylvester Eriksson-Bique and Niilo Joutsenlahti later [quantified](https://arxiv.org/abs/2605.27026) this for the slit carpet. Guy C. David, Pekka Pankka and Jeremy T. Tyson [recorded](https://arxiv.org/abs/2510.19179) that the real-line case remained open.

Results of [Guy C. David](https://arxiv.org/abs/1908.04421) (regular maps are Lipschitz light) and of [Jeff Cheeger and Bruce Kleiner](https://arxiv.org/abs/1110.2406) (Lipschitz dimension at most one gives an embedding into $L^1$) already embed these spaces bi-Lipschitzly into $L^1$; Euclidean space needs more. For growth exponent one we construct finitely many real coordinates by projecting mass from separated balls and balancing signs on trees. For other exponents, under the usual finite-ball-measure convention, the cases follow from work of David and Semmes and, below one, of Luukkainen and Movahedi-Lankarani, as discussed by [Honeycutt, Vellis and Zimmerman](https://arxiv.org/abs/2307.06931). See [further credits](checks/README.md#further-credits).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamHeinonenSemmesLine2026,
  author = {Graham, Peter},
  title = {{Ahlfors regular spaces with regular maps to the real line admit bi-Lipschitz embeddings into Euclidean space}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/heinonen-semmes-line-v1/results/heinonen-semmes-line}},
  doi          = {10.5281/zenodo.25322754}
}
```
