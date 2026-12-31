# Proof of a conjecture of Hare and Jankauskas on counting zeros of Newman polynomials

[![Checks](https://github.com/6/clank-lab/actions/workflows/newman-zeros.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/newman-zeros.yml)

A Newman polynomial is a sum of distinct powers of a variable, including the constant 1. How many of its zeros can lie inside the [unit disk](https://en.wikipedia.org/wiki/Unit_disk) if none lie on the boundary? Count repeated zeros with their multiplicities. In 2019 [Kevin G. Hare and Jonas Jankauskas](https://arxiv.org/abs/1910.13994v1) predicted exactly when the count can be two. For degrees at least 21, we prove that two is impossible when the degree leaves remainder 1, 7, 15, 21, 25 or 27 on division by 30. Reversing the coefficients rules out two fewer than the degree in the same cases. With their constructions this settles every count from two to two fewer than the degree.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25834826](https://doi.org/10.5281/zenodo.25834826)

## Abstract

For $n\ge21$ with residue $1,7,15,21,25$ or $27$ modulo $30$, no polynomial of degree $n$ with coefficients $0$ or $1$, constant term $1$ and no zero on the unit circle has exactly two zeros in the open unit disk, counted with multiplicity. Reversal also rules out exactly $n-2$ such zeros. Together with the constructions of Hare and Jankauskas, this proves their conjecture that these are the only exceptions among counts $2$ through $n-2$ for Newman polynomials of all degrees $n\ge21$ with no zero on the unit circle. We use the Schur–Cohn quadratic form to restrict both ends of the coefficient sequence to eventually periodic patterns. By inserting coordinates, we extend vectors that rule out early departures from these patterns to rule out arbitrarily late ones. Lean checks this reduction to finitely many tests, which two independent programs verify in exact arithmetic.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalizations, code and text across this series of AI-assisted mathematics papers were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

The build job described below ran the certificate driver for the paper. The public workflow runs the same two checkers in separate steps from `checks/`. The C++ step uses Make to run `./independent templates.txt certificate`. The Python step runs `python3 -I check.py templates.txt < certificate` and saves the counts.

The 2 passages headed "Connecting step" in the paper are short linking arguments. Each was read in review, before the last fixes, by an AI model from a different company than the one whose model wrote them, or by a separate AI session that had no part in writing them, not by machine proof. Every proposition of our own is proved in Lean and replayed by the Lean kernel, or checked by a program run in the build job, `python3 -I checks/certificates.py` (not covered by the kernel replay). The Lean proof of a statement can take a different route from the printed one. One supporting result's wording was not separately compared.

Allow a few minutes on Linux after the first download. Install Python, a C++ compiler (g++), GMP development headers and the Lean toolchain manager elan. See [requirements](checks/requirements.txt). From this folder run

```bash
python3 -I checks/certificates.py
cd lean
lake exe cache get
lake build
```

On Linux ARM the certificate checks took about 37 CPU seconds and Lean with cached dependencies about 75.

The first command generates the certificates. Two independent checkers verify both trees and all 22 insertion identities by exact arithmetic. Both must also reject a dependent set of columns and a missing branch. The final success message confirms both rejections.

[Lean](lean/Challenge.lean) checks the exclusion given three finite tests and the classification given those tests and Hare and Jankauskas's Theorems 2.1 and 2.3. Two connections are made by reading the statements and code. In [Cases.lean](lean/Cases.lean), the first tree supplies `short` and `initial`, and the insertion identities and second tree supply `cases`. In [Endpoint.lean](lean/Endpoint.lean), the two fields of `Cited` restate the published existence theorems. Lean proves neither the correspondence with the programs nor those published theorems.

## Credits

Kevin G. Hare and Jonas Jankauskas posed Conjecture 2.5 in their [paper on Newman and Littlewood polynomials](https://doi.org/10.1090/mcom/3570). They gave constructions for all the positive cases needed here and determined which counts from two to two fewer than the degree occur through degree 35. Their list of exceptional pairs suggested the rule for all higher degrees.

The proof uses the Schur–Cohn form to test a pair of coefficient strings before they meet. An insertion of coordinates explains why finitely many tests suffice. OpenAI models developed the proof, code and text. Google models independently checked the work.

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamNewmanZeros2026,
  author = {Graham, Peter},
  title = {{Proof of a conjecture of Hare and Jankauskas on counting zeros of Newman polynomials}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/newman-zeros-v1/results/newman-zeros}},
  doi          = {10.5281/zenodo.25834826}
}
```
