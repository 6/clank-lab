# Answers to Kopotun, Leviatan, Prymak and Shevchuk on shape-preserving polynomial approximation

[![Checks](https://github.com/6/clank-lab/actions/workflows/shape-preserving-approximation.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/shape-preserving-approximation.yml)

Suppose a curve never falls. How closely can a [polynomial](https://en.wikipedia.org/wiki/Polynomial) of a given degree follow it if the polynomial must also never fall? Usually, a good fit to the slope gives an even better fit to the curve. In 2011 [Kopotun, Leviatan, Prymak and Shevchuk](https://arxiv.org/pdf/1109.0968#page=30) asked whether this rule for derivatives survives a shape constraint, and whether one curve can violate it by arbitrarily large factors. For the slope comparison, earlier examples allowed the curve to change with the degree. We show that one smooth curve suffices, even when we test every higher derivative. This works for nondecreasing curves, for [convex curves](https://en.wikipedia.org/wiki/Convex_function) and for curves with convex slope, with a separate example for each shape.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25755729](https://doi.org/10.5281/zenodo.25755729)

Every theorem, proposition and lemma of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. In review, before the last fixes, an independent AI reader compared the main results' wording with their Lean statements; some supporting results' wording was not separately compared.

[The geometric proofs](lean/SurveyShape.lean) use the survey’s shape classes for both the function and its polynomial approximants. Lean [derives the upper bound and the negative answers to Problems 6 and 8](lean/Consequences.lean) from two published estimates in the survey, (9) and the classical derivative estimate in Section 10. Lean takes these estimates as hypotheses. Theorems 1–3, Lemmas 4–6 and the positive case of Problem 8 use neither.

## Abstract

In a 2011 survey, Kopotun, Leviatan, Prymak and Shevchuk asked whether the classical bound $E_n(f)\le c_r n^{-r}E_{n-r}(f^{(r)})$ for polynomial approximation survives a shape constraint and whether one function can violate it by arbitrarily large factors.
The constrained bound fails, and one function suffices (Open Problems 7 and 9).
For each $q\ge1$ we find a single smooth $f$ with $f^{(q)}\ge0$ for which the constrained error exceeds this bound by the optimal factor of order $n^q$ along one sequence of degrees $n$ for every fixed derivative order $r\ge q$.
On an interval where $f^{(q)}$ vanishes, a polynomial of degree below $n$ can have a derivative of order $q$ close to a small multiple of a Chebyshev polynomial of degree above $n$.
This oscillation changes sign, and requiring a nonnegative derivative of order $q$ prevents an equally accurate fit.
Lean checks the lower bound and both answers using the survey’s geometric definitions.

This work has not yet been reviewed by experts. The proofs, Lean formalization, review and text were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run these commands from this folder.

```sh
cd lean
lake exe cache get
lake build
```

Allow several minutes for the build after downloading the dependencies. [The proof guide](lean/README.md) maps the construction to the files.

## Credits

Kopotun, Leviatan, Prymak and Shevchuk posed both questions in their [survey](https://arxiv.org/abs/1109.0968). [Lorentz and Zeller](https://doi.org/10.1016/0021-9045%2869%2990022-7) already gave one function with an unbounded ratio when the denominator measures the best fit to the function itself. For the derivative comparison, [Leviatan and Shevchuk](https://zbmath.org/898124) gave examples depending on the degree when the derivative and shape orders coincide. [Shevchuk](https://doi.org/10.1006/jath.1996.0068) treated the first derivative in the monotone case. For orders four and above, Konovalov and Leviatan already ruled out a uniform bound. [Bondarenko and Prymak](https://www.mathnet.ru/eng/mzm150) gave fixed functions in that range.

We use a local oscillatory integral to test positivity and the Baire category theorem to keep the function fixed. The formalization uses [Lean](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamShapePreservingApproximation2026,
  author = {Graham, Peter},
  title = {{Answers to Kopotun, Leviatan, Prymak and Shevchuk on shape-preserving polynomial approximation}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/shape-preserving-approximation-v1/results/shape-preserving-approximation}},
  doi          = {10.5281/zenodo.25755729}
}
```
