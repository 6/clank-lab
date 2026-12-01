# Arbitrarily many independent order-25 classes in Tate–Shafarevich groups of elliptic curves over the rationals

[![Checks](https://github.com/6/clank-lab/actions/workflows/order-25-twists.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/order-25-twists.yml)

An equation associated with an [elliptic curve](https://en.wikipedia.org/wiki/Elliptic_curve) can have solutions in every completion of the rationals yet have no rational solution. The Tate–Shafarevich group records such failures. Kloosterman and Schaefer proved in 2003 that a larger group, the Selmer group, can have any prescribed number of independent classes of order 25. We prove that these failures can occur with arbitrary multiplicity in the Tate–Shafarevich group itself. For any desired proportion below one, one can choose infinitely many different base curves so that at least that proportion, in lower density, of each curve’s quadratic twists have the prescribed multiplicity and rank at most one.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24702551](https://doi.org/10.5281/zenodo.24702551)

## Abstract

For every integer $m\ge1$ and $0<\varepsilon<1$, we construct infinitely many elliptic curves over the rationals with distinct $j$-invariants. For each fixed curve, its quadratic twist by $d$ has rank at most one and its Tate–Shafarevich group contains $(\mathbb{Z}/25\mathbb{Z})^m$ on a set of lower density at least $1-\varepsilon$ among signed squarefree integers ordered by absolute value. The subgroup occurs with rank zero and finite 2-primary Tate–Shafarevich group on a set of lower density at least $1/2-\varepsilon$, and with finite full Tate–Shafarevich group on infinitely many analytic-rank-zero twists. Kloosterman and Schaefer obtained arbitrary multiplicity in Selmer groups, where classes can come from rational points. Fisher's example yields two independent order-25 classes in the Tate–Shafarevich group over the rationals. Here their number is unbounded. Two successive degree-five isogenies give a lower bound in terms of split multiplicative primes and rank. Smith's distribution of Selmer coranks bounds the rank for most twists.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code, text and mathematical reviews were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Python 3 and [elan](https://github.com/leanprover/elan) installed, run the following commands from this result’s directory.

```sh
python3 checks/check_models.py --self-test
cd lean
lake exe cache get $(awk '/^import Mathlib/{print $2}' *.lean | sort -u)
lake build
```

The polynomial checks take under a second. Allow several minutes for the first dependency download and build. Lean verifies the loss bound from comparing two local Selmer conditions and the exact kernel on passing to a quotient. The [formal statements](lean/Challenge.lean) check the hypotheses and axioms. The arithmetic identifications, density estimates and nonvanishing theorems enter through the written proof.

## Credits

Kloosterman and Schaefer proved the Selmer multiplicity theorem in 2003. Fisher proved unbounded five-torsion over the rationals in 2001. His 2003 Example 6 states that the Tate–Shafarevich group “contains an element of order 25”. Its finite group and pairing data imply two independent classes. Matsuno treated further prime orders over the rationals and unbounded 25-rank over a fixed degree-25 field. Bhargava, Klagsbrun, Lemke Oliver and Shnidman’s Theorem 1.3 is the large-density precedent for three-torsion. [Kloosterman–Schaefer](https://doi.org/10.1016/S0022-314X(02)00054-9) · [Fisher 2001](https://doi.org/10.1007/s100970100030) · [Fisher, Example 6](https://www.dpmms.cam.ac.uk/~taf1000/papers/ctp.pdf) · [Bhargava and collaborators](https://arxiv.org/abs/1904.00116v1)

The new conclusion is arbitrary order-25 multiplicity in the Tate–Shafarevich group over the rationals with the stated twist frequencies. Maier supplies the isogeny family and Smith’s two papers the Selmer corank distribution. Two unrefereed October 2026 manuscripts in the OpenAI catalog claim a Selmer converse and analytic-rank densities. The proof here uses classical nonvanishing and finiteness theorems. OpenAI models wrote the proofs, Lean and Python code, and text under the author’s direction. Anthropic models reviewed the mathematics. [Maier](https://arxiv.org/abs/math/0611041v4) · [Smith I](https://doi.org/10.1090/jams/1062) · [Smith II](https://doi.org/10.1090/jams/1063) · [Catalog items 002 and 006](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/CONTENTS.md) · [Further credits](checks/README.md)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamOrder25Twists2026,
  author       = {Graham, Peter},
  title        = {{Arbitrarily many independent order-25 classes in Tate--Shafarevich groups of elliptic curves over the rationals}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/order-25-twists-v1/results/order-25-twists}},
  doi          = {10.5281/zenodo.24702551}
}
```
