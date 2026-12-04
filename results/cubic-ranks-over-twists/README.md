# Elliptic curves with rank zero and rank one over positive proportions of cubic fields

[![Checks](https://github.com/6/clank-lab/actions/workflows/cubic-ranks-over-twists.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/cubic-ranks-over-twists.yml)

An [elliptic curve](https://mathworld.wolfram.com/EllipticCurve.html) can acquire new independent points when its coordinates are allowed to lie in a larger number field. For a positive lower proportion of negative quadratic discriminants, we give a twist of the same curve with two outcomes. Among non-Galois cubic fields of negative discriminant ordered by absolute discriminant, a positive lower proportion give rank zero and a separate positive lower proportion give rank one. The analytic ranks agree in both cases. The proportions may depend on the twist.

The family theorem rests on named published theorems. Lean checks the integer identities for the divided period. Two programs independently compute the multiplicities used to calibrate it.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24833280](https://doi.org/10.5281/zenodo.24833280)

## Abstract

For a positive proportion of negative fundamental discriminants *d*, the quadratic twist by *d* of the elliptic curve 19a3 has rank zero over a positive proportion of non-Galois cubic fields of negative discriminant and rank one over another. Both analytic and algebraic ranks take these values. The proportions have positive lower limits when ordered by absolute discriminant. The full 3-Selmer group vanishes in the rank-zero family. This is a cubic analogue of Goldfeld's rank question.

Bhargava, Klagsbrun, Lemke Oliver and Shnidman average isogeny Selmer groups. The Eisenstein-prime results of Castella, Grossi, Lee and Skinner and of Castella, Grossi and Skinner give central values with specified 3-adic valuation. Cai, Shu and Tian's Waldspurger and Gross–Zagier formulas relate values and derivatives to periods and points. We determine a period modulo three by counting reductions of elliptic curves with complex multiplication. For rank one, Kriz and Li's Heegner logarithm congruence gives a point whose trace is indivisible by three. Two programs check the count. Lean checks the arithmetic passing from quadratic to cubic characters.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this folder, with Python, pip and Lean installed, run the following. With the dependencies installed, both checks take a few seconds.

```
python3 -m pip install -r checks/requirements.txt
python3 checks/check.py
(cd lean && lake build)
```

The two programs use modular and class polynomials and elimination on the modular curve. Each independently recovers the same three multiplicities. [Arithmetic checks](checks/README.md) · [Lean statements](lean/README.md)

## Credits

Bhargava, Klagsbrun, Lemke Oliver and Shnidman computed average isogeny Selmer sizes in quadratic twist families. Their result selects the central values used on the rank-zero side of the argument. Cai, Shu and Tian supplied the explicit period formula that compares those values with a signed sum. A calculation of two quartic factors fixes the normalization at one conductor. [Selmer averages](https://arxiv.org/abs/1709.09790) · [Period formula](https://doi.org/10.2140/ant.2014.8.2523)

Kriz and Li related the logarithm of a Heegner point to quadratic class numbers. Their congruence gives an indivisible trace for the rank-one construction. Bertolini and Darmon’s descent then bounds the dimension of the cubic character component. The cubic discriminant formula and the count of cubic fields convert the two constructions into lower proportions. [Heegner congruence](https://doi.org/10.1017/fms.2019.9) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCubicRanksOverTwists2026,
  author       = {Graham, Peter},
  title        = {{Elliptic curves with rank zero and rank one over positive proportions of cubic fields}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/cubic-ranks-over-twists-v1/results/cubic-ranks-over-twists}},
  doi          = {10.5281/zenodo.24833280}
}
```
