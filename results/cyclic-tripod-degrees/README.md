# No polynomial bound for the phylogenetic complexity of cyclic groups

[![Checks](https://github.com/6/clank-lab/actions/workflows/cyclic-tripod-degrees.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/cyclic-tripod-degrees.yml)

Think of three leaves of a tree labeled by numbers on a clock. A row of three labels is allowed if they add to zero on the clock. Two tables of rows give an equation when each label occurs equally often at each leaf in both tables. In 2012 Mateusz Michałek asked whether a polynomial in the number of labels could bound the degrees of the equations needed to describe this model. Grisha Pochuev showed that 17 labels can require degree 18. We construct an infinite sequence for which the necessary degree grows at least exponentially in the square root of the number of labels. The obstruction persists with more leaves and when the equations need only cut out the right set of points. [Cyclic groups](https://mathworld.wolfram.com/CyclicGroup.html) · [Michałek’s question](https://arxiv.org/pdf/1207.0930v2#page=20) · [Pochuev’s counterexample](https://github.com/Grisha-Pochuev/phylogenetic-complexity-z17-counterexample/blob/f58a75d4ca1c0b582e6f655fbe9aaeac7b4b4d5b/paper/phylogenetic_Z17_counterexample_EN.tex)

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24784366](https://doi.org/10.5281/zenodo.24784366)

## Abstract

We study the toric ideals of group-based phylogenetic models on a three-leaf star. For the cyclic group of order 17, Pochuev found a degree-18 binomial required up to scalar in every binomial generating set, disproving the group-order bound of Sturmfels and Sullivant. His example extends to more leaves and to equations defining the whole variety. We disprove Michałek’s polynomial-bound conjecture with an infinite family. For $k\geq2$, put $r=3^{k-1}$ and $N=3r(2r+1)$. Over every field, the cyclic group of order $N$ has such a required binomial of degree $6(2^r-1)$, exponential in $\sqrt{N}$. Exactly two tables of our triples of labels have the prescribed counts at each leaf. Their multiplicities double along two sequences of powers of two. We use Pochuev’s two-table argument and his specialization setting the other variables to zero. His construction of a boundary point gives the global set-theoretic bound over algebraically closed fields, and appending zero columns gives the bound for every number of leaves at least three. Lean checks the two-table assertion on indexed cells. The cyclic labeling and the ideal argument have hand proofs.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this directory, use Python 3 to check the examples of orders 63 and 513. Use Elan to build the indexed table theorem in Lean. With the toolchain installed, both commands together usually take less than a minute. The cyclic labeling, the passage to the toric ideal and the set-theoretic conclusion are proved by hand. [Finite checks](checks/README.md) · [Lean statements](lean/README.md)

```sh
python3 checks/verify.py
(cd lean && lake build)
```

## Credits

Mateusz Michałek posed the polynomial question for three leaves after Bernd Sturmfels and Seth Sullivant developed the toric model and proposed the group order as a degree bound. Mateusz Michałek and Emanuele Ventura described compatible flow tables and proved that the degrees stay bounded as the number of leaves varies with the group fixed. [Polynomial conjecture](https://arxiv.org/pdf/1207.0930v3#page=23) · [Group-order conjecture](https://arxiv.org/abs/q-bio/0402015) · [Fixed-group theorem](https://arxiv.org/abs/1606.07263v2)

Grisha Pochuev disproved the group-order bound with two degree-18 tables over the group of order 17. We use Pochuev’s two-table obstruction, specialization to a set of allowed flows, boundary point for the set-theoretic lower bound, and extension by zero columns. The two chains of blocks constructed here make the same obstruction grow faster than every polynomial in the group order. [Pochuev’s September 8 working manuscript](https://github.com/Grisha-Pochuev/phylogenetic-complexity-z17-counterexample/blob/f58a75d4ca1c0b582e6f655fbe9aaeac7b4b4d5b/paper/phylogenetic_Z17_counterexample_EN.tex) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamCyclicTripodDegrees2026,
  author = {Graham, Peter},
  title  = {{No polynomial bound for the phylogenetic complexity of cyclic groups}},
  year   = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/cyclic-tripod-degrees-v1/results/cyclic-tripod-degrees}},
  doi          = {10.5281/zenodo.24784366}
}
```
