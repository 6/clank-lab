# Sharp trace thresholds for symmetric doubly stochastic matrices with one positive eigenvalue

[![Checks](https://github.com/6/clank-lab/actions/workflows/stochastic-trace-thresholds.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/stochastic-trace-thresholds.yml)

A [doubly stochastic matrix](https://en.wikipedia.org/wiki/Doubly_stochastic_matrix) is a square array of nonnegative numbers in which every row and column sums to one. Its eigenvalues include one. Suppose all the other eigenvalues are zero or negative. How large must the sum of all the eigenvalues be to guarantee a symmetric matrix with that spectrum? Johnson, Marijuán and Pisonero asked about nonnegative sums in a question recorded by Johnson and Paparella in 2015. Gnacik and Kania asked for a guarantee in every order in 2019. We prove that in even orders a sum of zero suffices. In odd order $n$ the sum need only be $1/n$, including equality. The family with a single negative eigenvalue already shows this is sharp. The proof covers lists with any number of negative eigenvalues and zeros.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24937156](https://doi.org/10.5281/zenodo.24937156)

## Abstract

Which lists with one positive eigenvalue, normalized to one, are spectra of symmetric doubly stochastic matrices? Johnson, Marijuán and Pisonero posed the doubly stochastic question for lists of nonnegative sum. Johnson and Paparella proved symmetric realization at orders admitting a Hadamard matrix. We extend it to every even order, including trace zero. In odd order $n\geq3$, Raeisi Sarkhoni, Momenaee Kermani and Rivaz found the sharp cutoff for lists with a single negative eigenvalue. Concurrent work by Zixuan He classifies that family and its endpoint realizations. We prove that the same trace bound, $1/n$, suffices for every list, with any number of negative or zero entries. Gnacik and Kania proved that $1/2$ suffices in all orders. Our construction lowers their uniform bound to $1/3$, attaining the obstruction from Perfect and Mirsky in order three. Both parity bounds include equality. We construct a matrix with prescribed eigenvalues and zero row sums whose diagonal controls nonnegativity of the realization. The theorem is checked in Lean.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Elan installed, run these commands from the result directory. Allow several minutes for the initial Mathlib cache and under a minute for the proof build. The build checks the construction, the odd-order obstruction, a two-dimensional example, an order-five endpoint with two negative eigenvalues and two zeros, and the theorem statements. [Formal statements and proof files](lean/README.md)

```sh
cd lean
lake exe cache get $(awk '/^import Mathlib/{print $2}' *.lean | sort -u)
lake build
```

## Credits

Suleĭmanova’s Theorem 2 gives stochastic realizations at positive trace. Fiedler’s Theorem 2.4 gives symmetric nonnegative realizations. Charles Johnson and Pietro Paparella recorded Problems 6.2 and 6.8 and proved the symmetric doubly stochastic case at Hadamard orders in Theorem 6.3. Robert Reams had treated even trace-zero lists with at most two negative entries in Theorems 3.1 and 3.2. Michał Gnacik and Tomasz Kania posed Problem 1 and proved a uniform bound of one half. Perfect and Mirsky’s order-three criterion, recorded in Theorem 6 of Nader, Mourad, Bretto and Abbas, already excludes every uniform bound below one third. [Suleĭmanova, translated in Appendix B](https://central.bac-lac.gc.ca/.item?app=Library&id=TC-QMM-45924&oclc_number=895262647&op=pdf) · [Fiedler](https://doi.org/10.1016/0024-3795(74)90031-7) · [Johnson and Paparella](https://arxiv.org/abs/1508.07400v2) · [Reams](https://emis.de/ft/15472) · [Gnacik and Kania](https://arxiv.org/abs/1909.01291v3) · [Perfect and Mirsky](https://doi.org/10.1007/BF01313442)

Mohadese Raeisi Sarkhoni, Hossein Momenaee Kermani and Azim Rivaz found the exact odd cutoff for the list with a single negative eigenvalue. Concurrently, Zixuan He classified that entire family in Appendix A, Proposition 1, and established uniqueness up to relabeling at its endpoint. Nader, Mourad, Bretto and Abbas excluded the odd trace-zero example even without symmetry in Corollary 1. Kania’s Theorem 7 and Corollary 8 give bounds using a prescribed basis. Our basis depends on the list and gives the odd-order guarantee for any number of negative entries. The formal proof uses Lean and Mathlib. [Raeisi Sarkhoni, Momenaee Kermani and Rivaz](https://doi.org/10.1016/j.laa.2024.12.020) · [He](https://doi.org/10.5281/zenodo.24666287) · [Nader and coauthors](https://hal.science/hal-02126244/document) · [Kania](https://arxiv.org/abs/2509.24079v1)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamStochasticTraceThresholds2026,
  author       = {Graham, Peter},
  title        = {{Sharp trace thresholds for symmetric doubly stochastic matrices with one positive eigenvalue}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/stochastic-trace-thresholds-v1/results/stochastic-trace-thresholds}},
  doi          = {10.5281/zenodo.24937156}
}
```
