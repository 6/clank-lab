# Sharp trace thresholds for symmetric doubly stochastic matrices with one positive eigenvalue

[![Checks](https://github.com/6/clank-lab/actions/workflows/stochastic-trace-thresholds.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/stochastic-trace-thresholds.yml)

A [doubly stochastic matrix](https://en.wikipedia.org/wiki/Doubly_stochastic_matrix) is a square array of nonnegative numbers in which every row and column sums to one. Its eigenvalues include one. Suppose all the other eigenvalues are zero or negative. How large must the sum of all the eigenvalues be to guarantee a symmetric matrix with that spectrum? Johnson, Marijuán and Pisonero asked about nonnegative sums in a question recorded by Johnson and Paparella in 2015. Gnacik and Kania asked for a guarantee in every order in 2019. We prove that in even orders a sum of zero suffices. In odd order $n$ the sum need only be $1/n$, including equality. The family with a single negative eigenvalue already shows this is sharp. The proof covers lists with any number of negative eigenvalues and zeros.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.24937156](https://doi.org/10.5281/zenodo.24937156)

## Abstract

Consider real lists of length $n$ with one entry equal to $1$, all other entries nonpositive, and nonnegative sum. We prove that the least trace guaranteeing a symmetric doubly stochastic realization of every such list with at least that trace is $0$ for even $n$ and $1/n$ for odd $n\geq3$, with equality included. Hence trace $1/3$ suffices in every order, answering the question of Gnacik and Kania for every $\delta\geq1/3$, where they had proved that $1/2$ suffices. Below $1/3$ the order-three criterion of Perfect and Mirsky already gives an obstruction. In orders admitting a Hadamard matrix, a construction of Hayden, Reams and Wells already realizes every list after a rank-one shift, and Johnson and Paparella proved this case for symmetric doubly stochastic matrices. We extend it to every even order, including trace zero, answering there the question of Johnson, Marijuán and Pisonero. In odd orders, Raeisi Sarkhoni, Momenaee Kermani and Rivaz found the cutoff $1/n$ for lists with a single negative eigenvalue, and their sufficient condition gives every list of order five. Concurrent work by Zixuan He classifies the single-negative family. We prove that trace $1/n$ suffices for every list in every odd order, with any number of negative or zero entries. We construct a matrix with prescribed eigenvalues and zero row sums whose diagonal controls nonnegativity of the realization. The theorem is checked in Lean.

This work has not yet been reviewed by experts. The proofs, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With Elan installed, run these commands from the result directory. Allow several minutes for the initial Mathlib cache and under a minute for the proof build. The build checks the construction, the odd-order obstruction, a two-dimensional example, an order-five endpoint with two negative eigenvalues and two zeros, and the theorem statements. [Formal statements and proof files](lean/README.md)

```sh
cd lean
lake exe cache get $(awk '/^import Mathlib/{print $2}' *.lean | sort -u)
lake build
```

## Credits

Suleĭmanova’s Theorem 2 announces positive stochastic realizations at positive trace. Hazel Perfect proved stochastic realizations, boundary included, and Shmuel Friedland proved nonnegative realizations. Fiedler’s Theorem 2.4 gives symmetric nonnegative realizations. Thomas Hayden, Robert Reams and James Wells conjugated by a normalized Hadamard matrix to build, in each Hadamard order, a trace-zero nonnegative matrix with constant Perron vector and any such spectrum of sum zero; a rank-one shift turns it into a doubly stochastic realization. Charles Johnson and Pietro Paparella recorded Problems 6.2 and 6.8 and proved the symmetric doubly stochastic case at Hadamard orders in Theorem 6.3. Robert Reams had treated even trace-zero lists with at most two negative entries in Theorems 3.1 and 3.2, and gave the even endpoint in Remark 2.4. Michał Gnacik and Tomasz Kania posed Problem 1 and proved a uniform bound of one half. Perfect and Mirsky’s order-three criterion, recorded in Theorem 6 of Nader, Mourad, Bretto and Abbas, already excludes every uniform bound below one third. [Suleĭmanova, translated in Appendix B](https://central.bac-lac.gc.ca/.item?app=Library&id=TC-QMM-45924&oclc_number=895262647&op=pdf) · [Perfect](https://doi.org/10.1215/S0012-7094-53-02040-7) · [Friedland](https://doi.org/10.1007/BF02760401) · [Fiedler](https://doi.org/10.1016/0024-3795(74)90031-7) · [Hayden, Reams and Wells](https://doi.org/10.1016/S0024-3795(99)00065-8) · [Johnson and Paparella](https://arxiv.org/abs/1508.07400v2) · [Reams](https://emis.de/ft/15472) · [Gnacik and Kania](https://arxiv.org/abs/1909.01291v3) · [Perfect and Mirsky](https://doi.org/10.1007/BF01313442)

Mohadese Raeisi Sarkhoni, Hossein Momenaee Kermani and Azim Rivaz found the exact odd cutoff for the list with a single negative eigenvalue in Lemma 2.1, Proposition 2.2 and Corollary 2.2, including the endpoint matrix. Their Corollary 2.3, a sufficient condition from their Theorem 2.6, already covers every list of order five at trace at least $1/5$, though they do not state this. The new odd orders here are seven and above. Concurrently, Zixuan He classified that entire family in Appendix A, Proposition 1, and established uniqueness up to relabeling at its endpoint. Nader, Mourad, Bretto and Abbas excluded the odd trace-zero example even without symmetry in Corollary 1. Kania’s Theorem 7 and Corollary 8 give bounds using a prescribed basis, and his open problem asks for one basis per order with a uniform gain. Our basis depends on the list. The flat orthogonal matrices of Boris Alexeev, John Jasper and Dustin Mixon, combined with a reflection, answer Kania’s question positively, as the paper explains. The formal proof uses Lean and Mathlib. [Raeisi Sarkhoni, Momenaee Kermani and Rivaz](https://doi.org/10.1016/j.laa.2024.12.020) · [He](https://doi.org/10.5281/zenodo.24666287) · [Nader and coauthors](https://hal.science/hal-02126244/document) · [Kania](https://arxiv.org/abs/2509.24079v1) · [Alexeev, Jasper and Mixon](https://doi.org/10.1112/blms.70525)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamStochasticTraceThresholds2026,
  author       = {Graham, Peter},
  title        = {{Sharp trace thresholds for symmetric doubly stochastic matrices with one positive eigenvalue}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/stochastic-trace-thresholds-v2/results/stochastic-trace-thresholds}},
  doi          = {10.5281/zenodo.24937156}
}
```
