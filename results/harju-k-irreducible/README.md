# Interior deletions in square-free ternary words

[![Checks](https://github.com/6/clank-lab/actions/workflows/harju-k-irreducible.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/harju-k-irreducible.yml)

A [square-free word](https://en.wikipedia.org/wiki/Square-free_word) never has two adjacent copies of the same nonempty block. In 2019, [Tero Harju](https://arxiv.org/abs/1911.09973v1) asked whether, for any chosen positive length, we can write such a word forever on three letters so that cutting out any block of that length creates a square. The cut must leave at least one letter on each side. The answer is yes. Table 4 of Harju's first preprint lists seven exceptions for finite words. We prove that the list is complete for every cut length. Single-letter cuts rule out word lengths 4, 5, 7 and 12. Two-letter cuts rule out 6, and four-letter cuts rule out 8 and 9. All other combinations work.

Written proof, with Lean and computer checks; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25157816](https://doi.org/10.5281/zenodo.25157816)

## Abstract

A square is a nonempty block repeated twice in succession. Tero Harju asked whether, for each positive integer $k$, there is an infinite square-free word on three letters in which deleting any $k$ consecutive letters creates a square, provided at least one letter remains on each side of the cut. We prove that such a word exists for every $k$. For finite words of length $n$, Table 4 of Harju's first preprint lists seven exceptional pairs $(k,n)$ for $k$ up to ten. We prove that the list is complete for all $k$. The exceptions are $(1,4)$, $(1,5)$, $(1,7)$, $(1,12)$, $(2,6)$, $(4,8)$ and $(4,9)$.

For $k$ at least 47 we replace each letter of a square-free word by a block of length $k+1$. A common ending lets us increase the block length while keeping the same short test for deletions. For smaller $k$ we use blocks and finite words found by computer. Exhaustive search verifies the exclusions. Lean proves the theorem from finite data and two published results taken as axioms, Thue's existence theorem and the morphism criterion of Bean, Ehrenfeucht and McNulty. Two independent programs check the data.

This work has not yet been reviewed by experts. The proof, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this directory with Elan, Python 3, g++ with C++17 support and standard Unix tools, run the following commands. Allow a few minutes for the initial toolchain download. Both checks take seconds once the tools are installed.

```sh
cd lean
lake build
cd ..
sh checks/verify.sh
```

## Credits

[Tero Harju](https://arxiv.org/abs/1911.09973v1) posed Problems 1 and 2 on November 22, 2019. His first preprint lists all seven exceptional pairs in Table 4 and states that the Thue word works for four-letter cuts. In the [July 2020 revision](https://arxiv.org/abs/1911.09973v3) he proved the single-letter results in Theorems 3 and 5 and gave infinite examples for deletions of two and three letters. Procedure I tests adjacent images. We extend that test to pairs with a shortened end and use a common suffix to handle arbitrarily long deletions. [Marko Milošević and Narad Rampersad](https://arxiv.org/abs/2007.03557v1) reported in Section 5 that the two questions remained unresolved in their work.

Axel Thue's infinite square-free word supplies the source letters. The morphism criterion of [Dwight Bean, Andrzej Ehrenfeucht and George McNulty](https://doi.org/10.2140/pjm.1979.85.261) allows unequal image lengths. The criterion refines Thue’s 1912 Satz 17. Lean takes both the existence theorem and the morphism criterion as axioms and checks the deduction from them and the finite data. Separate C++ and Python programs check the finite evidence. See [further credits](checks/README.md#further-credits).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamHarjuKIrreducible2026,
  author       = {Graham, Peter},
  title        = {{Interior deletions in square-free ternary words}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/harju-k-irreducible-v1/results/harju-k-irreducible}},
  doi          = {10.5281/zenodo.25157816}
}
```
