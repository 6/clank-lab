# Square-free reducts of ternary words

[![Checks](https://github.com/6/clank-lab/actions/workflows/ternary-square-free-reducts.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/ternary-square-free-reducts.yml)

Whenever a word has two adjacent copies of the same block, erase one copy. Repeat until the word is [square-free](https://en.wikipedia.org/wiki/Square-free_word). Different choices can leave different words. In 2007, Peter Leupold asked whether a word on three letters can have any prescribed positive number of different final words. The answer is yes. The proof uses the four-letter construction of Jarosław Grytczuk and Szymon Stankiewicz and settles their question about the count 80. An explicit word of 846 letters gives that count. [Leupold](https://doi.org/10.1007/978-3-540-73208-2_28) · [Grytczuk and Stankiewicz](https://arxiv.org/abs/2011.12822v1)

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25136177](https://doi.org/10.5281/zenodo.25136177)

## Abstract

A square reduction erases one of two adjacent copies of a nonempty block of letters. We prove that every positive integer is the number of distinct square-free words reachable by such steps from some starting word on three letters. This answers a question of Peter Leupold and disproves a conjecture of Jarosław Grytczuk and Szymon Stankiewicz. In particular, some ternary word has exactly 80 square-free reducts, answering their Problem 1.

Grytczuk and Stankiewicz used a uniform morphism with ternary blocks of length eighteen to obtain arbitrarily many reducts on three letters. They also proved that every positive count occurs on four letters. Our encoding of four letters into ternary blocks of length eighteen projects every step back to a step in the source word, even if the square starts inside a block. This gives exact counts on three letters. Lean checks the encoding argument and its finite block tests, using Google DeepMind's Lean proof of the four-letter theorem.

This work has not yet been reviewed by experts. The proof, computations, Lean formalization, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From the result directory, with Git, Elan, Python 3, a C++17 compiler and standard Unix tools, run the following commands. Allow several minutes for the first Lean build after downloading its libraries. The witness check takes seconds.

```sh
cd lean
lake env python3 fetch-cache.py
lake build
cd ..
sh checks/verify.sh
```

## Credits

Leupold's 2006 thesis defines duplication roots as a special case of idempotency roots (Definition 3.2.6). Leupold posed the all-count question in §2 of *Duplication roots*, after Example 2. In 2009, Leupold gave exponential bounds and reported unsuccessful trials to adapt the four-letter lower-bound construction to three letters (Example 10, p. 233 and Propositions 11–12). [2006 thesis](https://hdl.handle.net/10803/8791) · [Duplication roots](http://www.wortspieler.org/Dateien/Pubs/DupRoot.pdf) · [Reducing Repetitions](https://www.stringology.org/event/2009/p21.html)

Jarosław Grytczuk and Szymon Stankiewicz proved that ternary words can have at least any prescribed number of reducts (Theorem 1). The maximum grows at least exponentially with word length (Theorem 2). Their proof of Theorem 1 uses a square-free uniform morphism with length-18 ternary blocks (Lemma 1) and observes that square reductions lift through a non-erasing morphism. Theorem 3 supplies a four-letter word for every exact count. The four-to-three encoding here adds the converse step projection, so the exact counts carry over to three letters. Google DeepMind's Lean development supplies a checked proof of Theorem 3. Its PaperLib defines square reductions and states the predicates corresponding to Problem 1 and Conjecture 1. [Square-free reducts of words](https://arxiv.org/abs/2011.12822v1) · [Further credits](checks/README.md#further-credits)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTernarySquareFreeReducts2026,
  author       = {Graham, Peter},
  title        = {{Square-free reducts of ternary words}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/ternary-square-free-reducts-v1/results/ternary-square-free-reducts}},
  doi          = {10.5281/zenodo.25136177}
}
```
