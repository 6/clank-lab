# Proof of Lewis's conjecture on Fitting height and character degree graphs of solvable groups

[![Checks](https://github.com/6/clank-lab/actions/workflows/degree-graph-fitting-height.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/degree-graph-fitting-height.yml)

A finite [solvable group](https://en.wikipedia.org/wiki/Solvable_group) is built from [nilpotent groups](https://en.wikipedia.org/wiki/Nilpotent_group) stacked in layers. The least number of layers is its [Fitting height](https://en.wikipedia.org/wiki/Fitting_length). The group also has a finite list of [character degrees](https://en.wikipedia.org/wiki/Character_theory), the dimensions of its irreducible complex representations. Take the primes dividing these degrees as the vertices of a graph, and join two distinct primes when their product divides one degree. Mark L. Lewis proved that this graph limits the Fitting height exactly when at most one prime is joined to all the others. A survey by Lewis, published in 2008, conjectures that the limit is then always four. Alexander Moretó proved that one limit works for all these graphs, and Claudio Paolo Morresi Zuccari lowered it to six, and to four when no prime is joined to all the others. This work proves the conjecture. A solvable group with Fitting height at least five has at least two primes joined to all the others.

Written proof, with a Lean check assuming four published theorems; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25686753](https://doi.org/10.5281/zenodo.25686753)

Every theorem, proposition, lemma and corollary of our own is proved in Lean and replayed by the Lean kernel, or checked by a program run in the build job, `python3 checks/height_four.py` (not covered by the kernel replay). The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; one supporting result's wording was not separately compared.

## Abstract

The character degree graph of a finite solvable group $G$ has as vertices the primes dividing its irreducible complex character degrees and joins two distinct primes when their product divides one such degree. The Fitting height is the least length of a normal series with nilpotent factors. We prove that at height five or more, at least two vertices are adjacent to all the others. This proves Lewis's conjecture that $G$ has height at most four whenever the Fitting heights of all finite solvable groups with graphs isomorphic to that of $G$ are bounded. We improve Morresi Zuccari's bound of six by comparing pairs of lines in a character space. Lean verifies both results assuming Itô's theorem for solvable groups, the Bang–Zsigmondy theorem and two lemmas of Casolo, Dolfi, Pacifici and Sanus.

This work has not yet been reviewed by experts. The proofs, Lean formalization, code, text and reviews were produced by AI models from OpenAI, Anthropic and Google, working under the author's direction.

## Check it

The commands need [Elan](https://github.com/leanprover/elan), about 9 GB of disk space and 5 GB of memory. From the result directory, they download the compiled Mathlib library, which can take several minutes, and then build the proof in about two minutes.

```sh
cd lean
lake exe cache get
lake build
cd ..
```

Of the paper’s 19 numbered statements, 14 have Lean proofs and four are published theorems that Lean takes as hypotheses. The remaining statement is Proposition C.1, the height-four example. Only Python checks it. The script computes the character degrees and Fitting heights of the three factors exactly. Proposition C.1 has no Lean statement to compare.

The script uses only the Python standard library and takes under a second. From this directory, run

```sh
python3 checks/height_four.py
```

Assuming the four published theorems, Lean checks the theorem, Lewis's characterization and Lewis's conjecture from the definitions of the degree graph and the Fitting height. [Lean statements and assumptions](lean/README.md)

The Lean proof follows the paper's plan, but proves some steps in another way. There Lean supports the results and not the written arguments. The main differences are:

- Lean proves the parts of Gaschütz's theorem that it uses, which the paper cites.
- In Lemma 3.3 it constructs the invariant character without the Glauberman correspondence.
- In Lemma 5.1 it constructs *Z* a second time for the primes *z* and *y*, where the paper keeps the first construction.
- In the proof of the theorem it finds the prime *r* and one set of characters directly, where the paper decomposes whole modules.
- In Lemma 7.1 it works over the prime field, without a splitting field.
- It applies Lemma 7.2 to the whole Fitting subgroup *F(K)*, not to its Sylow subgroup *T*.

## Credits

Mark L. Lewis introduced the question, proved the characterization of the graphs that bound the Fitting height, and made the conjecture. The proof builds most on the work of Carlo Casolo, Silvio Dolfi, Emanuele Pacifici and Lucia Sanus on solvable groups whose character degree graph has diameter three. Two of their lemmas on linear actions are used throughout. The main argument of Lemma 3.3 and the prime *z* and subgroup *Z* of Lemma 5.1 are also theirs. Jiping Zhang and Claudio Paolo Morresi Zuccari had already shown how a missing edge restricts such a group, and most of Lemma 3.2 is in Morresi Zuccari's paper. That paper also has the bounds four and six. Alexander Moretó gave the first constant bound for these graphs, with a smaller one when the group also has odd order. The paper says what each lemma takes from earlier work.

The proof also uses a theorem of Noboru Itô on character degrees and the theorem of Bang and Zsigmondy on primitive prime divisors. The formalization uses Mathlib, and its proofs were also checked with nanoda, an independent implementation of Lean's kernel. [Further credits](checks/README.md#further-credits) · [Lewis 2000](https://doi.org/10.1007/s000130050512) · [Lewis 2008](https://doi.org/10.1216/RMJ-2008-38-1-175) · [Casolo, Dolfi, Pacifici and Sanus](https://doi.org/10.1007/s11856-016-1387-5) · [Moretó](https://doi.org/10.1007/s10468-007-9047-4) · [Morresi Zuccari](https://doi.org/10.1080/00927872.2012.665534)

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamDegreeGraphFittingHeight2026,
  author       = {Graham, Peter},
  title        = {{Proof of Lewis's conjecture on Fitting height and character degree graphs of solvable groups}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/degree-graph-fitting-height-v2/results/degree-graph-fitting-height}},
  doi          = {10.5281/zenodo.25686753}
}
```
