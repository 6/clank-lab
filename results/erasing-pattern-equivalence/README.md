# Equivalence of erasing pattern languages is undecidable over a binary alphabet

[![Checks](https://github.com/6/clank-lab/actions/workflows/erasing-pattern-equivalence.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/erasing-pattern-equivalence.yml)

A [pattern](https://en.wikipedia.org/wiki/Pattern_language_(formal_languages)) is a template of fixed letters and blanks, where blanks with the same name must be filled with the same word. Its erasing language is the list of all words the template can produce when blanks may also be left empty. Can a computer always tell whether two templates produce exactly the same words? [Jiang, Salomaa, Salomaa and Yu](https://doi.org/10.1006/jcss.1995.1006) conjectured in a 1995 paper that the answer is yes. We prove that the answer is no, already for templates over two letters. The proof turns a [two-counter machine](https://en.wikipedia.org/wiki/Counter_machine) into two templates that produce the same words exactly when the machine never stops. It extends an encoding that Jiang, Salomaa, Salomaa and Yu and later Freydenberger and Reidenbach used for the question of inclusion. No method can therefore work for all finite alphabets either. For a fixed finite alphabet with three or more letters the question stays open.

Written proof, with every numbered result checked in Lean from one published theorem; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25584007](https://doi.org/10.5281/zenodo.25584007)

Every step of our own is proved in Lean and replayed by the Lean kernel. An independent AI reader compared the main results' wording with their Lean statements; some supporting lemmas' wording, and claims in the text that rest only on them, were not separately compared.

## Abstract

A pattern is a word made of letters and variables, and its erasing pattern language is the set of words obtained by replacing each variable, in the same way at all its occurrences, by a possibly empty word. We prove that no algorithm decides whether two patterns over the alphabet {0,1} have the same erasing pattern language. This disproves a conjecture of Tao Jiang, Arto Salomaa, Kai Salomaa and Sheng Yu, who proved that inclusion of erasing pattern languages is undecidable and conjectured that equality is decidable. Dirk Nowotka and Max Wiedenhöft had proved undecidability when the variables may in addition carry regular or length constraints. The use of tests for errors in an encoded computation comes from the inclusion proof of the four authors and its refinement by Dominik Freydenberger and Daniel Reidenbach; what is new is the switch variable used here. Lean checks the reduction, its computability and the conclusion, assuming only the undecidability of the halting problem for two-counter machines, which is Theorem 6 of Andrej Dudenhefner and goes back to Marvin Minsky.

This work has not yet been reviewed by experts. The proofs, Lean formalization and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

From this directory with [Elan](https://github.com/leanprover/elan) installed, run the following commands. The first downloads a compiled copy of Mathlib, about 8 GB on disk. The second takes about a minute.

```sh
cd lean
lake exe cache get
lake build
```

## Credits

The conjecture is due to [Tao Jiang, Arto Salomaa, Kai Salomaa and Sheng Yu](https://doi.org/10.1006/jcss.1995.1006), who proved that inclusion of pattern languages is undecidable by encoding the errors of a computation as conditions on words. [Gilberto Filé](https://doi.org/10.1051/ita/1989230100451) had studied equality of erasing pattern languages before them. [Dominik Freydenberger and Daniel Reidenbach](https://doi.org/10.1016/j.ic.2009.04.002) developed the four authors' encoding for every fixed finite alphabet with at least two letters. Our tests follow their approach. What is new is the switch variable used here, which makes the tests harmless in one direction. [Enno Ohlebusch and Esko Ukkonen](https://doi.org/10.1016/S0304-3975(96)00289-7) proved equality decidable in several cases and conjectured a criterion for alphabets with at least three letters, and this result says nothing about that criterion.

Every labeled statement in the paper is ours except Theorem A, the undecidability of halting for two-counter machines. Marvin Minsky proved it, and the paper uses the form stated by [Andrej Dudenhefner](https://doi.org/10.4230/LIPIcs.FSCD.2022.16) as Theorem 6. In Lean, Theorem A is not proved. It is a hypothesis of Corollary 2 and of part (c) of Proposition 12. Lean proves Theorem 1 and all the supporting lemmas and propositions without it, namely Lemmas 3, 5 and 8 to 11, Propositions 6 and 7 and parts (a) and (b) of Proposition 12, using [Mathlib](https://github.com/leanprover-community/mathlib4). See the [notes on the Lean files](lean/README.md) and [further credits](checks/README.md#further-credits).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamErasingPatternEquivalence2026,
  author       = {Graham, Peter},
  title        = {{Equivalence of erasing pattern languages is undecidable over a binary alphabet}},
  year         = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/erasing-pattern-equivalence-v1/results/erasing-pattern-equivalence}},
  doi          = {10.5281/zenodo.25584007}
}
```
