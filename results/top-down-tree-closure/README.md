# Deciding Boolean combinations of deterministic top-down tree automata: an answer to a question of Bojańczyk

[![Checks](https://github.com/6/clank-lab/actions/workflows/top-down-tree-closure.yml/badge.svg)](https://github.com/6/clank-lab/actions/workflows/top-down-tree-closure.yml)

A [tree automaton](https://en.wikipedia.org/wiki/Tree_automaton) is a simple machine that accepts or rejects finite trees with labeled nodes. A deterministic top-down automaton reads a tree from the root, and what it knows when it arrives at a leaf depends only on the path leading there. Such machines are weak, so one also allows combinations of several of them with "and", "or" and "not". In 2004 Mikołaj Bojańczyk [asked](https://web.archive.org/web/2012/http://www.mimuw.edu.pl/~bojan/papers/phd.pdf) for a way to decide, in the case of binary trees, whether a given regular tree language is such a combination. In 2017 Bojańczyk and Henryk Michalewski [conjectured](https://arxiv.org/abs/1703.04736) that such an algorithm exists. In 2024 Christof Löding and Wolfgang Thomas [called this](https://arxiv.org/abs/2401.06596) a major problem open for several decades. We give an algorithm that decides it for every finite ranked alphabet without needing a bound on how many machines to combine. It checks two conditions on a finite algebra built from the minimal bottom-up automaton of the language.

Checked in Lean from the definitions; not yet reviewed by experts.

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

Archived on Zenodo: [doi:10.5281/zenodo.25885593](https://doi.org/10.5281/zenodo.25885593)

## Abstract

We decide whether a regular tree language is a finite Boolean combination of languages of deterministic top-down tree automata, answering a question Bojańczyk posed in 2004 for binary trees. Our algorithm settles the conjecture of Bojańczyk and Michalewski for every finite ranked alphabet without a prescribed bound on the number of languages. Using Löding and Thomas's characterization by sets of states reached after the leaves, we reduce the question to two tests on a finite algebra built from the minimal bottom-up automaton. One checks two identities for paths whose sets of maps are idempotent under composition, and the other checks closure under recombining labeled paths. The proof combines a theorem of Le Saëc, Pin and Weil on stabilizers in finite semigroups with Simon's theorem on path congruences. Lean verifies the four numbered results, these two theorems and the correctness of the decision procedure using derivatives.

This work has not yet been reviewed by experts. The proofs, Lean formalization, computations, code and text were produced by AI models from OpenAI and Anthropic, working under the author's direction.

## Check it

With [elan](https://github.com/leanprover/elan) installed, run from this folder:

```sh
cd lean
lake build
```

The build takes about a minute once Lean is installed and needs no other packages. It checks the proofs, the axioms they use, and the algorithm on small examples. The [statements](lean/Challenge.lean) include the definitions of trees, automata, languages and the algebraic conditions. The decision function calls the [procedure](lean/TreeClosure/Procedure.lean), which uses the [finite searches](lean/TreeClosure/Search.lean).

Lean checks that the procedure answers yes exactly for languages in the closure. It verifies the derivative test for (N). The paper explains why these finite searches give an algorithm. The separate calculation of all attainable values at the end of Appendix D has a written proof only. The procedure does not use it. The verification summary below covers the statements listed in the [Lean notes](lean/README.md).

Every statement of our own is proved in Lean and replayed by the Lean kernel. The Lean proof of a statement can take a different route from the printed one. An independent AI reader compared the main results' wording with their Lean statements; one supporting result's wording was not separately compared. One Lean statement is too long to print with our definitions written out in full, so that form is left out of the check's output: Challenge.closure_decidable. The Lean files state each with the definitions by name.

## Credits

Mikołaj Bojańczyk posed the question for binary trees in the thesis *Decidable Properties of Tree Languages*, and conjectured the answer with Henryk Michalewski. Christof Löding and Wolfgang Thomas described the closure by automata that accept according to the set of states reached after the leaves, which is where the proof starts, and solved the case of a given number of languages. [Eija Jurvanen](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3411) proved a variety theorem for the closure under her alphabet convention, and [J. Virágh](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3203) settled the case of a single automaton.

The proof uses a theorem of [Bertrand Le Saëc, Jean-Éric Pin and Pascal Weil](https://doi.org/10.1142/S0218196791000195) on finite semigroups and a theorem of Imre Simon on paths in graphs, in the form given in [Pin's survey](https://doi.org/10.1007/s00233-019-09999-8). [Google DeepMind](https://github.com/google-deepmind/formal-papers-2024/tree/386f845dce130a8604f86e8df99303918c544a9f/arxiv/2401.06596) independently formalized the results of Löding and Thomas. The formal proof uses [Lean](https://lean-lang.org).

Apache-2.0 (see the repository's LICENSE).

## Cite

```bibtex
@misc{GrahamTopDownTreeClosure2026,
  author = {Graham, Peter},
  title = {{Deciding Boolean combinations of deterministic top-down tree automata: an answer to a question of Bojańczyk}},
  year = {2026},
  howpublished = {\url{https://github.com/6/clank-lab/tree/top-down-tree-closure-v2/results/top-down-tree-closure}},
  doi          = {10.5281/zenodo.25885593}
}
```
