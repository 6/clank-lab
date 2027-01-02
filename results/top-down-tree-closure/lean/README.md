# Lean proof

With [elan](https://github.com/leanprover/elan) installed, run `lake build` in this folder. `lean-toolchain` pins Lean 4.34.0. Only core Lean is used, so nothing else is downloaded.

## Statements

[Challenge.lean](Challenge.lean) gives the definitions of trees, automata, languages and the algebraic conditions. Its `Challenge.decideClosure` calls `DTD.decideClosure` in [Procedure.lean](TreeClosure/Procedure.lean). The finite tests are in [Search.lean](TreeClosure/Search.lean).

| Paper | Lean |
| --- | --- |
| Theorem 1 | `Challenge.closure_decidable`, for the function `Challenge.decideClosure` |
| Theorem 2 | `Challenge.criterion` |
| Proposition 3 | `Challenge.reduction` |
| Proposition 4 | `Challenge.example_not_closure` |
| The trees with value 2 in Proposition 4, and the set {0, 2} | `Challenge.example_lang`, `Challenge.example_set` |
| The two languages of Löding and Thomas and the identities of (S) that they violate | `Challenge.counting`, `Challenge.ordering`; the symbols 0, 1, 2, 3 are the binary symbol and the constants c, d, e |
| Deterministic top-down automaton and its language | `Challenge.TopDown`, `Challenge.TopDown.lang` |
| Boolean combinations | `Challenge.BoolClosure` |
| Path-definable; conditions (S) and (N); path-closed | `Challenge.PathDefinable`, `Challenge.CondS`, `Challenge.CondN`, `Challenge.PathClosed` |
| Minimal automaton; operations on vectors of states | `Challenge.Minimal` (with `Challenge.IsValue`, explained by `Challenge.value_iff`, and `Challenge.Together`), `Challenge.vecOp` |

The theorems use at most the axioms `propext`, `Classical.choice` and `Quot.sound`. The function `decideClosure` uses only `propext` and `Quot.sound`. The build stops if this changes.

`Challenge.closure_decidable` proves that the Boolean answer is true exactly for membership in the closure. `DTD.decN_iff` proves that the derivative test decides (N), and `DTD.decCond_iff` verifies the combined test for (S) and (N). The paper explains in words why the explicit finite searches constitute an algorithm. The optional calculation of the exact sets of attainable values at the end of Appendix D has a written proof only. No Lean result depends on it.

In `Challenge.reduction` the encoding `enc` has a total decoder `dec`. The hypothesis `hed` says `dec (enc v) = v` for every vector `v`. If there are no states, there are no vectors of positive length, so there can be no codes. Otherwise any vector can serve for an unused code.

## Proofs

| Module in `TreeClosure` | Content |
| --- | --- |
| `Automata`, `Criterion` | Definitions |
| `PathMaps`, `Necessity` | (S) and (N) are necessary |
| `Published` | The theorems of Le Saëc, Pin and Weil and of Simon, as statements |
| `Stabilizers`, `Simon` | Proofs of these two theorems |
| `LoopIdentities`, `CayleyAutomaton`, `Walks`, `Sufficiency` | (S) and (N) are sufficient |
| `CriterionProof` | Theorem 2 |
| `LeafSets`, `Reduction` | From tree languages to algebras with binary operations |
| `Search`, `Procedure` | The finite searches, the decision procedure and its correctness |
| `Examples`, `CriterionExamples` | Small examples, among them those of Löding and Thomas |

## Second kernel

The eight theorems of the table were exported with lean4export (commit `26cd00e9c7aee06dffe313226ada0edafb58a717`) and checked by nanoda, an independent implementation of Lean's kernel distributed with Lean 4.35.0. It accepted them with only the three axioms above permitted, and rejected a copy of the first in which the proof was replaced by another term.
