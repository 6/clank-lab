# Lean proof

`lake build` checks every file with Lean 4.34.0 and the Mathlib commit pinned in `lakefile.toml`. [Challenge.lean](Challenge.lean) states the two final theorems using Mathlib's definitions only and checks their axioms, which are `propext`, `Classical.choice` and `Quot.sound`.

| Paper | Lean |
|---|---|
| Expressions, distances and the families of Section 2 | `X`, `Box`, `Box.d`, `Box.step`, `Box.level` in [Baillon.lean](Baillon.lean) |
| Lemma 2 | `Baillon.separation` in [Main.lean](Main.lean), from `Box.good` and `Box.copy` |
| The functions $A$, $B$ and $f$ in its proof, and $f\in\mathcal H_{n+1}$ | `Box.d`, `Box.bridge`, `Box.test`, `Box.admissible` |
| The limit identities of Section 4 | `Box.persist`, `Box.copies`, `Box.apart` |
| Evaluations and extension to the closure | `ev`, `dist_ev`, `convex_range`, `ev_comm`, `extend_copy` |
| Theorem 1 | `Baillon.main` in [Main.lean](Main.lean) |
| Corollary 3, the negative answer to Kirk's Question 1 | `Baillon.kirk_question_one` in [Main.lean](Main.lean) |

`u true` and `u false` are the letters $s$ and $t$. `Baillon.baillon_counterexample` is an earlier form of Theorem 1 with boundedness in place of the diameter and the single tolerance $1/3$.

The results of other authors described in the introduction are cited and are not formalized. Kirk's Question 2 is not addressed.
