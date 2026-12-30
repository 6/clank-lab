# What the formalization checks

Run `lake build` here with the toolchain in `lean-toolchain`. Only the Lean standard library is needed. Every declaration in [Challenge.lean](Challenge.lean) is proved without added axioms; `#guard_msgs in #print axioms` guards each declaration to allow only subsets of `propext`, `Classical.choice` and `Quot.sound`.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Theorem 1 | `Challenge.main` | Full proof for the concrete 17-crossing knot diagram model `knotModel T`, from the five explicit published topological hypotheses in [Main.lean](Main.lean). |
| Lemma 2 | `Challenge.cuts` | Every two-coloring of the projection graph, with and without a deleted vertex (`Masks.lean`, `Projection.lean`). |
| Lemma 3 | `Challenge.reduced_unique` | Primeness, complexity 4, and flype rigidity: every reduced alternating diagram of `K` is a spherical view (isomorphism or global turnover) of `stdDiagram` (`BraidBridge.lean`, `Main.lean`). |
| Lemma 4 | `Challenge.deletion` | Abstract contact-list curl deletion satisfying `Curl.Leaf` (`Curl.lean`). |
| Lemma 5 | `Challenge.curl_step` | Existence of a curl crossing `w` in every nonreduced connected alternating diagram of `K`, with `eD := d.val.deleteCurl w hn hcurl` representing `K`, having `eD.n + 1 = d.val.n`, `eD.cpx ≤ d.val.cpx`, and at equal complexity transporting every Figure 11 swap to a swap with equal Alexander polynomial (`RibbonEuler.lean`, `Diagram.lean`, `CurlBridge.lean`, `CurlSplit.lean`, `Main.lean`). |
| Lemma 6 | `Challenge.rows` | All twelve transfers, multiplicities `(4, 4, 4)`, scaled determinants, the three central dips, and failure of weak unimodality (`Burau.lean`, `Reduction.lean`). |
| Lemma 7 | `Challenge.swaps_and_morton` | Every Figure 11 swap on `stdDiagram` is isomorphic to one of the twelve transfer diagrams, and each transfer diagram arises this way, together with Morton's 3×3 reduced Burau polynomial identification and cyclotomic cancellation (`BraidBridge.lean`, `MortonBridge.lean`, `Main.lean`). |
| Proposition 8 | `Challenge.reduction` | Standalone abstract diagram-model induction under `Knot.Geometry` (`Bridge.lean`, `Reduction.lean`, `Instance.lean`). |

## Modules

- [RibbonEuler.lean](RibbonEuler.lean) — Orbit utilities and the ribbon-graph Euler bound `Ribbon.euler_le_two`.
- [Diagram.lean](Diagram.lean) — Combinatorial spherical 4-regular signed rotation systems (`Diagram`), complexity (`cpx`), spherical isomorphism (`IsIso`), global turnover (`turnover`), views (`IsView`), Figure 11 swaps (`Fig11Swap`), curls (`IsCurl`), nugatory crossings (`IsNugatory`), primeness (`IsPrimeDiagram`), and combinatorial flypes (`IsFlype`).
- [CurlBridge.lean](CurlBridge.lean) — Curl deletion (`Diagram.deleteCurl`), crossing drop, complexity monotonicity, and exact swap commutation (`deleteCurl_swap_commute`).
- [CurlSplit.lean](CurlSplit.lean) — Connected-sum splitting at a nugatory crossing (`splitNugatory`) and existence of a removable curl (`exists_curl_of_nugatory`).
- [BraidBridge.lean](BraidBridge.lean) — Construction of `stdDiagram` and the 12 `swapDiagram` instances, primeness, both-sided flype rigidity (`stdDiagram_flype_rigid`), and exact Figure 11 swap classification (`stdDiagram_swap_imp`, `stdDiagram_swap_of_choice`).
- [MortonBridge.lean](MortonBridge.lean) — Morton's 3×3 reduced Burau matrices at `t = -x`, exact determinant verification for all 13 braids, and `(1 - x + x^2 - x^3)` factor cancellation (`absCoeffs_of_morton_eq`).
- [Main.lean](Main.lean) — Pure link semantics `LinkSemantics L`, the five explicit `Prop` hypotheses (`IsotopyInvariance`, `MenascoPrime`, `FlypingTheorem`, `BankwitzUnknot`, `MortonClosedBraid`), and verification of `Swaps.Inputs` for `knotModel T`.
- [Masks.lean](Masks.lean), [Projection.lean](Projection.lean), [Contacts.lean](Contacts.lean), [Enumerate.lean](Enumerate.lean), [Collar.lean](Collar.lean), [Curl.lean](Curl.lean), [Burau.lean](Burau.lean), [Reduction.lean](Reduction.lean), [Bridge.lean](Bridge.lean), [Instance.lean](Instance.lean) — Finite graph-cut, contact-list, collar, Burau, and abstract-model modules.

The numerical comparison in the Scope paragraph (allowing both gluings to change) lies outside the Lean statements and is checked by [checks/check.py](../checks/check.py).
