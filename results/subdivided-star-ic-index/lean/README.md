# Lean proof

The project uses Lean 4.34.0 and Mathlib v4.34.0. Run `lake exe cache get` and then
`lake build` in this folder. The search for five arms takes most of the time. It is split
into sixteen files that build in parallel, and each of them needs about 4 GB of memory.

| File | Content |
|---|---|
| `Challenge.lean` | The definitions of an IC-coloring, the IC-index and the graph, and the statement of the theorem. It uses only Mathlib. |
| `Main.lean` | The theorem `SubdividedStar.icIndex_eq`. |
| `Check.lean` | The statement written out in full, small examples of the definitions, and the axioms used. |
| `Star/Graph.lean` | Colorings of the graph correspond to lists of labels, one pair for each arm (`isICColoring_iff`). |
| `Star/ICIndex.lean` | The IC-index in terms of lists of labels. |
| `Star/Descent.lean` | Bad states (`Bad`), the six steps of the proof (`Inputs`) and how the theorem follows from them. |
| `Star/Counting.lean` | Counting sums that are lost when two subgraphs have close sums (`loss_bound`, `loss_bound_one`), in the form the proof uses. |
| `Star/Loss.lean` | Lemma 2 as the paper states it (`lemma_two`). |
| `Star/Interval.lean` | The lower bound (`construction`), removing an arm (`absorb_bad`), and the steps for three or more arms, two arms and one arm (`advance_interval`, `advance_two`, `last_arm`). |
| `Star/Bits.lean`, `Star/Local.lean` | The first interval for six or more arms (`initial_interval`), with its finite search `local_computation`. |
| `Star/SmallPartial.lean`, `Star/SmallScan.lean`, `Star/SmallProof.lean`, `Star/SmallCases.lean` | The search for four and five arms (`smallScan`) and the proof that it misses no bad state (`small_cases`). |
| `Star/ScanCommand.lean`, `Star/Scan.lean`, `Star/Scan/` | The evaluation of that search. Two commands cut it into subtrees and state a theorem for each. Lean's kernel evaluates every subtree and checks that they cover the whole search. |

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound`. No part of it
relies on compiled evaluation.
