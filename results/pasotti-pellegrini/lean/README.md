# Checking the divisor criterion

From this directory, run `lake exe cache get` and `lake build` with
[elan](https://github.com/leanprover/elan) and Git installed. The toolchain
is Lean 4.34.0. The manifest pins Mathlib at
`5ed2965256430c3649e86755f9576b54eca72435`.

Start with [Challenge.lean](Challenge.lean). It expands both statements
and checks that each proof uses exactly `propext`, `Classical.choice` and
`Quot.sound`. The default build treats warnings as errors and includes
[examples](GridSmoke.lean) at orders 1 and 105.

* [GridConjecture](GridConjecture.lean) proves
  `BacherPrimePower.pasotti_pellegrini_iff`. Two copies of the index set
  enumerate the vertices outside any chosen hole bijectively. The two
  vertices with the same index have the requested cyclic distance.
* [GridGraph](GridGraph.lean) proves `BacherPrimePower.Restate.PP_iff`
  for a multiset of lengths and a set of unordered pairs. Here the hole
  is unspecified. The inequality is written without division.
* [GridNecessity](GridNecessity.lean) counts within residue classes.
  [GridResult](GridResult.lean) assembles the four steps of sufficiency.

| Step | Where to look |
| --- | --- |
| 1. Correct one length at a time | [Reflection and insertion](BacherPrimePower/ReflectionSwitch.lean), [exchange](GridExchange.lean), [labeled edges](GridEdges.lean) |
| 2. Choose an axis | [Digits](GridDigits.lean), [labels](GridLabels.lean) |
| 3. Repair parity and allocate pairs of edges | [Slack](GridSlack.lean), [repair](GridParity.lean), [Hall](GridHall.lean), [allocation](GridAllocation.lean), [cells](GridCells.lean), [perimeter](GridPerimeter.lean), [partition](GridPartition.lean) |
| 4. Match each binary cube | [Signed flips](GridFlips.lean), [Gram matrix](GridGram.lean), [coefficients](GridCoefficients.lean), [cube](GridCube.lean) |

The graph definitions in [Restate](BacherPrimePower/Restate.lean) also
serve an earlier [semiprime proof](BacherPrimePower/Semiprime.lean).
Its argument for making at least half the holes consecutive adapts
[Hou, Hu and Wang](https://arxiv.org/abs/2612.18393), Lemmas 3.2 and 3.3.
The general construction uses only the three-hole insertion argument.
