# Checking the finite Potts estimates

Run `lake build` here with elan. The project pins Lean 4.34.0 and uses its standard library. There is no external package cache to fetch.

Read [Challenge.lean](Challenge.lean) alongside Lemma 1 of the paper. The two examples check the types after unfolding the mass and event definitions. Three small tests check the number of worlds, negative periodic reduction and lattice distance. The axiom guards allow exactly `propext`, `Classical.choice` and `Quot.sound` for each result.

* [Route.lean](Route.lean) defines the periodic enumeration, paths, rim, trees and events. Odds are positive numerator and denominator pairs.
* [MoveProof.lean](MoveProof.lean) proves `Potts.FlowTest.wired`. The strict comparison of odds enters through [Rim.lean](Rim.lean).
* [Leaf.lean](Leaf.lean) proves `Potts.FlowTest.leaf_bound`. For any given height and lower bound on the size, one torus works for every list of leaves. The proof requires a small wired box at the specified odds and the elementary lower bound on the opening parameter. It does not assume percolation at any smaller parameter.

The pressure comparison in [StarPressure.lean](StarPressure.lean) is a finite ingredient in the path estimate. The proof of a pressure-derivative jump for the limiting model is in the paper.
