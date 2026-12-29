# Guide to the Lean proof

[Challenge.lean](Challenge.lean) spells out a winning strategy and states Theorem 1. In [PlainGame.lean](PlainGame.lean) a history lists Maker's moves, newest first. The strategy returns a set of unordered pairs. It must take all available edges if fewer than the bias remain. A win excludes a Maker triangle after every legal history.

* [StarWinsDefs.lean](StarWinsDefs.lean) defines `StarGame.BreakerWins`. [StarDone.lean](StarDone.lean) proves `breaker_wins_all` for every real β above 2 and all sufficiently large n when q² ≥ βn. It proves the required partition using [RegularCut.lean](RegularCut.lean). The formal proof makes its own parameter choices.
* [MakerWins.lean](MakerWins.lean) proves `maker_wins` when (2q + 3)² < 8(n − 1).
* [Threshold.lean](Threshold.lean) combines the bounds in `StarGame.threshold` and proves convergence of the least winning bias divided by √n in `StarGame.bias_tendsto`.
* [MIneq.lean](MIneq.lean) proves `TheoremM.G_nonneg` from Appendix E. [MBoxSound.lean](MBoxSound.lean) proves the subdivision test sound and [MBoxRuns.lean](MBoxRuns.lean) checks the boxes.

Run `lake exe cache get` and `lake build` here. The project pins Lean 4.34.0 and Mathlib. The build checks the declarations in [StarDoneAudit.lean](StarDoneAudit.lean), [MakerWinsAudit.lean](MakerWinsAudit.lean) and [ThresholdAudit.lean](ThresholdAudit.lean) against exactly `propext`, `Classical.choice` and `Quot.sound`.
