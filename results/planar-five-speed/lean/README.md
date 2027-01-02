# Scope of the Lean checks

Run `lake exe cache get` and `lake build` in this directory.
The full five-body theorem has a written proof. [Challenge.lean](Challenge.lean)
checks a conditional version and guards the axiom lists for 27 statements.
Only propositional extensionality, classical choice and quotient soundness
are used. There is no axiom asserting any section estimate.

[Reduction](Planar/Reduction.lean) defines the centered positions and
velocities by their first four components, recovers the fifth body by the
mass constraint and states the differential equations. A speed witness
occurs on an ordinary trajectory through the starting point, within the
two-sided time window. The Euclidean speed uses the square root of the sum
of the two squared components.

[Stops](Planar/Stops.lean) assumes that a cover by three families exists,
that the early family splits into three pieces with specified bounds,
and that the initial failures and the bins of the wide family have the
specified bounds. The implication uses [Boxes](Planar/Boxes.lean) for the
sum and [Reduction](Planar/Reduction.lean) for the powers and logarithms.
[Levels](Planar/Levels.lean) deduces the bounds at every level given
an open enlargement of the events, bounded ranges and the cutoff
integration hypotheses of [Slabs](Planar/Slabs.lean).

The written proof constructs the cover, establishes the full section
estimates and supplies the flow and coarea hypotheses. In particular
the formal implication does not prove their applicability. Local checks
include the invariant identities, estimates for straight paths, the
translated product estimate of Lemma 2 and a concavity estimate for
the remaining binary. [Audit](Planar/Audit.lean) lists the statements.
