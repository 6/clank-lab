# Lean statement and assumptions

Use Lean 4.34.0 and run `lake build` here. [Challenge.lean](Challenge.lean) gives the quantified statement. [Reduction.lean](Reduction.lean) defines adjacency, a jump, a finite play and a connected simple board. [Extensions.lean](Extensions.lean) defines the two geometric hypotheses.

The theorem assumes that the host has a spanning tree of star-product tiles at every starting hole and that the four-row windows of the pump can be placed for every prescribed edge. Sections 2–3 of the paper construct those objects. Appendix B identifies their formal inputs. Lean checks the finite moves, the thin case, the mixed-fiber argument, gluing, scheduling and induction. The conditional headline declaration uses `propext`, `Classical.choice` and `Quot.sound`. The project checks that list at build time.

[TableProofs.lean](TableProofs.lean) contains plays for each of the 114 ordered base edges and exact computations for eight rows. An independent Python program checks the representative moves directly on bitsets. [Replay instructions](../checks/README.md)
