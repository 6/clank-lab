# Lean proof

The project pins Lean and Mathlib in the standard Lake files. Follow the [build commands](../README.md#check-it) to compile the proof and check the statements.

[Challenge.lean](Challenge.lean) spells out the count of words of length $L$ over Fin q in terms of lists, overlapping factor counts, and concatenation of copies of a nonempty root. Its theorem proves rationality of the count series at zero and the limiting share along lengths divisible by the exponent.

[HuovaSaarelaCounting.lean](HuovaSaarelaCounting.lean) combines the finite transfer, Euler trail criterion, and residue limit. The default build checks the challenge, small examples, and the axiom guards. The headline theorems depend on propext, Classical.choice, and Quot.sound.
