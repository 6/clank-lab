# Checking the proof

Run `lake build` here with Elan. The project uses Lean 4.34.0 and its
standard library. It has no external Lake dependencies.

[Challenge.lean](Challenge.lean) defines a sandpile model on any finite
set of sites, the two transience classes, the question and the conjecture,
and proves every numbered statement of the paper.

| Paper | Lean |
| --- | --- |
| Theorem 1 | `Challenge.classes` |
| Corollary 2 | `Challenge.question` |
| Proposition 3 | `Challenge.additive` |
| Lemma 4 | `Challenge.process` |
| Lemma 5 | `Challenge.stabilization` |
| Lemma 6 | `Challenge.tests` |

The file ends with small tests of the definitions and a guard on the
axioms, which are `propext`, `Classical.choice` and `Quot.sound`.
[Delay.lean](Delay.lean) holds the six-site computation that the proofs
translate to.

Limits are stated with rational ε, and the constant in Corollary 2 is
rational. The case of a real constant follows, since any larger rational
constant works as well.
