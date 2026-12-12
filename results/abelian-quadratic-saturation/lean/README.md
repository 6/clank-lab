# Formal statement and proof

`AbelianSaturation.exists_word_bound` proves that some word `w : ℕ → Fin 1025` satisfies `n ^ 2 ≤ (16 * 2 ^ 1024 + 68) * (windowVectors w a n).card` for all `a` and `n`. Here `windowVectors w a n` is the set of Parikh vectors of the nonempty factors of the length-`n` window starting at `a`. `AbelianSaturation.exists_quadraticallySaturated` gives the same word with some positive constant. The definitions are written out in [Challenge.lean](Challenge.lean), and the connection to the proof's own count is in [Audit.lean](Audit.lean).

| File | Contents |
|---|---|
| [Saturation.lean](Saturation.lean) | Letter counts, separation, and the Cauchy–Schwarz step from collision energy to distinct vectors |
| [Energy.lean](Energy.lean) | The collision bound for separated words |
| [Coins.lean](Coins.lean) | The binomial point-mass bound and counting of near collisions |
| [Sites.lean](Sites.lean) | Allocated sites, periodicity and reserve positions at one scale |
| [Stage.lean](Stage.lean) | Existence of a periodic extension at one scale |
| [Problem99.lean](Problem99.lean) | The limit word and the bound for the proof's count |
| [Challenge.lean](Challenge.lean) | The statement's definitions |
| [Audit.lean](Audit.lean) | The final theorems and their axiom guards |

With Git and Elan installed, run `lake exe cache get` and then `lake build` in this folder. The project pins Lean 4.34.0 in `lean-toolchain` and Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435` in `lake-manifest.json`. `Audit.lean` is part of the default build, and its `#guard_msgs` checks fail the build unless both final theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
