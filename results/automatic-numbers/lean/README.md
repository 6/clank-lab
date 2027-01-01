# Checking the proof

With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from this directory.

```sh
lake exe cache get
lake build
```

The project uses Lean 4.34.0. The [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. The default build checks [Challenge.lean](Challenge.lean), which imports the proof, states the results with Mathlib's `Nat.digits`, `IsPrimePow` and `Real.ofDigits`, and tests two of the definitions on small cases. Its guards compare the axiom list of each theorem below with `propext`, `Classical.choice` and `Quot.sound`.

## From the paper to Lean

All names are in the namespace `Challenge`.

| Paper | Declaration | Conclusion |
| --- | --- | --- |
| Definition of a k-automatic sequence | `IsAutomatic` | The k-kernel is a finite set. |
| Codings (1) | `IsPrimeCoding` | A map applied to a tuple of automatic sequences over finite types, in distinct prime bases. |
| Class of numbers with digits (1) | `primeCodedReals b` | Values of `Real.ofDigits` on such digit sequences. |
| Sequence f_k | `lastDigitOne k hb` | The digit 1 or 0, by the last nonzero base-k digit. |
| Theorem 1(i) | `lastDigitOne_automatic` | The sequence is k-automatic. |
| Theorem 1(ii) | `lastDigitOne_not_primeCoded` | If k is not a prime power, the number is outside the class. |
| Theorem 1(iii) | `automaticReals_subset_iff` | The class contains all numbers in [0, 1] with k-automatic base-b digits if and only if k is a prime power. |
| Lemma 3 | `suffix_lemma` | Two integers that all the sequences fail to tell apart. |

Theorem 2 of the paper, that group cellular automata generate exactly this class, is cited and not formalized. No file here mentions cellular automata. Connecting step 1 applies Theorem 2 and is outside the Lean proof.

## Files

| File | Contents |
| --- | --- |
| [Core.lean](Core.lean) | Primes, congruences and the pigeonhole principle |
| [Automatic.lean](Automatic.lean) | Finite kernels, codings and base-b expansions |
| [MasterLemma.lean](MasterLemma.lean) | The proof of Lemma 3 |
| [Dichotomy.lean](Dichotomy.lean) | A general theorem on last nonzero digits and the proof of Theorem 1 |
| [Bridge.lean](Bridge.lean) | Agreement of the proof's own definitions with Mathlib's |
| [Challenge.lean](Challenge.lean) | The statements |

The first four files don't use Mathlib and have their own definitions, which the last two convert. The Lean proof of Theorem 1(ii) goes through the general theorem in `Dichotomy.lean`, which that file calls Theorem 2. The paper proves only the case it needs. Theorem 1(ii) is about the real number, so both proofs also show that its base-b expansion is unique.
