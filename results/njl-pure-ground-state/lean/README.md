# Lean statements

Run `lake exe cache get` and then `lake build` in this directory. The toolchain is Lean 4.34.0, and the Lake manifest pins Mathlib at `5ed2965256430c3649e86755f9576b54eca72435`. The build treats warnings as errors and checks that the theorems below use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Paper.lean](Paper.lean) states and proves every numbered result of the [paper](../paper/paper.pdf) for the model itself. The names below are in the namespace `NJL.Paper`.

| Paper | Lean theorem | Form in Lean |
| --- | --- | --- |
| Theorem 1(a) | `main_a` | Hypothesis `gk`: inequality (4.1) of Goto and Koma for $`\lvert\kappa\rvert/g\le\alpha_0`$ |
| Theorem 1(b) | `main_b` | Hypothesis `gk` |
| Lemma 2 | `domination` | A positive element is written $`D^*D`$, and $K^2=81$ |
| Lemmas 3 and 9 | `face` | One theorem for both |
| Proposition 4 | `component_means` | Hypothesis `order`: inequality (4.1) at one pair of parameters |
| Lemma 5 | `orbit` | A product is a finite word in the four symmetries |
| Lemma 6 | `three_rotations` | Positive elements as in Lemma 2, and $K^4=81^2$ |
| Lemma 7 | `scalar_means` | The second form in the lemma, with expectation values |
| Lemma 8 | `evolution` | As stated |
| Lemma 10 | `ergodic` | As stated |

`not_vacuous` shows that the trial states have limits and that every limit has a decomposition into pure states.

## The hypothesis

`OrderBound α₀` says that for every $g>0$ and every real $\kappa$ with $`\lvert\kappa\rvert/g\le\alpha_0`$ there is a constant $c>0$ such that, on every large enough torus, the zero-temperature expectation of the square of the average of $S_1$ is greater than $c$. This is the first of the two equal quantities in inequality (4.1), and it is the only hypothesis taken from elsewhere. The same `α₀` occurs in the conclusion.

## Definitions to compare with the paper

- [Fock.lean](Fock.lean) defines the fermion operators on Fock space and proves the anticommutation relations.
- [Model.lean](Model.lean) defines `Quasilocal` by specializing `Representation` to the lattice, Dirac and flavor modes of the model. The equation `incl_field` identifies the images of the fields with the annihilation operators `Fock.a` on Fock space. The fermion algebra `CAR` is a C\*-algebra with an injective \*-homomorphism `incl` to the operators on Fock space, whose range is the norm closure of the polynomials in the annihilation operators and their adjoints, and an element `field m` sent to each annihilation operator. These data are unique up to isomorphism. The file constructs these data as `operatorAlgebra` and makes that choice opaque as `quasilocal`, so proofs can use only the listed properties. The file also defines the Dirac and Pauli matrices, the fields, the Hamiltonian with its antiperiodic sign, states, ground states, pure states, the averages over cubes and the Gibbs states of the torus.
- [Vacuum.lean](Vacuum.lean) defines the trace on the lowest eigenspace as a state of the whole algebra and proves that it is the limit of the Gibbs states at temperature zero.
- [Trial.lean](Trial.lean) defines the trial states.
- [Ground.lean](Ground.lean) defines the test functions (`Negative`) used for tested states.

[Challenge.lean](Challenge.lean) writes out Theorem 1 with its hypothesis and conclusion in full and tests some of the definitions. [AxiomChecks.lean](AxiomChecks.lean) holds the axiom checks.

## Outside Lean

- The proof of inequality (4.1), which is Goto and Koma's.
- The comparison of these definitions with the model in their paper.
- The remarks after Theorem 1 on how a flavor rotation and parity act on the two means.
- The description of ground states by a nonnegative generator of time translations. The proof of Theorem 1 does not need it.
