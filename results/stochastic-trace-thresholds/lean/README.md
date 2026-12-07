# The trace threshold in Lean

Install Elan, then run the following in this directory.

```sh
lake exe cache get $(awk '/^import Mathlib/{print $2}' *.lean | sort -u)
lake build
```

The toolchain pins Lean 4.34.0, and the Lake manifest pins Mathlib and its dependencies. The first command fetches compiled dependencies for the imports. Allow several minutes for that cache and under a minute to compile the local proofs.

[Challenge.lean](Challenge.lean) defines `SymDSSpec b A` with Mathlib's transpose, matrix-vector product and characteristic polynomial. It requires nonnegative entries, symmetry, row sums one and the polynomial below. Symmetry implies that column sums are one as well. An order-five example in the same file specializes the theorem to two negative and two zero eigenvalues at the exact threshold. In both statements the list has one positive entry and the other entries are the negatives of the weights.

```math
\det(X I-A)=(X-1)\prod_j(X+b_j).
```

- `realization_at_threshold` takes a list of `n` nonnegative weights and constructs a matrix of order `n + 1`. The trace hypothesis is inclusive and depends on whether the matrix order is even or odd.
- `failure_below_odd_threshold` takes an odd order `m + 2` and any trace from zero inclusive to the threshold exclusive. It produces a list with that trace and proves that no such matrix exists.
- [Sharp.lean](Sharp.lean) proves the combined theorem `Suleimanova.sharp_stochastic_spectrum` with both stochastic sums stated explicitly. The build verifies that this theorem and the two challenge statements depend only on `propext`, `Classical.choice` and `Quot.sound`.

[Even.lean](Even.lean) proves the centered constant-diagonal construction by induction. [Rotation.lean](Rotation.lean) supplies the prescribed diagonal entry and the equalization of the others. [Spectrum.lean](Spectrum.lean) connects orthonormal eigenvectors to the characteristic polynomial in both directions, including zero roots and multiplicities. [ReplayExample.lean](ReplayExample.lean) checks the interpolation step for the weights $-2,4$ at the interior value $1$.
