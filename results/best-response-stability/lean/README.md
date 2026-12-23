# Lean proof

The project uses Lean 4.34.0 and Mathlib at commit
`5ed2965256430c3649e86755f9576b54eca72435`. `lean-toolchain`, `lakefile.toml`
and `lake-manifest.json` pin Lean and every dependency.

```sh
lake exe cache get
lake build
```

## Statements

Theorems 1, 2 and 3 of the paper are `BestResponse.counterexample`,
`BestResponse.family` and `BestResponse.unstable_nearby` in `Challenge.lean`. That
file restates every definition they use.

| Paper | Lean |
|---|---|
| Best replies | `BR w`: probability vectors supported on the largest entries of `w` |
| Solution of the best-response dynamics | `Solution A B x y` |
| Equilibrium | `Equilibrium A B p q` |
| Lyapunov stable | `Stable A B p q` |
| Every solution is within ε of the equilibrium after a time T(ε) | `UniformlyAttracting A B p q` |
| Rescaled zero-sum game | `RescaledZeroSum A B` |

The row player's payoffs are the entries of `A *ᵥ y`, the column player's those of
`x ᵥ* B`. Paths are functions on all of `ℝ`, but only times `t ≥ 0` matter. The
path must be differentiable, with derivative in the inclusion, at almost every
`t > 0`. `dist` on `Fin n → ℝ` is the largest difference of coordinates.

Both stability notions quantify over all solutions. The theorem `rest` shows that
resting at the equilibrium is a solution. That a solution exists from every start
is a standard fact and is not formalized.

In Theorem 2 every pair of mixed strategies `p'`, `q'` within `δ` of `p`, `q` is the
equilibrium of a game with payoffs within `ε` of the explicit ones. In Theorem 3 only
the row player's payoffs and the column player's strategy change.

## Axioms

The build checks that the three theorems use no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. No cited theorem is assumed.

## Where the steps are

| Step | Files |
|---|---|
| Definitions | `Challenge`, `Setup` |
| Tools for absolutely continuous functions | `Basic` |
| Rates of the scores and the first decreasing function | `Decrease` |
| Comparisons of scores, and the definition of a crossing | `Order` |
| The second decreasing function; a crossing comes at once | `Start` |
| Forced play between ties | `Segment`, `Flow` |
| The lap from one crossing to the next | `Lap` |
| The return map, its conserved quantity, and no departure from the tied state | `Core` |
| Compactness: limits of rescaled solutions | `Passage` |
| Stability, attraction, uniqueness, and not a rescaled zero-sum game | `Stability` |
| The conditions on the payoffs, and games that satisfy them near the explicit one | `Core`, `Family` |
| Nearby games with an unstable equilibrium | `Unstable` |
| The three theorems | `Challenge` |
