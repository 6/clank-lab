# Lean proof

The project uses Lean 4.34.0 and Mathlib at commit
`5ed2965256430c3649e86755f9576b54eca72435`. `lean-toolchain`, `lakefile.toml`
and `lake-manifest.json` pin Lean and every dependency.

```sh
lake exe cache get
lake build
```

## Statements

| Paper | Lean | File |
|---|---|---|
| Theorem 1(a) | `PoissonSandpile.Grains.sustained_grains` | `Grains.lean` |
| Theorem 1(b) | `PoissonSandpile.Grains.limit` | `Grains.lean` |
| The same results in terms of toppling counts | `PoissonSandpile.sustained`, `PoissonSandpile.conjecture45` | `Challenge.lean` |
| The lower bound: a mean at which almost surely every site topples infinitely often is at least $d$ | `Sandpile.Lattice.lower` | `Lower.lean` |

`Point d` is `Fin d → ℤ`, and `neighbours x` lists the $2d$ points that differ
from `x` by one in one coordinate (`nb_mem`, `nb_nodup`). `Fires c x` is 1 if
the height `c x` is at least $2d$ and 0 otherwise. `balls A t` gives the heights
after `t` parallel steps from the initial heights `A`. Infinitely many topplings
at `x` means that `2*d ≤ balls A t x` for infinitely many `t`.

`means d` is the set of means at which this holds almost surely for every site,
under the product of Poisson laws. Lean gives an empty set the infimum 0, so
`limit` also states that `means d` is nonempty for all large $d$.

`Challenge.lean` counts the topplings at each site and never moves grains. The
theorem `odo` in `Grains.lean` shows that both descriptions give the same
process, and `io` shows that the count at a site is unbounded exactly when the
site topples infinitely often.

## Axioms

The build checks that the listed theorems of `Challenge.lean` and `Grains.lean`,
and the lower bound, use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. No cited theorem is assumed.

## Where the steps are

| Step | Files |
|---|---|
| Lower bound | `EdgeFlow`, `PoissonField`, `Lower` |
| Delay and activation order | `Delay`, `Closure` |
| Coupling with independent bits | `Tilt`, `Join`, `Coins`, `Transfer` |
| Tent functions | `Tents`, `Endpoints`, `TentBridge` |
| Clusters and repairs | `Packing`, `Locality`, `RepairBox`, `OnePass`, `PassSum`, `PassCost`, `Charges` |
| Connected slices | `Detour`, `Volume`, `Chart`, `Clipping`, `Connectivity` |
| Rare failures | `BitEvents`, `BitProduct`, `Adaptive`, `FlagTests`, `Unions`, `Recursion`, `AlmostSure` |
| Choice of scales | `Dyadic`, `Plan`, `GeometryPlan`, `ScaleProof`, `Setup` |
| Activation of blocks | `Hierarchy`, `Stage`, `Sweep`, `SweepRank`, `AxisScore`, `ReturnOrder`, `Assembly`, `Realize` |
| Conclusion | `Asymptotic`, `Morris`, `Challenge`, `Grains` |
