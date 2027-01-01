# Lean proof: almost every orbit is global when three exponents are negative

Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The package has no `sorry`
and no axiom of its own. `#print axioms` gives `propext`, `Classical.choice` and `Quot.sound` for
all three statements below.

Run `lake exe cache get` and then `lake build`. The build prints the axioms in
[Main.lean](NBody/Main.lean) and [Corollary.lean](NBody/Corollary.lean).

## What is proved

| Paper | Lean | File |
| --- | --- | --- |
| `thm:main` | `NBody.almost_every_motion_global` | [Main.lean](NBody/Main.lean) |
| `lem:volume` | `NBody.volume_bound` | [Lemma.lean](NBody/Lemma.lean) |
| `cor:five` | `NBody.corollary_one` | [Corollary.lean](NBody/Corollary.lean) |

**`almost_every_motion_global`.** Let N ≥ 4, d ≥ 2, 0 < α < 2, and take any positive masses. If
max(e₁, e₂, e₃) < 0, then for Lebesgue almost every (q, p) in (ℝᵈ)ᴺ × (ℝᵈ)ᴺ there are q(t), p(t)
with those initial values, defined for all real t, with distinct positions at every time and
satisfying Hamilton's equations for H = Σ |pᵢ|²/(2mᵢ) − Σ_{i<j} mᵢmⱼ|qᵢ−qⱼ|^(−α).

- The equations are stated with Mathlib's gradient of `hamiltonian` in one position or one momentum.
  [Hamilton.lean](NBody/Hamilton.lean) proves that these gradients exist at distinct positions and
  computes them.
- `exponent₁`, `exponent₂`, `exponent₃` are the paper's e₁, e₂, e₃ with σ = 2/α, m = N−3,
  E_m = `rankSum d (N-3)` and g = min(m+1, d).
- Two examples at the end of Main.lean check that the hypothesis holds for (N, d, α) = (4, 3, 1)
  and (5, 4, 1).

**`volume_bound`.** For every d, k and H₀ > 0 there is one C ≥ 0 such that, for all positive Rᵢ and V
and every real d×d matrix a, the set |Xᵢ| ≤ Rᵢ, |Pᵢ| ≤ V, ‖Σ XᵢPᵢᵀ − PᵢXᵢᵀ − a‖ ≤ H₀ has volume at
most C ∏ (RᵢV)^min(i,d). The norm is the Frobenius norm. Any other norm on matrices changes only C.

**`corollary_one`.** For any positive masses the same almost-everywhere conclusion holds
in four cases, in the order printed in Corollary 1. They are five Newtonian bodies in any
dimension d ≥ 4, four Newtonian bodies in any dimension d ≥ 2, and in dimension three
five bodies with 0 < α < 10/11 and six bodies with 0 < α < 10/17.

## What is not proved here

- Uniqueness of the solution, which the statement does not claim.
- A separate estimate for every real speed scale. `total_integral`
  in [Forward.lean](NBody/Forward.lean) proves the version the argument uses, for the costs at the
  speeds v = 2ⁿ⁺¹.

## Where the proof differs from the paper

- The proof of `lem:volume` is by induction on the dimension
  ([Volume.lean](NBody/Volume.lean)) instead of Gram–Schmidt.
- An orthonormal basis adapted to the close pairs ([Frame.lean](NBody/Frame.lean),
  [Chart.lean](NBody/Chart.lean)) replaces the choice of Jacobi coordinates.
- The proof uses velocities. The last step changes to momenta.

## Credit and license

The occupation inequality and the treatment of stopping times come from the Lean development of Tanaka,
[truth-mines](https://github.com/tomato414941/truth-mines), folder `TruthMines/FiveBody`, commit
`9f9652c82d9f9f5f19ca53dad8251969f47bb5d0`, which proves the case of five Newtonian bodies in ℝ³.
It is under the MIT license, copied in [LICENSE-truth-mines](LICENSE-truth-mines).

These files are Tanaka's files of the same name, adapted to any dimension and to the power α, with the
angular momentum as a bilinear form: BinaryStop, Binding, BothDirections (with TwoSided), Change,
Conserved, Continuation, Convergence, Guard, Joining, Kernel, Lifetime, LimitVolume, LocalError,
LocalSolution, NewtonField, NewtonOccupation, Occupation, PairDynamics, Parameters, Payment,
Propagation, Reduction, Splitting, StepBound, Stopping, Tides, Tracking, TripleStop, Vanishing and
VolumeFlow. Null follows CollisionPass and CollisionNull. The Taylor bounds for a real power in Kernel
are new.

The remaining files are new: the volume lemma (Polar, Split, Volume, Lemma), the volumes of the regions
(Window, Outer, Frame, Chart, Region, Count, Cells, Exponents), the covering by regions (Tight, Shares,
Select, Cover), the sum over distances (Forward, Costs) and the final statements (Hamilton, Main, Corollary).

The adaptation and the new files were produced by AI models, working under the author's direction.
