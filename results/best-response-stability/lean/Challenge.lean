import Family
import Unstable

/-!
# Stable interior equilibria in games that are not zero-sum

This file restates every definition the three theorems need, so it can be read on its own.
Strategies are vectors `Fin n → ℝ`, and `dist` is the maximum of the coordinate differences.
-/

open MeasureTheory Filter Topology
open scoped Matrix

namespace BestResponse

variable {m n : ℕ}

/-- A mixed strategy is a probability vector. -/
def Mixed (x : Fin n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- Best replies: the mixed strategies supported on the actions of maximal payoff. -/
def BR (payoff : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {r | Mixed r ∧ ∀ i, r i ≠ 0 → ∀ j, payoff j ≤ payoff i}

/-- A solution of the best-response dynamics `x' ∈ BR(y) - x`, `y' ∈ BR(x) - y` on `[0, ∞)`:
an absolutely continuous path of mixed strategies satisfying the inclusion at almost every time.
The row player's payoffs are `A y`, the column player's are `xᵀ B`. -/
def Solution (A B : Matrix (Fin m) (Fin n) ℝ) (x : ℝ → Fin m → ℝ) (y : ℝ → Fin n → ℝ) : Prop :=
  (∀ T ≥ 0, (∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T) ∧
    ∀ j, AbsolutelyContinuousOnInterval (fun t => y t j) 0 T) ∧
  (∀ t ≥ 0, Mixed (x t) ∧ Mixed (y t)) ∧
  ∀ᵐ t, 0 < t → (∃ r ∈ BR (A *ᵥ y t), HasDerivAt x (r - x t) t) ∧
    ∃ s ∈ BR (x t ᵥ* B), HasDerivAt y (s - y t) t

/-- Nash equilibrium. -/
def Equilibrium (A B : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  p ∈ BR (A *ᵥ q) ∧ q ∈ BR (p ᵥ* B)

/-- Lyapunov stability, over all solutions. -/
def Stable (A B : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, Solution A B x y → dist (x 0) p < δ → dist (y 0) q < δ →
    ∀ t ≥ 0, dist (x t) p < ε ∧ dist (y t) q < ε

/-- Every solution from every start converges to `(p, q)`, at a rate that does not depend on
the solution. -/
def UniformlyAttracting (A B : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  ∀ ε > 0, ∃ T : ℝ, ∀ x y, Solution A B x y → ∀ t ≥ T, dist (x t) p < ε ∧ dist (y t) q < ε

/-- Rescaled zero-sum: `a i j = d i j + u j` and `b i j = c * d i j + v i` with `c < 0`. -/
def RescaledZeroSum (A B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ c < 0, ∃ (d : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ),
    ∀ i j, A i j = d i j + u j ∧ B i j = c * d i j + v i

/-- The row player's payoffs. -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![70, 35, 128; 0, 1400, 0; 0, 0, 210]
/-- The column player's payoffs. -/
def B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 480, 464; 0, 0, 5; 150, 0, 0]
/-- The row player's equilibrium strategy. -/
noncomputable def p : Fin 3 → ℝ := ![5/37, 16/37, 16/37]
/-- The column player's equilibrium strategy. -/
noncomputable def q : Fin 3 → ℝ := ![307/629, 42/629, 280/629]

theorem solution_iff {A B : Matrix (Fin m) (Fin n) ℝ} {x y} :
    Solution A B x y ↔ HofbauerBR.IsBRSolution A B x y :=
  ⟨fun h => ⟨fun T hT => (h.1 T hT).1, fun T hT => (h.1 T hT).2, fun t ht => (h.2.1 t ht).1,
    fun t ht => (h.2.1 t ht).2, h.2.2⟩,
   fun h => ⟨fun T hT => ⟨h.acx T hT, h.acy T hT⟩, fun t ht => ⟨h.memx t ht, h.memy t ht⟩, h.incl⟩⟩

/-- The explicit game in the coordinates of the proof. -/
def g₀ : HofbauerBR.Payoffs :=
  { a := 70, α := 35, L := 1400, β := 128, e := 480, f := 464, C := 150 }

theorem A_eq : A = HofbauerBR.rowM g₀ := rfl
theorem B_eq : B = HofbauerBR.colM g₀ := rfl

instance : HofbauerBR.Near g₀ := by constructor <;> norm_num [g₀]

noncomputable instance : HofbauerBR.Fit g₀ := by
  refine { φ := 2/15, ρ := 16/5, s3 := 8/15, s4 := 232/75, m := -317119/170520, K := 1447/1911,
           J := 1447/735, B := 2/39, B' := -117367/170520,
           eρ := ?_, es4 := ?_, es3 := ?_, r1 := ?_, r2 := ?_, r3 := ?_, eK := ?_, eJ := ?_, eB := ?_,
           eB' := ?_, one := ?_, em := ?_, hm := ?_, hK := ?_, hJ := ?_, hB := ?_, hB' := ?_ } <;>
    norm_num [g₀]

theorem centre : HofbauerBR.Centre g₀ p q := by
  refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [p]
  · norm_num [p, Fin.sum_univ_three]
  · fin_cases i <;> norm_num [q]
  · norm_num [q, Fin.sum_univ_three]
  all_goals norm_num [p, q, g₀]

/-- What the proof gives for each game that satisfies the exact conditions. -/
theorem of_fit {g : HofbauerBR.Payoffs} [HofbauerBR.Near g] [HofbauerBR.Fit g]
    {p' : Fin 3 → ℝ} {q' : Fin 3 → ℝ} (E : HofbauerBR.Centre g p' q') :
    Equilibrium (HofbauerBR.rowM g) (HofbauerBR.colM g) p' q' ∧
    (∀ p'' q'', Equilibrium (HofbauerBR.rowM g) (HofbauerBR.colM g) p'' q'' →
      p'' = p' ∧ q'' = q') ∧
    Stable (HofbauerBR.rowM g) (HofbauerBR.colM g) p' q' ∧
    UniformlyAttracting (HofbauerBR.rowM g) (HofbauerBR.colM g) p' q' ∧
    ¬ RescaledZeroSum (HofbauerBR.rowM g) (HofbauerBR.colM g) := by
  refine ⟨HofbauerBR.equilibrium E, fun _ _ h => HofbauerBR.unique E h, ?_, ?_,
    HofbauerBR.not_rescaled⟩
  · simp only [Stable, solution_iff]; exact HofbauerBR.stable E
  · simp only [UniformlyAttracting, solution_iff]; exact HofbauerBR.attracting E

/-- **Main theorem.** The game `(A, B)` has exactly one equilibrium `(p, q)`. It is completely
mixed, Lyapunov stable and uniformly attracting, and `(A, B)` is not a rescaled zero-sum game. -/
theorem counterexample :
    Equilibrium A B p q ∧ (∀ p' q', Equilibrium A B p' q' → p' = p ∧ q' = q) ∧
    (∀ i, 0 < p i) ∧ (∀ j, 0 < q j) ∧
    Stable A B p q ∧ UniformlyAttracting A B p q ∧ ¬ RescaledZeroSum A B := by
  obtain ⟨h1, h2, h3⟩ := of_fit centre
  refine ⟨h1, h2, fun i => ?_, fun j => ?_, h3⟩
  · fin_cases i <;> norm_num [p]
  · fin_cases j <;> norm_num [q]

/-- **The family.** Every pair of mixed strategies near `(p, q)` is the only equilibrium of a game
near `(A, B)` with the same properties. -/
theorem family (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ p' q' : Fin 3 → ℝ, Mixed p' → Mixed q' →
    dist p' p < δ → dist q' q < δ → ∃ A' B' : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, |A' i j - A i j| < ε ∧ |B' i j - B i j| < ε) ∧
      Equilibrium A' B' p' q' ∧ (∀ p'' q'', Equilibrium A' B' p'' q'' → p'' = p' ∧ q'' = q') ∧
      (∀ i, 0 < p' i) ∧ (∀ j, 0 < q' j) ∧
      Stable A' B' p' q' ∧ UniformlyAttracting A' B' p' q' ∧ ¬ RescaledZeroSum A' B' := by
  obtain ⟨δ, hδ, H⟩ := HofbauerBR.exists_fit hε
  refine ⟨min δ (1/100), by positivity, fun p' q' hp hq dp dq => ?_⟩
  obtain ⟨φ, ρ, s3, s4, a, G, h0, E⟩ := H p' q' hp hq (dp.trans_le (min_le_left _ _))
    (dq.trans_le (min_le_left _ _))
  have := G.near
  let _ := G.fit h0
  obtain ⟨h1, h2, h3⟩ := of_fit E
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := G.close
  refine ⟨_, _, fun i j => ?_, h1, h2, fun i => ?_, fun j => ?_, h3⟩
  · fin_cases i <;> fin_cases j <;> simp [HofbauerBR.rowM, HofbauerBR.colM, A, B] <;>
      first | exact hε | exact ⟨hε, hε⟩ | (constructor <;> assumption)
  · have := abs_lt.1 ((dist_le_pi_dist p' p i).trans_lt (dp.trans_le (min_le_right _ _)))
    fin_cases i <;> norm_num [p] at this ⊢ <;> linarith [this.1]
  · have := abs_lt.1 ((dist_le_pi_dist q' q j).trans_lt (dq.trans_le (min_le_right _ _)))
    fin_cases j <;> norm_num [q] at this ⊢ <;> linarith [this.1]

/-- **Stability is not robust.** There are games `(A', B)` arbitrarily close to `(A, B)` with a
completely mixed equilibrium `(p, q')` near `(p, q)` that is not Lyapunov stable. -/
theorem unstable_nearby (ε : ℝ) (hε : 0 < ε) : ∃ (A' : Matrix (Fin 3) (Fin 3) ℝ) (q' : Fin 3 → ℝ),
    (∀ i j, |A' i j - A i j| < ε) ∧ dist q' q < ε ∧
    Equilibrium A' B p q' ∧ (∀ j, 0 < q' j) ∧ ¬ Stable A' B p q' := by
  have h1 : ∀ᶠ μ in 𝓝 (1:ℝ), ∀ i j, |HofbauerBR.Amu μ i j - A i j| < ε :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      Metric.tendsto_nhds.1 (HofbauerBR.Amu_tendsto i j) ε hε
  have h2 : ∀ᶠ μ in 𝓝 (1:ℝ), dist (HofbauerBR.qm μ) q < ε :=
    Metric.tendsto_nhds.1 (tendsto_pi_nhds.2 HofbauerBR.qm_tendsto) ε hε
  have h3 : ∀ᶠ μ in 𝓝[<] (1:ℝ), 0 < μ :=
    nhdsWithin_le_nhds (eventually_gt_nhds one_pos)
  obtain ⟨μ, ⟨⟨a, b⟩, m0⟩, m1⟩ := ((((h1.and h2).filter_mono nhdsWithin_le_nhds).and h3).and
    self_mem_nhdsWithin).exists
  refine ⟨HofbauerBR.Amu μ, HofbauerBR.qm μ, a, b, HofbauerBR.mu_equilibrium m0 m1,
    HofbauerBR.qm_pos m0 m1, ?_⟩
  simp only [Stable, solution_iff]; exact HofbauerBR.not_stable m0 m1

/-- The solution class is not empty: resting at the equilibrium is a solution. -/
theorem rest : Solution A B (fun _ => p) (fun _ => q) :=
  solution_iff.2 (HofbauerBR.rest_isBRSolution (HofbauerBR.equilibrium centre))

end BestResponse

/-- info: 'BestResponse.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BestResponse.counterexample

/-- info: 'BestResponse.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BestResponse.family

/-- info: 'BestResponse.unstable_nearby' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BestResponse.unstable_nearby
