import Mathlib

/-! Global solutions of a planar system that start on a compact invariant set. -/

open Set Filter Topology

namespace AlgebraicLimitCycles

/-- `γ` solves the autonomous system `γ' = X(γ)` for all time. -/
def IsSolution (X : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, HasDerivAt γ (X (γ t)) t

theorem IsSolution.continuous {X : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} (h : IsSolution X γ) :
    Continuous γ :=
  continuous_iff_continuousAt.2 fun t => (h t).continuousAt

theorem IsSolution.shift {X : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} (h : IsSolution X γ) (s : ℝ) :
    IsSolution X (fun t => γ (t + s)) := by
  intro t
  have h1 := (h (t + s)).scomp t ((hasDerivAt_id t).add_const s)
  simpa [Function.comp_def] using h1

/-- A real function with `g' = k g` is `g 0` times an exponential. -/
theorem real_linear {g k : ℝ → ℝ} (hk : Continuous k) (hg : ∀ t, HasDerivAt g (k t * g t) t)
    (t : ℝ) : g t = g 0 * Real.exp (∫ s in (0 : ℝ)..t, k s) := by
  have hI : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, k s) (k t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
  have hd : ∀ t, HasDerivAt (fun t => g t * Real.exp (-∫ s in (0 : ℝ)..t, k s)) 0 t := by
    intro t
    have := (hg t).mul ((hI t).neg.exp)
    convert this using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add]
  simp

/-- The same for a complex function. -/
theorem complex_linear {g k : ℝ → ℂ} (hk : Continuous k) (hg : ∀ t, HasDerivAt g (k t * g t) t)
    (t : ℝ) : g t = g 0 * Complex.exp (∫ s in (0 : ℝ)..t, k s) := by
  have hI : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, k s) (k t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt
  have hd : ∀ t, HasDerivAt (fun t => g t * Complex.exp (-∫ s in (0 : ℝ)..t, k s)) 0 t := by
    intro t
    have := (hg t).mul ((hI t).neg.cexp)
    convert this using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Complex.exp_add]
  simp

/-- A bounded Lipschitz field has a solution for all time through every point. -/
theorem exists_solution_of_lipschitz {Y : ℝ × ℝ → ℝ × ℝ} {L : NNReal} (hL : LipschitzWith L Y)
    {M : NNReal} (hM : ∀ p, ‖Y p‖ ≤ M) (p : ℝ × ℝ) : ∃ γ, γ 0 = p ∧ IsSolution Y γ := by
  have key : ∀ n : ℕ, ∃ α : ℝ → ℝ × ℝ, α 0 = p ∧
      ∀ t ∈ Ioo (-(n + 1 : ℝ)) (n + 1), HasDerivAt α (Y (α t)) t := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h0 : (0 : ℝ) ∈ Icc (-(n + 1 : ℝ)) (n + 1) := ⟨by linarith, hn.le⟩
    have hP : IsPicardLindelof (fun _ : ℝ => Y) (⟨0, h0⟩ : Icc (-(n + 1 : ℝ)) (n + 1)) p
        (M * ⟨n + 1, hn.le⟩) 0 M L :=
      { lipschitzOnWith := fun _ _ => hL.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hM x
        mul_max_le := by
          have : max ((n + 1 : ℝ) - 0) (0 - -(n + 1 : ℝ)) = n + 1 := by simp
          change (M : ℝ) * max ((n + 1 : ℝ) - 0) (0 - -(n + 1 : ℝ)) ≤ (M : ℝ) * (n + 1 : ℝ) - 0
          rw [this, sub_zero] }
    obtain ⟨α, hα0, hα⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α hα0 hα using key
  have agree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Ioo (-(m + 1 : ℝ)) (m + 1), α m t = α n t := by
    intro m n hmn t ht
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => Y) (s := fun _ => univ) (K := L)
      (t₀ := 0) (fun _ _ => hL.lipschitzOnWith) ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      (fun s hs => ⟨hα m s hs, trivial⟩)
      (fun s hs => ⟨hα n s ⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩)
      (by rw [hα0, hα0]) ht
  refine ⟨fun t => α ⌈|t|⌉₊ t, by simp [hα0], fun t => ?_⟩
  set N := ⌈|t|⌉₊ + 1 with hN
  have htN : |t| < (N : ℝ) := by
    have := Nat.le_ceil |t|
    push_cast [hN]; linarith
  have ht : t ∈ Ioo (-(N + 1 : ℝ)) (N + 1) := by
    have := abs_lt.1 htN
    constructor <;> linarith [this.1, this.2]
  have hev : (fun s => α ⌈|s|⌉₊ s) =ᶠ[𝓝 t] α N := by
    have : ∀ᶠ s : ℝ in 𝓝 t, |s| < (N : ℝ) := (continuous_abs.tendsto t).eventually_lt_const htN
    filter_upwards [this] with s hs
    refine agree _ _ (Nat.ceil_le.2 hs.le) s ?_
    have h1 := Nat.le_ceil |s|
    have h2 := abs_le.1 h1
    constructor <;> linarith [h2.1, h2.2]
  have := (hα N t ht).congr_of_eventuallyEq hev
  have e : α N t = α ⌈|t|⌉₊ t := hev.self_of_nhds.symm
  rwa [e] at this

/-- Uniqueness for a `C¹` field. -/
theorem solution_unique {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ 1 X) {γ η : ℝ → ℝ × ℝ}
    (hγ : IsSolution X γ) (hη : IsSolution X η) (h : γ 0 = η 0) : γ = η := by
  have hclosed : IsClosed {t | γ t = η t} := isClosed_eq hγ.continuous hη.continuous
  have hopen : IsOpen {t | γ t = η t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨L, s, hs, hL⟩ := hX.contDiffAt.exists_lipschitzOnWith (x := γ t)
    refine ODE_solution_unique_of_eventually (v := fun _ => X) (s := fun _ => s) (K := L)
      (.of_forall fun _ => hL) ?_ ?_ ht
    · filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds hs] with u hu
      exact ⟨hγ u, hu⟩
    · have hs' : s ∈ 𝓝 (η t) := by rw [← show γ t = η t from ht]; exact hs
      filter_upwards [hη.continuous.continuousAt.preimage_mem_nhds hs'] with u hu
      exact ⟨hη u, hu⟩
  have := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h⟩
  funext t
  exact (this ▸ mem_univ t : t ∈ {t | γ t = η t})

/-- Two solutions that agree at two possibly different times are translates. -/
theorem solution_translate {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ 1 X) {γ η : ℝ → ℝ × ℝ}
    (hγ : IsSolution X γ) (hη : IsSolution X η) {a b : ℝ} (h : γ a = η b) (t : ℝ) :
    γ (t + a) = η (t + b) :=
  congrFun (solution_unique hX (hγ.shift a) (hη.shift b) (by simpa using h)) t

/-- If `f` is multiplied along the flow by a continuous factor, and the zeros of `f` in a compact
set `R` are interior to `R`, then a solution through each such zero exists for all time and stays
among them. -/
theorem exists_solution_on {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ 1 X) {f K : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hK : Continuous K) (hfX : ∀ p, fderiv ℝ f p (X p) = K p * f p)
    {R : Set (ℝ × ℝ)} (hR : IsCompact R) (hbd : ∀ p ∈ R, f p = 0 → p ∈ interior R)
    {p : ℝ × ℝ} (hpR : p ∈ R) (hp : f p = 0) :
    ∃ γ, γ 0 = p ∧ IsSolution X γ ∧ ∀ t, γ t ∈ R ∧ f (γ t) = 0 := by
  obtain ⟨r, hr0, hr⟩ := hR.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨r, r + 1, hr0, by linarith⟩
  have hχ1 : ∀ p ∈ R, χ p = 1 := fun p hp => χ.one_of_mem_closedBall (hr hp)
  let Y : ℝ × ℝ → ℝ × ℝ := fun p => χ p • X p
  have hYc : ContDiff ℝ 1 Y := χ.contDiff.smul hX
  have hYs : HasCompactSupport Y := χ.hasCompactSupport.smul_right
  obtain ⟨L, hL⟩ := hYc.lipschitzWith_of_hasCompactSupport hYs one_ne_zero
  obtain ⟨M, hM⟩ := hYs.exists_bound_of_continuous hYc.continuous
  obtain ⟨γ, hγ0, hγ⟩ := exists_solution_of_lipschitz hL (M := M.toNNReal)
    (fun p => (hM p).trans (Real.le_coe_toNNReal M)) p
  have hγc : Continuous γ := hγ.continuous
  have hzero : ∀ t, f (γ t) = 0 := by
    intro t
    have := real_linear (g := fun t => f (γ t)) (k := fun t => χ (γ t) * K (γ t))
      ((χ.continuous.comp hγc).mul (hK.comp hγc)) (fun t => by
        have h1 := ((hf.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
        refine h1.congr_deriv ?_
        change fderiv ℝ f (γ t) (χ (γ t) • X (γ t)) = _
        rw [map_smul, hfX, smul_eq_mul]
        ring) t
    simpa [hγ0, hp] using this
  have hin : ∀ t, γ t ∈ R := by
    have hcl : IsClosed {t | γ t ∈ R} := hR.isClosed.preimage hγc
    have hop : IsOpen {t | γ t ∈ R} := by
      have : {t | γ t ∈ R} = γ ⁻¹' interior R :=
        Set.ext fun t => ⟨fun h => hbd _ h (hzero t), fun h => interior_subset (s := R) h⟩
      rw [this]; exact isOpen_interior.preimage hγc
    have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, by simpa [hγ0] using hpR⟩
    intro t
    exact (this ▸ mem_univ t : t ∈ {t | γ t ∈ R})
  refine ⟨γ, hγ0, fun t => ?_, fun t => ⟨hin t, hzero t⟩⟩
  have := hγ t
  simpa [Y, hχ1 _ (hin t)] using this

end AlgebraicLimitCycles
