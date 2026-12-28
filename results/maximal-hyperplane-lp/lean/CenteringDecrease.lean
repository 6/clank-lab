import Mathlib

/-!
# Decreases of the centering norm implied by the grid formula

`profile p a` is the function `C_p(a)` of the paper. Lewicki and Skrzypek (J. Approx. Theory 202
(2016), Theorems 2.21 and 2.28) proved that for `1 < p`, `p ≠ 2`, it has a unique maximum point
`α ∈ (0, 1/6)` on `[0, 1/2]`, and that for all sufficiently large `n` the norm of centering on
`ℓ_p^n` is the larger of the values of `C_p` at `⌊n α⌋ / n` and `⌈n α⌉ / n`.

Both facts are hypotheses of `centering_norm_decreases` (`hmax` and `hgrid`), which concludes that
the norm decreases from `n` to `n + 1` for infinitely many `n`. The sequence `norm` is arbitrary
apart from `hgrid`; in the paper `norm n` is the norm of centering on `ℓ_p^n`.
-/

open Filter Topology

namespace CenteringDecrease

/-- The larger of the values of `f` at the two multiples of `1 / n` next to `α`. -/
noncomputable def gridMax (f : ℝ → ℝ) (α : ℝ) (n : ℕ) : ℝ :=
  max (f (⌊(n : ℝ) * α⌋ / (n : ℝ))) (f (⌈(n : ℝ) * α⌉ / (n : ℝ)))

/-- The function `C_p` of the paper. -/
noncomputable def profile (p a : ℝ) : ℝ :=
  (a ^ (p - 1) + (1 - a) ^ (p - 1)) ^ (1 / p) *
    (a ^ (1 / (p - 1)) + (1 - a) ^ (1 / (p - 1))) ^ (1 - 1 / p)

/-- Near a strict maximum point, an analytic function drops like a power of the distance. -/
theorem exists_power_bounds {f : ℝ → ℝ} {α : ℝ} (hf : AnalyticAt ℝ f α) (h0 : 0 < α)
    (h1 : α < 1 / 2) (hmax : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), x ≠ α → f x < f α) :
    ∃ (m : ℕ) (c δ : ℝ), m ≠ 0 ∧ 0 < c ∧ 0 < δ ∧ ∀ x, |x - α| < δ →
      c / 2 * |x - α| ^ m ≤ f α - f x ∧ f α - f x ≤ 2 * c * |x - α| ^ m := by
  have hl : AnalyticAt ℝ (fun x => f α - f x) α := analyticAt_const.sub hf
  have hIcc : ∀ᶠ x in 𝓝 α, x ∈ Set.Icc (0 : ℝ) (1 / 2) := Icc_mem_nhds h0 h1
  have hne : ¬ ∀ᶠ x in 𝓝 α, f α - f x = 0 := by
    intro h
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h.and hIcc)
    have hd : dist (α + δ / 2) α < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
    obtain ⟨he, hm⟩ := hb hd
    have := hmax _ hm (by linarith)
    linarith
  obtain ⟨m, g, hg, hg0, hfg⟩ := hl.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have hm : m ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp at this
    exact hg0 this.symm
  have hc : 0 < |g α| := abs_pos.mpr hg0
  have hcont : Tendsto (fun x => |g x|) (𝓝 α) (𝓝 |g α|) := hg.continuousAt.abs
  have hlo := hcont.eventually (lt_mem_nhds (show |g α| / 2 < |g α| by linarith))
  have hhi := hcont.eventually (gt_mem_nhds (show |g α| < 2 * |g α| by linarith))
  obtain ⟨δ, hδ, hb⟩ :=
    Metric.eventually_nhds_iff.mp (((hfg.and hIcc).and hlo).and hhi)
  refine ⟨m, |g α|, δ, hm, hc, hδ, fun x hx => ?_⟩
  obtain ⟨⟨⟨he, hI⟩, h2⟩, h3⟩ := hb (show dist x α < δ by rwa [Real.dist_eq])
  have hnn : 0 ≤ f α - f x := by
    by_cases hxa : x = α
    · simp [hxa]
    · linarith [hmax x hI hxa]
  have key : f α - f x = |x - α| ^ m * |g x| := by
    rw [← abs_of_nonneg hnn, he, smul_eq_mul, abs_mul, abs_pow]
  have hp : 0 ≤ |x - α| ^ m := by positivity
  rw [key]
  constructor <;> nlinarith

/-- If `f` is analytic at its unique maximum point `α ∈ (0, 1/2)` on `[0, 1/2]`, then the larger
of its values at the two grid points next to `α` decreases from `n` to `n + 1` infinitely often. -/
theorem gridMax_decreases {f : ℝ → ℝ} {α : ℝ} (hf : AnalyticAt ℝ f α) (h0 : 0 < α)
    (h1 : α < 1 / 2) (hmax : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), x ≠ α → f x < f α) (N : ℕ) :
    ∃ n, N ≤ n ∧ gridMax f α (n + 1) < gridMax f α n := by
  obtain ⟨m, c, δ, hm, hc, hδ, hb⟩ := exists_power_bounds hf h0 h1 hmax
  obtain ⟨A, hA⟩ := exists_nat_gt (1 / δ)
  obtain ⟨M, hM⟩ := exists_nat_gt (32 / α)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := lt_trans (by positivity) hM
    exact_mod_cast this
  -- a multiple `n` of `N + A + 1` with `n α` within `α / 32` of an integer `z`
  obtain ⟨k, hk, -, hkM⟩ :=
    Real.exists_nat_abs_mul_sub_round_le (((N + A + 1 : ℕ) : ℝ) * α) hMpos
  set n : ℕ := k * (N + A + 1) with hn
  set z : ℤ := round ((k : ℝ) * (((N + A + 1 : ℕ) : ℝ) * α)) with hz
  have hnge : N + A + 1 ≤ n := Nat.le_mul_of_pos_left _ hk
  have hnA : (A : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : A + 1 ≤ n)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hnpos : (0 : ℝ) < n := by linarith
  have hεM : 1 / ((M : ℝ) + 1) ≤ α / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ h0] at hM
    nlinarith
  have hzn : |(n : ℝ) * α - z| ≤ α / 32 := by
    have e : (n : ℝ) * α = (k : ℝ) * (((N + A + 1 : ℕ) : ℝ) * α) := by
      rw [hn]; push_cast; ring
    rw [e]; exact hkM.trans hεM
  obtain ⟨hz1, hz2⟩ := abs_le.mp hzn
  have hδn : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hA
    nlinarith
  refine ⟨n, by omega, ?_⟩
  -- the value at `n` is close to the maximum
  have hlow : f α - 2 * c * (α / 32 / n) ^ m ≤ gridMax f α n := by
    have hd : |(z : ℝ) / n - α| ≤ α / 32 / n := by
      have : (z : ℝ) / n - α = -((n : ℝ) * α - z) / n := by field_simp; ring
      rw [this, abs_div, abs_neg, abs_of_pos hnpos]
      gcongr
    have hlt : |(z : ℝ) / n - α| < δ := by
      refine lt_of_le_of_lt hd (lt_trans ?_ hδn)
      gcongr; linarith
    have h := (hb _ hlt).2
    have hpow : |(z : ℝ) / n - α| ^ m ≤ (α / 32 / n) ^ m := by gcongr
    have hval : f ((z : ℝ) / n) ≤ gridMax f α n := by
      rcases le_or_gt (z : ℝ) ((n : ℝ) * α) with hle | hgt
      · have : ⌊(n : ℝ) * α⌋ = z := Int.floor_eq_iff.mpr ⟨hle, by linarith⟩
        rw [gridMax, this]; exact le_max_left _ _
      · have : ⌈(n : ℝ) * α⌉ = z := Int.ceil_eq_iff.mpr ⟨by linarith, hgt.le⟩
        rw [gridMax, this]; exact le_max_right _ _
    nlinarith
  -- both grid points at `n + 1` stay away from `α`
  have hfar : ∀ w : ℤ, α / 2 ≤ |(w : ℝ) - (n + 1) * α| → |(w : ℝ) - (n + 1) * α| ≤ 1 →
      f ((w : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ f α - c / 2 * (α / (4 * n)) ^ m := by
    intro w hw1 hw2
    have hn1 : (0 : ℝ) < n + 1 := by linarith
    have e : (w : ℝ) / ((n + 1 : ℕ) : ℝ) - α = ((w : ℝ) - (n + 1) * α) / (n + 1) := by
      push_cast; field_simp
    have hd : |(w : ℝ) / ((n + 1 : ℕ) : ℝ) - α| = |(w : ℝ) - (n + 1) * α| / (n + 1) := by
      rw [e, abs_div, abs_of_pos hn1]
    have hlt : |(w : ℝ) / ((n + 1 : ℕ) : ℝ) - α| < δ := by
      rw [hd]
      calc _ ≤ 1 / ((n : ℝ) + 1) := by gcongr
        _ ≤ 1 / (n : ℝ) := by gcongr; linarith
        _ < δ := hδn
    have hge : α / (4 * n) ≤ |(w : ℝ) / ((n + 1 : ℕ) : ℝ) - α| := by
      rw [hd, div_le_div_iff₀ (by positivity) hn1]
      nlinarith
    have h := (hb _ hlt).1
    have hpow : (α / (4 * n)) ^ m ≤ |(w : ℝ) / ((n + 1 : ℕ) : ℝ) - α| ^ m := by gcongr
    nlinarith
  have hhigh : gridMax f α (n + 1) ≤ f α - c / 2 * (α / (4 * n)) ^ m := by
    have hfl : ⌊((n + 1 : ℕ) : ℝ) * α⌋ = z :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hce : ⌈((n + 1 : ℕ) : ℝ) * α⌉ = z + 1 :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [gridMax, hfl, hce]
    refine max_le (hfar z ?_ ?_) (hfar (z + 1) ?_ ?_)
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
    · push_cast; rw [abs_of_nonneg (by linarith)]; linarith
    · push_cast; rw [abs_of_nonneg (by linarith)]; linarith
  -- compare the two bounds
  have hcmp : 2 * c * (α / 32 / n) ^ m < c / 2 * (α / (4 * n)) ^ m := by
    have e : α / 32 / n = 1 / 8 * (α / (4 * n)) := by field_simp; norm_num
    have hq : (0 : ℝ) < (α / (4 * n)) ^ m := by positivity
    have h8 : (1 / 8 : ℝ) ^ m ≤ 1 / 8 := pow_le_of_le_one (by norm_num) (by norm_num) hm
    rw [e, mul_pow]
    nlinarith [mul_pos hc hq, mul_le_mul_of_nonneg_right h8 (mul_pos hc hq).le]
  linarith

theorem profile_analyticAt {p α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    AnalyticAt ℝ (profile p) α := by
  have h1' : 0 < 1 - α := by linarith
  have a1 : AnalyticAt ℝ (fun a : ℝ => a) α := analyticAt_id
  have a2 : AnalyticAt ℝ (fun a : ℝ => 1 - a) α := analyticAt_const.sub analyticAt_id
  have hr {g : ℝ → ℝ} (r : ℝ) (hg : AnalyticAt ℝ g α) (hg0 : 0 < g α) :
      AnalyticAt ℝ (fun a => g a ^ r) α := by
    have e : (fun a => g a ^ r) =ᶠ[𝓝 α] fun a => Real.exp (Real.log (g a) * r) := by
      filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hg0)] with a ha
      exact Real.rpow_def_of_pos ha r
    exact (((hg.log hg0).mul analyticAt_const).rexp).congr e.symm
  have hs (r : ℝ) : AnalyticAt ℝ (fun a : ℝ => a ^ r + (1 - a) ^ r) α :=
    (hr r a1 h0).add (hr r a2 h1')
  have hpos (r : ℝ) : 0 < α ^ r + (1 - α) ^ r := by positivity
  exact (hr _ (hs _) (hpos _)).mul (hr _ (hs _) (hpos _))

/-- The decrease in Proposition 7 of the paper. The two results of Lewicki and Skrzypek enter as
`hmax` (unique maximum point `α ∈ (0, 1/6)`) and `hgrid` (the formula for all `n ≥ N`). -/
theorem centering_norm_decreases (p α : ℝ) (h0 : 0 < α) (h1 : α < 1 / 6)
    (hmax : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), x ≠ α → profile p x < profile p α)
    (norm : ℕ → ℝ) (N : ℕ) (hgrid : ∀ n, N ≤ n → norm n = gridMax (profile p) α n) (M : ℕ) :
    ∃ n, M ≤ n ∧ norm (n + 1) < norm n := by
  obtain ⟨n, hn, h⟩ := gridMax_decreases (profile_analyticAt (p := p) h0 (by linarith)) h0
    (by linarith) hmax (max M N)
  have hN : N ≤ n := (le_max_right M N).trans hn
  refine ⟨n, (le_max_left M N).trans hn, ?_⟩
  rw [hgrid n hN, hgrid (n + 1) (by omega)]
  exact h

/--
info: 'CenteringDecrease.centering_norm_decreases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms centering_norm_decreases

end CenteringDecrease
