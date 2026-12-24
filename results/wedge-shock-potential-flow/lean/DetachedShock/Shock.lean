import DetachedShock.Basic

/-! # One-dimensional shock relations and the steady polar -/

open Set Filter Topology Complex

namespace DetachedShock

/-- The mass flux `ρ p`, `ρ = (A - k p²)^(1/(2k))`, is increasing in `p` at subsonic speeds
`p² < c² = A - k p²` (`k = (γ-1)/2`). -/
theorem flux_mono {k A s t : ℝ} (hk : 0 < k) (h0 : 0 < s) (hst : s ≤ t)
    (ht : t ^ 2 < A - k * t ^ 2) :
    (A - k * s ^ 2) ^ (1 / (2 * k)) * s ≤ (A - k * t ^ 2) ^ (1 / (2 * k)) * t := by
  have hsub : ∀ x ∈ Icc s t, 0 < x ∧ x ^ 2 < A - k * x ^ 2 := fun x hx => by
    have h1 : 0 < x := h0.trans_le hx.1
    have h2 : x ^ 2 ≤ t ^ 2 := by gcongr; exact hx.2
    exact ⟨h1, by nlinarith⟩
  have hpos : ∀ x ∈ Icc s t, 0 < A - k * x ^ 2 := fun x hx =>
    (sq_nonneg x).trans_lt (hsub x hx).2
  have hderiv : ∀ x ∈ Icc s t, HasDerivAt
      (fun x => 1 / (2 * k) * Real.log (A - k * x ^ 2) + Real.log x)
      (1 / (2 * k) * (-(k * (2 * x)) / (A - k * x ^ 2)) + 1 / x) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => A - k * x ^ 2) (-(k * (2 * x))) x := by
      have := ((hasDerivAt_pow 2 x).const_mul k).const_sub A
      exact this.congr_deriv (by simp)
    have := ((h1.log (hpos x hx).ne').const_mul (1 / (2 * k))).add
      (Real.hasDerivAt_log (hsub x hx).1.ne')
    exact this.congr_deriv (by ring)
  have hmono : MonotoneOn (fun x => 1 / (2 * k) * Real.log (A - k * x ^ 2) + Real.log x)
      (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hderiv x hx').deriv]
    have h1 := (hsub x hx').1
    have h2 := (hsub x hx').2
    have h3 := hpos x hx'
    have : 1 / (2 * k) * (-(k * (2 * x)) / (A - k * x ^ 2)) + 1 / x
        = (A - k * x ^ 2 - x ^ 2) / ((A - k * x ^ 2) * x) := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  have hlog := hmono (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  have hrew : ∀ x ∈ Icc s t, 1 / (2 * k) * Real.log (A - k * x ^ 2) + Real.log x
      = Real.log ((A - k * x ^ 2) ^ (1 / (2 * k)) * x) := by
    intro x hx
    rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x hx) _).ne' (hsub x hx).1.ne',
      Real.log_rpow (hpos x hx)]
  simp only [hrew s (left_mem_Icc.2 hst), hrew t (right_mem_Icc.2 hst)] at hlog
  have hs := hpos s (left_mem_Icc.2 hst)
  have ht' := hpos t (right_mem_Icc.2 hst)
  exact (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hs _) h0)
    (mul_pos (Real.rpow_pos_of_pos ht' _) (h0.trans_le hst))).1 hlog

/-- **Step 4 in one dimension.** A steady normal shock takes the speed `S` to `N`, and
a shock with the larger upstream speed `S + ζ` leaves the subsonic speed `p`. Then
`p < N + ζ`. Only the comparison of mass fluxes is used, no derivative of the shock relation. -/
theorem normal_shock_lt {k c1 r S N ζ p : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hN : 0 < N) (hNS : N < S) (hζ : 0 < ζ)
    (hR0 : 0 < c1 + k * (S ^ 2 - N ^ 2))
    (hmass : (c1 + k * (S ^ 2 - N ^ 2)) ^ (1 / (2 * k)) * N = r * S)
    (hsub : p ^ 2 < c1 + k * ((S + ζ) ^ 2 - p ^ 2))
    (hmass' : (c1 + k * ((S + ζ) ^ 2 - p ^ 2)) ^ (1 / (2 * k)) * p = r * (S + ζ)) :
    p < N + ζ := by
  by_contra hcon
  push Not at hcon
  have e : ∀ x, c1 + k * ((S + ζ) ^ 2 - x ^ 2) = (c1 + k * (S + ζ) ^ 2) - k * x ^ 2 := by
    intro x; ring
  have h1 := flux_mono (A := c1 + k * (S + ζ) ^ 2) hk (by linarith : 0 < N + ζ) hcon
    (by rw [← e]; exact hsub)
  rw [← e, ← e, hmass'] at h1
  have h2 : (c1 + k * (S ^ 2 - N ^ 2)) ^ (1 / (2 * k))
      ≤ (c1 + k * ((S + ζ) ^ 2 - (N + ζ) ^ 2)) ^ (1 / (2 * k)) := by
    refine Real.rpow_le_rpow hR0.le ?_ (by positivity)
    have : 0 < k * (ζ * (S - N)) := mul_pos hk (mul_pos hζ (by linarith))
    nlinarith
  set R := (c1 + k * (S ^ 2 - N ^ 2)) ^ (1 / (2 * k)) with hR
  have hRr : r < R := by
    by_contra h
    push Not at h
    have : R * N ≤ r * N := by gcongr
    nlinarith
  have h3 : R * (N + ζ) ≤ (c1 + k * ((S + ζ) ^ 2 - (N + ζ) ^ 2)) ^ (1 / (2 * k)) * (N + ζ) := by
    gcongr
  nlinarith

namespace Data
variable (D : Data)

/-- The geometry of a steady shock whose downstream velocity is `q ≠ u₁`: a unit normal `d` pointing
downstream with `(u₁,0) - q = a d`, `a > 0`, and normal speeds `S > N > 0`. -/
theorem IsShockState.normal {q : ℂ} (h : D.IsShockState q) :
    ∃ (d : ℂ) (a : ℝ), normSq d = 1 ∧ 0 < a ∧ (D.u₁ : ℂ) - q = a * d ∧
      0 < dot q d ∧ dot q d + a = dot (D.u₁ : ℂ) d ∧
      D.ρSteady q * dot q d = D.ρ₁ * dot (D.u₁ : ℂ) d := by
  obtain ⟨ν, hν, ⟨b, hb⟩, hm, hρ, -⟩ := h
  have h1 : q.re - D.u₁ = b * ν.re := by simpa using congrArg Complex.re hb
  have h2 : q.im = b * ν.im := by simpa using congrArg Complex.im hb
  rw [normSq_apply] at hν
  have hr := D.ρ₁_pos
  have hN : dot q ν - b = dot (D.u₁ : ℂ) ν := by
    simp only [dot, ofReal_re, ofReal_im]
    linear_combination ν.re * h1 + ν.im * h2 + b * hν
  have hkey : (D.ρSteady q - D.ρ₁) * dot q ν = -(D.ρ₁ * b) := by
    linear_combination hm - D.ρ₁ * hN
  have hne : b ≠ 0 := by
    rintro rfl
    have hqu : dot q ν = 0 := by
      have : (D.ρSteady q - D.ρ₁) * dot q ν = 0 := by simpa using hkey
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have hq : q = D.u₁ := by
      simpa [sub_eq_zero] using hb
    -- then the density is `ρ₁`
    have : D.ρSteady q = D.ρ₁ := by
      rw [ρSteady, hq]
      simp only [normSq_ofReal]
      rw [show D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - D.u₁ * D.u₁) = D.c₁sq by ring, D.c₁sq_rpow]
    linarith
  rcases lt_or_gt_of_ne hne with hb0 | hb0
  · refine ⟨ν, -b, by rw [normSq_apply]; exact hν, by linarith, ?_, ?_, by linarith, hm⟩
    · have : (D.u₁ : ℂ) - q = -(q - D.u₁) := by ring
      rw [this, hb]; push_cast; ring
    · have : 0 < (D.ρSteady q - D.ρ₁) * dot q ν := by rw [hkey]; nlinarith
      exact (pos_iff_pos_of_mul_pos this).1 (by linarith)
  · have hneg : ∀ p : ℂ, dot p (-ν) = -dot p ν := by intro p; simp [dot]; ring
    refine ⟨-ν, b, by rw [normSq_neg, normSq_apply]; exact hν, hb0, ?_, ?_, ?_, ?_⟩
    · have : (D.u₁ : ℂ) - q = -(q - D.u₁) := by ring
      rw [this, hb]; ring
    · rw [hneg]
      have : 0 < (D.ρSteady q - D.ρ₁) * -dot q ν := by nlinarith
      exact (pos_iff_pos_of_mul_pos this).1 (by linarith)
    · rw [hneg, hneg]; linarith
    · rw [hneg, hneg]; linarith

/-- On the polar the first velocity component is a function of `s = |q|`. -/
noncomputable def polarX (s : ℝ) : ℝ :=
  let R := (D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - s ^ 2)) ^ (1 / (D.γ - 1))
  (D.ρ₁ * D.u₁ ^ 2 + R * s ^ 2) / (D.u₁ * (D.ρ₁ + R))

theorem ρSteady_gt {q : ℂ} (h : normSq q < D.u₁ ^ 2) : D.ρ₁ < D.ρSteady q := by
  have h1 := D.γ_sub_pos
  conv_lhs => rw [← D.c₁sq_rpow]
  refine Real.rpow_lt_rpow D.c₁sq_pos.le ?_ (by positivity)
  have : 0 < (D.γ - 1) / 2 * (D.u₁ ^ 2 - normSq q) := by
    apply mul_pos <;> linarith
  linarith

/-- The jump conditions as one scalar equation. -/
theorem isShockState_iff {q : ℂ} (h : normSq q < D.u₁ ^ 2) :
    D.IsShockState q ↔ q.re = D.polarX (Real.sqrt (normSq q)) := by
  have hR := D.ρSteady_gt h
  have hr := D.ρ₁_pos
  have hu := D.u₁_pos
  have hsq : Real.sqrt (normSq q) ^ 2 = normSq q := Real.sq_sqrt (normSq_nonneg q)
  have hRp : 0 < D.ρ₁ + D.ρSteady q := by linarith
  have hB : 0 < D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - normSq q) := by
    have := mul_pos (half_pos D.γ_sub_pos) (sub_pos.2 h)
    have := D.c₁sq_pos
    linarith
  have hX : q.re = D.polarX (Real.sqrt (normSq q)) ↔
      D.ρSteady q * (D.u₁ * q.re - normSq q) = D.ρ₁ * (D.u₁ ^ 2 - D.u₁ * q.re) := by
    simp only [polarX, hsq]
    rw [show (D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - normSq q)) ^ (1 / (D.γ - 1))
      = D.ρSteady q from rfl, eq_div_iff (mul_pos hu hRp).ne']
    constructor <;> intro h <;> linarith
  rw [hX]
  have hn : normSq q = q.re * q.re + q.im * q.im := normSq_apply q
  constructor
  · rintro ⟨ν, -, ⟨a, ha⟩, hm, -, -⟩
    have h1 : q.re - D.u₁ = a * ν.re := by simpa using congrArg Complex.re ha
    have h2 : q.im = a * ν.im := by simpa using congrArg Complex.im ha
    simp only [dot, ofReal_re, ofReal_im] at hm
    rw [hn]
    linear_combination (-a) * hm - D.ρSteady q * q.re * h1 - D.ρSteady q * q.im * h2
      + D.ρ₁ * D.u₁ * h1
  · intro h'
    have hne : q - (D.u₁ : ℂ) ≠ 0 := by
      intro h0
      rw [sub_eq_zero.1 h0, normSq_ofReal] at h
      nlinarith
    have hpos : 0 < normSq (q - D.u₁) := normSq_pos.2 hne
    set l := Real.sqrt (normSq (q - D.u₁)) with hl
    have hl0 : 0 < l := Real.sqrt_pos.2 hpos
    have hl2 : l * l = normSq (q - D.u₁) := Real.mul_self_sqrt hpos.le
    refine ⟨((l⁻¹ : ℝ) : ℂ) * (q - D.u₁), ?_, ⟨l, ?_⟩, ?_, hR, hB⟩
    · rw [normSq_mul, normSq_ofReal, ← hl2]; field_simp
    · rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hl0.ne', ofReal_one, one_mul]
    · simp only [dot, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im, ofReal_re, ofReal_im]
      rw [hn] at h'
      linear_combination (-l⁻¹) * h'

theorem normSq_polar (s θ : ℝ) : normSq (s * wedgeDir θ) = s ^ 2 := by
  rw [normSq_mul, normSq_ofReal, normSq_apply]
  simp only [wedgeDir]
  linear_combination s ^ 2 * Real.sin_sq_add_cos_sq θ

theorem re_polar (s t : ℝ) : ((s : ℂ) * wedgeDir t).re = s * Real.cos t := by
  simp [wedgeDir]

theorem polar_lt {s θ : ℝ} (h : D.IsShockState (s * wedgeDir θ)) : s < D.u₁ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, -, -, -, hρ, hb⟩ := h
  have hu := D.u₁_pos
  have hγ := D.γ_sub_pos
  rw [normSq_polar] at hb
  refine absurd hρ (not_lt.2 ?_)
  conv_rhs => rw [← D.c₁sq_rpow]
  rw [ρSteady, normSq_polar]
  refine Real.rpow_le_rpow hb.le ?_ (by positivity)
  have : D.u₁ ^ 2 ≤ s ^ 2 := by gcongr
  nlinarith

theorem shock_polar_iff {s θ : ℝ} (h0 : 0 ≤ s) (h1 : s < D.u₁) :
    D.IsShockState (s * wedgeDir θ) ↔ s * Real.cos θ = D.polarX s := by
  have h : normSq (s * wedgeDir θ) < D.u₁ ^ 2 := by
    rw [normSq_polar]; gcongr
  rw [D.isShockState_iff h, normSq_polar, Real.sqrt_sq h0, re_polar]

theorem polar_base_pos {s : ℝ} (hs : s ∈ Icc 0 D.u₁) :
    0 < D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - s ^ 2) := by
  have h1 : s ^ 2 ≤ D.u₁ ^ 2 := by have := hs.1; gcongr; exact hs.2
  have := mul_nonneg (half_pos D.γ_sub_pos).le (sub_nonneg.2 h1)
  have := D.c₁sq_pos
  linarith

theorem polarX_pos {s : ℝ} (hs : s ∈ Icc 0 D.u₁) : 0 < D.polarX s := by
  have h1 := Real.rpow_pos_of_pos (D.polar_base_pos hs) (1 / (D.γ - 1))
  have hr := D.ρ₁_pos
  have hu := D.u₁_pos
  unfold polarX
  positivity

theorem continuousOn_polarX : ContinuousOn D.polarX (Icc 0 D.u₁) := by
  have h1 : ContinuousOn
      (fun s => (D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - s ^ 2)) ^ (1 / (D.γ - 1)))
      (Icc 0 D.u₁) :=
    ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl (D.polar_base_pos hs).ne'
  unfold polarX
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
  have h2 := Real.rpow_pos_of_pos (D.polar_base_pos hs) (1 / (D.γ - 1))
  exact (mul_pos D.u₁_pos (add_pos D.ρ₁_pos h2)).ne'

theorem polarX_u₁ : D.polarX D.u₁ = D.u₁ := by
  have hr := D.ρ₁_pos
  have hu := D.u₁_pos
  simp only [polarX, sub_self, mul_zero, add_zero, D.c₁sq_rpow]
  field_simp

/-- **From one steady shock to all smaller angles.** If a steady shock turns the stream by an angle
`θ'`, then every angle `θ` with `0 < θ ≤ θ' ≤ π/2` is attained too. -/
theorem exists_shockState_of_le {θ θ' s' : ℝ} (h0 : 0 < θ) (hle : θ ≤ θ')
    (h1 : θ' ≤ Real.pi / 2) (hs' : 0 < s') (h : D.IsShockState (s' * wedgeDir θ')) :
    ∃ s : ℝ, 0 < s ∧ D.IsShockState (s * wedgeDir θ) := by
  have hu := D.u₁_pos
  have hpi := Real.pi_pos
  have hlt := D.polar_lt h
  rw [D.shock_polar_iff hs'.le hlt] at h
  have hsub : Icc s' D.u₁ ⊆ Icc 0 D.u₁ := Icc_subset_Icc_left hs'.le
  have hF : ContinuousOn (fun s => D.polarX s - s * Real.cos θ) (Icc s' D.u₁) :=
    (D.continuousOn_polarX.mono hsub).sub (by fun_prop)
  have hcos : Real.cos θ' ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) hle
  have hcos1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
  have hend : 0 < D.polarX D.u₁ - D.u₁ * Real.cos θ := by
    rw [polarX_u₁]; nlinarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hlt.le hF
    (show (0 : ℝ) ∈ Icc (D.polarX s' - s' * Real.cos θ) (D.polarX D.u₁ - D.u₁ * Real.cos θ) from
      ⟨by rw [← h]; nlinarith, hend.le⟩)
  have hsu : s < D.u₁ := by
    refine lt_of_le_of_ne hs.2 ?_
    rintro rfl
    simp only at hs0
    linarith
  have hs00 := hs'.trans_le hs.1
  exact ⟨s, hs00, (D.shock_polar_iff hs00.le hsu).2 (by simp only at hs0; linarith)⟩

/-- The angles in `[0, π/2]` by which a steady shock with state (1) upstream turns the stream. -/
def turnAngles : Set ℝ :=
  {θ | θ ∈ Icc 0 (Real.pi / 2) ∧ ∃ s : ℝ, 0 < s ∧ D.IsShockState (s * wedgeDir θ)}

/-- **The steady detachment angle `θ_s`**: the largest turning angle of a steady shock. -/
noncomputable def θs : ℝ := sSup D.turnAngles

theorem turnAngles_bdd : BddAbove D.turnAngles := ⟨Real.pi / 2, fun _ h => h.1.2⟩

/-- `θ_s` is attained if it is positive, and so is every angle in `(0, θ_s]`. -/
theorem exists_shockState {θ : ℝ} (h0 : 0 < θ) (hθ : θ ≤ D.θs) :
    ∃ s : ℝ, 0 < s ∧ D.IsShockState (s * wedgeDir θ) := by
  have hne : D.turnAngles.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [θs, h, Real.sSup_empty] at hθ
    linarith
  obtain ⟨t, -, ht, htm⟩ := exists_seq_tendsto_sSup hne D.turnAngles_bdd
  choose hI s hs0 hs using htm
  have hsI : ∀ n, s n ∈ Icc 0 D.u₁ := fun n => ⟨(hs0 n).le, (D.polar_lt (hs n)).le⟩
  obtain ⟨s', hs', k, hk, hlim⟩ := isCompact_Icc.tendsto_subseq hsI
  have ht' : Tendsto (fun n => t (k n)) atTop (𝓝 D.θs) := ht.comp hk.tendsto_atTop
  have hθI : D.θs ∈ Icc 0 (Real.pi / 2) :=
    isClosed_Icc.mem_of_tendsto ht' (Eventually.of_forall fun n => hI (k n))
  have h1 : Tendsto (fun n => D.polarX (s (k n))) atTop (𝓝 (D.polarX s')) :=
    ((D.continuousOn_polarX s' hs').tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hsI (k n)⟩)
  have h2 : Tendsto (fun n => s (k n) * Real.cos (t (k n))) atTop (𝓝 (s' * Real.cos D.θs)) :=
    hlim.mul ((Real.continuous_cos.tendsto _).comp ht')
  have h3 : s' * Real.cos D.θs = D.polarX s' := by
    refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
    exact ((D.shock_polar_iff (hs0 _).le (D.polar_lt (hs _))).1 (hs _)).symm
  have hu := D.u₁_pos
  have hX := D.polarX_pos hs'
  have hs'0 : 0 < s' := by
    refine lt_of_le_of_ne hs'.1 ?_
    rintro rfl
    rw [zero_mul] at h3
    linarith
  have hθs : 0 < D.θs := h0.trans_le hθ
  have hs'u : s' < D.u₁ := by
    refine lt_of_le_of_ne hs'.2 ?_
    rintro rfl
    rw [polarX_u₁] at h3
    have : Real.cos D.θs < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hθI.2, Real.pi_pos]) hθs
    nlinarith
  exact D.exists_shockState_of_le h0 hθ hθI.2 hs'0 ((D.shock_polar_iff hs'0.le hs'u).2 h3)

end Data
end DetachedShock
