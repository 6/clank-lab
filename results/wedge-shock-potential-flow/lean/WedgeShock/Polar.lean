import Mathlib

/-! # Part B: the shock polar `A`, the wedge lines `V`, and `θ_s`

Velocities are complex numbers. Upstream: `ρ₁ = 1`, `c₁ = 1`, velocity `u₁ > 1` (real). -/

open Set Filter Topology Complex

namespace WedgeShock

/-- Euclidean inner product on the plane. -/
def dot (p q : ℂ) : ℝ := p.re * q.re + p.im * q.im

/-- Square of the sound speed at speed `s`, from Bernoulli's law with the constant of the
upstream state (`ρ₁ = c₁ = 1`, speed `u₁`). -/
noncomputable def soundSq (γ u s : ℝ) : ℝ := 1 + (γ - 1) / 2 * (u ^ 2 - s ^ 2)

/-- Density at speed `s`: `ρ ^ (γ - 1) = c²`. -/
noncomputable def dens (γ u s : ℝ) : ℝ := soundSq γ u s ^ (1 / (γ - 1))

/-- `q` is the velocity behind a steady shock with upstream velocity `(u,0)` and density `1`:
for some unit normal `ν` the velocity jump is parallel to `ν` (tangential velocity continuous),
mass flux is conserved, the density behind is given by Bernoulli's law, and it is larger. -/
def IsShockState (γ u : ℝ) (q : ℂ) : Prop :=
  ∃ ν : ℂ, ‖ν‖ = 1 ∧ (∃ a : ℝ, q - (u : ℂ) = a * ν) ∧
    dens γ u ‖q‖ * dot q ν = 1 * dot (u : ℂ) ν ∧ 1 < dens γ u ‖q‖

/-- The speed `s` is subsonic: `s² < c²`. -/
def Subsonic (γ u s : ℝ) : Prop := s ^ 2 < soundSq γ u s

/-- The subsonic part of the shock polar. -/
def polarA (γ u : ℝ) : Set ℂ := {q | Subsonic γ u ‖q‖ ∧ IsShockState γ u q}

/-- The union of the two lines through `0` at angles `θ` and `-θ`. -/
def linesV (θ : ℝ) : Set ℂ := {q | |q.im| * Real.cos θ = |q.re| * Real.sin θ}

/-- The steady detachment angle: the largest flow angle on the subsonic shock polar. -/
noncomputable def thetaS (γ u : ℝ) : ℝ := sSup ((fun q : ℂ => |arg q|) '' polarA γ u)

variable {γ u : ℝ}

/-- `dens` satisfies Bernoulli's law. -/
theorem bernoulli (hγ : 1 < γ) {s : ℝ} (hs : 0 < soundSq γ u s) :
    s ^ 2 / 2 + dens γ u s ^ (γ - 1) / (γ - 1) = u ^ 2 / 2 + 1 / (γ - 1) := by
  have h : γ - 1 ≠ 0 := by linarith
  rw [dens, ← Real.rpow_mul hs.le, one_div_mul_cancel h, Real.rpow_one, soundSq]
  field_simp
  ring

theorem Subsonic.mono (hγ : 1 < γ) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (ht : Subsonic γ u t) :
    Subsonic γ u s := by
  unfold Subsonic soundSq at *
  have : s ^ 2 ≤ t ^ 2 := by gcongr
  nlinarith

theorem Subsonic.pos {s : ℝ} (hs : Subsonic γ u s) : 0 < soundSq γ u s :=
  lt_of_le_of_lt (sq_nonneg s) hs

theorem Subsonic.lt (hγ : 1 < γ) (hu : 1 < u) {s : ℝ} (hs : Subsonic γ u s) : s < u := by
  by_contra h
  push Not at h
  unfold Subsonic soundSq at hs
  have : u ^ 2 ≤ s ^ 2 := by gcongr
  nlinarith

theorem Subsonic.one_lt_dens (hγ : 1 < γ) (hu : 1 < u) {s : ℝ} (h0 : 0 ≤ s)
    (hs : Subsonic γ u s) : 1 < dens γ u s := by
  have h1 := hs.lt hγ hu
  refine Real.one_lt_rpow ?_ (by apply one_div_pos.2; linarith)
  unfold soundSq
  have : s ^ 2 < u ^ 2 := by gcongr
  nlinarith

/-- The jump conditions reduce to one scalar equation. -/
theorem isShockState_iff (hγ : 1 < γ) (hu : 1 < u) {q : ℂ} (hq : Subsonic γ u ‖q‖) :
    IsShockState γ u q ↔
      dens γ u ‖q‖ * (u * q.re - ‖q‖ ^ 2) = u ^ 2 - u * q.re := by
  have hns : ‖q‖ ^ 2 = q.re * q.re + q.im * q.im := by
    rw [Complex.sq_norm, normSq_apply]
  have hne : q - (u : ℂ) ≠ 0 := by
    intro h
    have : q = u := sub_eq_zero.1 h
    have h2 := hq.lt hγ hu
    rw [this, Complex.norm_real, Real.norm_eq_abs] at h2
    exact absurd h2 (not_lt.2 (le_abs_self u))
  constructor
  · rintro ⟨ν, -, ⟨a, ha⟩, hm, -⟩
    have h1 : q.re - u = a * ν.re := by simpa using congrArg Complex.re ha
    have h2 : q.im = a * ν.im := by simpa using congrArg Complex.im ha
    simp only [dot, ofReal_re, ofReal_im] at hm
    rw [hns]
    linear_combination (-a) * hm - dens γ u ‖q‖ * q.re * h1 - dens γ u ‖q‖ * q.im * h2 + u * h1
  · intro h
    have hn : (0 : ℝ) < ‖q - u‖ := norm_pos_iff.2 hne
    refine ⟨((‖q - u‖⁻¹ : ℝ) : ℂ) * (q - u), ?_, ⟨‖q - u‖, ?_⟩, ?_,
      hq.one_lt_dens hγ hu (norm_nonneg _)⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn),
        inv_mul_cancel₀ hn.ne']
    · rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hn.ne', ofReal_one, one_mul]
    · simp only [dot, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im, ofReal_re, ofReal_im]
      rw [hns] at h
      linear_combination (-‖q - u‖⁻¹) * h

/-- On the polar the first velocity component is an explicit function of the speed. -/
noncomputable def polarX (γ u s : ℝ) : ℝ :=
  (u ^ 2 + dens γ u s * s ^ 2) / (u * (1 + dens γ u s))

/-- **Explicit shape of `A`.** -/
theorem mem_polarA_iff (hγ : 1 < γ) (hu : 1 < u) {q : ℂ} (hq : Subsonic γ u ‖q‖) :
    q ∈ polarA γ u ↔ q.re = polarX γ u ‖q‖ := by
  have hd := hq.one_lt_dens hγ hu (norm_nonneg _)
  have : u * (1 + dens γ u ‖q‖) ≠ 0 := by positivity
  rw [polarA, mem_ofPred_eq, and_iff_right hq, isShockState_iff hγ hu hq, polarX, eq_div_iff this]
  constructor <;> intro h <;> linarith

theorem polarX_pos (hγ : 1 < γ) (hu : 1 < u) {s : ℝ} (h0 : 0 ≤ s) (hs : Subsonic γ u s) :
    0 < polarX γ u s := by
  have hd := hs.one_lt_dens hγ hu h0
  unfold polarX
  positivity

theorem re_pos_of_mem_polarA (hγ : 1 < γ) (hu : 1 < u) {q : ℂ} (hq : q ∈ polarA γ u) :
    0 < q.re := by
  rw [(mem_polarA_iff hγ hu hq.1).1 hq]
  exact polarX_pos hγ hu (norm_nonneg _) hq.1

/-- `X(s) < s` exactly when the mass flux at speed `s` exceeds the upstream flux. -/
theorem polarX_lt_iff (hγ : 1 < γ) (hu : 1 < u) {s : ℝ} (h0 : 0 ≤ s) (hs : Subsonic γ u s) :
    polarX γ u s < s ↔ u < dens γ u s * s := by
  have hd := hs.one_lt_dens hγ hu h0
  have hsu := hs.lt hγ hu
  rw [polarX, div_lt_iff₀ (by positivity)]
  have key : s * (u * (1 + dens γ u s)) - (u ^ 2 + dens γ u s * s ^ 2)
      = (u - s) * (dens γ u s * s - u) := by ring
  constructor
  · intro h
    have : 0 < (u - s) * (dens γ u s * s - u) := by rw [← key]; linarith
    have := (pos_iff_pos_of_mul_pos this).1 (by linarith)
    linarith
  · intro h
    have : 0 < (u - s) * (dens γ u s * s - u) := mul_pos (by linarith) (by linarith)
    rw [← key] at this
    linarith

/-- The mass flux `ρ(s)s` is strictly increasing at subsonic speeds. -/
theorem flux_lt (hγ : 1 < γ) {s t : ℝ} (h0 : 0 < s) (hst : s < t) (ht : Subsonic γ u t) :
    dens γ u s * s < dens γ u t * t := by
  have hsub : ∀ x ∈ Icc s t, 0 < x ∧ Subsonic γ u x := fun x hx =>
    ⟨h0.trans_le hx.1, ht.mono hγ (h0.le.trans hx.1) hx.2⟩
  have hderiv : ∀ x ∈ Icc s t, HasDerivAt
      (fun x => 1 / (γ - 1) * Real.log (soundSq γ u x) + Real.log x)
      (1 / (γ - 1) * ((-(γ - 1) * x) / soundSq γ u x) + 1 / x) x := by
    intro x hx
    obtain ⟨hx0, hxs⟩ := hsub x hx
    have h1 : HasDerivAt (soundSq γ u) (-(γ - 1) * x) x := by
      unfold soundSq
      have := ((((hasDerivAt_pow 2 x).const_sub (u ^ 2)).const_mul ((γ - 1) / 2)).const_add 1)
      convert this using 1
      simp
      ring
    have := ((h1.log hxs.pos.ne').const_mul (1 / (γ - 1))).add (Real.hasDerivAt_log hx0.ne')
    exact this.congr_deriv (by ring)
  have hmono : StrictMonoOn (fun x => 1 / (γ - 1) * Real.log (soundSq γ u x) + Real.log x)
      (Icc s t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc s t)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    obtain ⟨hx0, hxs⟩ := hsub x hx'
    rw [(hderiv x hx').deriv]
    have hc := hxs.pos
    have hg : γ - 1 ≠ 0 := by linarith
    have : 1 / (γ - 1) * ((-(γ - 1) * x) / soundSq γ u x) + 1 / x
        = (soundSq γ u x - x ^ 2) / (soundSq γ u x * x) := by
      field_simp
      ring
    rw [this]
    exact div_pos (sub_pos.2 hxs) (by positivity)
  have hlog := hmono (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst
  have hs := hsub s (left_mem_Icc.2 hst.le)
  have ht' := hsub t (right_mem_Icc.2 hst.le)
  have hrew : ∀ x, 0 < x → Subsonic γ u x →
      1 / (γ - 1) * Real.log (soundSq γ u x) + Real.log x = Real.log (dens γ u x * x) := by
    intro x hx hxs
    rw [dens, Real.log_mul (Real.rpow_pos_of_pos hxs.pos _).ne' hx.ne', Real.log_rpow hxs.pos]
  simp only [hrew s hs.1 hs.2, hrew t ht'.1 ht'.2] at hlog
  exact (Real.log_lt_log_iff (mul_pos (Real.rpow_pos_of_pos hs.2.pos _) hs.1)
    (mul_pos (Real.rpow_pos_of_pos ht'.2.pos _) ht'.1)).1 hlog

theorem abs_arg_le_thetaS {q : ℂ} (hq : q ∈ polarA γ u) : |arg q| ≤ thetaS γ u :=
  le_csSup ⟨Real.pi, by rintro _ ⟨p, -, rfl⟩; exact abs_arg_le_pi p⟩ ⟨q, hq, rfl⟩

theorem thetaS_nonneg : 0 ≤ thetaS γ u :=
  Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact abs_nonneg _)

/-- A point `s e^{iφ}`, `0 < s`, lies on the two lines iff `φ ∈ {θ, π - θ}` (for `0 ≤ φ ≤ π`). -/
theorem polar_mem_linesV {θ s φ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (hs : 0 < s)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi) :
    (s * exp (φ * I) : ℂ) ∈ linesV θ ↔ φ = θ ∨ φ = Real.pi - θ := by
  have him : (s * exp (φ * I) : ℂ).im = s * Real.sin φ := by
    rw [im_ofReal_mul, exp_ofReal_mul_I_im]
  have hre : (s * exp (φ * I) : ℂ).re = s * Real.cos φ := by
    rw [re_ofReal_mul, exp_ofReal_mul_I_re]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφ1
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  rw [linesV, mem_ofPred_eq, him, hre, abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg hsin,
    mul_assoc, mul_assoc, mul_right_inj' hs.ne']
  constructor
  · intro h
    rcases abs_cases (Real.cos φ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
    · left
      have : Real.sin (φ - θ) = 0 := by rw [Real.sin_sub]; linarith
      have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 this
      linarith
    · right
      have : Real.sin (φ + θ - Real.pi) = 0 := by
        rw [Real.sin_sub_pi, Real.sin_add]; linarith
      have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 this
      linarith
  · rintro (rfl | rfl)
    · rw [abs_of_pos hc]; ring
    · rw [Real.cos_pi_sub, Real.sin_pi_sub, abs_neg, abs_of_pos hc]; ring

theorem conj_mem_linesV {θ : ℝ} {q : ℂ} : (starRingEnd ℂ) q ∈ linesV θ ↔ q ∈ linesV θ := by
  simp [linesV]

theorem conj_mem_polarA (hγ : 1 < γ) (hu : 1 < u) {q : ℂ} :
    (starRingEnd ℂ) q ∈ polarA γ u ↔ q ∈ polarA γ u := by
  by_cases h : Subsonic γ u ‖q‖
  · rw [mem_polarA_iff hγ hu h, mem_polarA_iff hγ hu (by simpa using h)]
    simp
  · constructor
    · intro h'; exact absurd (by simpa using h'.1) h
    · intro h'; exact absurd h'.1 h

/-- **`A` and `V` are disjoint** for `θ_s < θ < π/2`. -/
theorem disjoint_polarA_linesV (hγ : 1 < γ) (hu : 1 < u) {θ : ℝ} (h1 : thetaS γ u < θ)
    (h2 : θ < Real.pi / 2) : Disjoint (polarA γ u) (linesV θ) := by
  have h0 : 0 < θ := lt_of_le_of_lt thetaS_nonneg h1
  have main : ∀ q ∈ polarA γ u, 0 ≤ q.im → q ∉ linesV θ := by
    intro q hq him hV
    have hre := re_pos_of_mem_polarA hγ hu hq
    have hn : 0 < ‖q‖ := norm_pos_iff.2 (fun h => by simp [h] at hre)
    have ha0 : 0 ≤ arg q := arg_nonneg_iff.2 him
    have hle := abs_arg_le_thetaS hq
    rw [abs_of_nonneg ha0] at hle
    have hV' : (‖q‖ * exp (arg q * I) : ℂ) ∈ linesV θ := by rwa [norm_mul_exp_arg_mul_I]
    rcases (polar_mem_linesV h0 h2 hn ha0 (arg_le_pi q)).1 hV' with h | h <;> linarith
  rw [Set.disjoint_left]
  intro q hq hV
  rcases le_total 0 q.im with h | h
  · exact main q hq h hV
  · exact main _ ((conj_mem_polarA hγ hu).2 hq) (by simpa using h) (conj_mem_linesV.2 hV)

/-! ### The complement of `A ∪ V` in a closed subsonic disc -/

/-- The concrete `K`: `A ∪ V` cut to the closed disc of radius `r`. -/
def setK (γ u θ r : ℝ) : Set ℂ := (polarA γ u ∪ linesV θ) ∩ Metric.closedBall 0 r

theorem joinedIn_of_curve {F : Set ℂ} {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, g t ∈ F) : JoinedIn F (g a) (g b) := by
  refine JoinedIn.ofLine (f := fun t => g (AffineMap.lineMap a b t))
    (hg.comp AffineMap.lineMap_continuous).continuousOn (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  apply h
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  exact ⟨t, ht, rfl⟩

theorem norm_polar {s φ : ℝ} (hs : 0 ≤ s) : ‖(s * exp (φ * I) : ℂ)‖ = s := by
  rw [norm_mul, Complex.norm_real, norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hs]

theorem re_polar (s φ : ℝ) : (s * exp (φ * I) : ℂ).re = s * Real.cos φ := by
  rw [re_ofReal_mul, exp_ofReal_mul_I_re]

theorem arg_le_of_polar_mem {s φ : ℝ} (hs : 0 < s) (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi)
    (h : (s * exp (φ * I) : ℂ) ∈ polarA γ u) : φ ≤ thetaS γ u := by
  have h2 := abs_arg_le_thetaS h
  rwa [arg_mul_exp_ofReal_mul_I' hs h0 h1, abs_of_nonneg h0] at h2
where
  arg_mul_exp_ofReal_mul_I' {s φ : ℝ} (hs : 0 < s) (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi) :
      arg (s * exp (φ * I) : ℂ) = φ := by
    rw [exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hs ⟨by linarith [Real.pi_pos], h1⟩

/-- **The complement of `K` is connected.** Direct argument: `A` meets each circle `|q| = s` only
where `q.re = X(s)`. A point with `q.re < X(s)` is rotated to an angle strictly between `θ_s` and
`θ` and then moved outwards; a point with `q.re > X(s)` is rotated to the positive axis and moved
outwards, which avoids `A` because the mass flux increases with the speed. -/
theorem isPathConnected_compl_setK (hγ : 1 < γ) (hu : 1 < u) {θ r : ℝ}
    (h1 : thetaS γ u < θ) (h2 : θ < Real.pi / 2) (hr0 : 0 ≤ r) (hr : Subsonic γ u r) :
    IsPathConnected (setK γ u θ r)ᶜ := by
  have hpi := Real.pi_pos
  have hS0 : 0 ≤ thetaS γ u := thetaS_nonneg
  have h0 : 0 < θ := lt_of_le_of_lt hS0 h1
  set F := (setK γ u θ r)ᶜ with hF
  have hout : ∀ s φ : ℝ, r < s → (s * exp (φ * I) : ℂ) ∈ F := by
    rintro s φ hs ⟨-, h⟩
    rw [mem_closedBall_zero_iff, norm_polar (hr0.trans hs.le)] at h
    linarith
  have hin : ∀ s φ : ℝ, 0 < s → 0 ≤ φ → φ ≤ Real.pi → φ ≠ θ → φ ≠ Real.pi - θ →
      (s ≤ r → s * Real.cos φ ≠ polarX γ u s) → (s * exp (φ * I) : ℂ) ∈ F := by
    rintro s φ hs hφ0 hφ1 hn1 hn2 hX ⟨hAV, hb⟩
    rw [mem_closedBall_zero_iff, norm_polar hs.le] at hb
    rcases hAV with hA | hV
    · have := (mem_polarA_iff hγ hu hA.1).1 hA
      rw [norm_polar hs.le, re_polar] at this
      exact hX hb this
    · rcases (polar_mem_linesV h0 h2 hs hφ0 hφ1).1 hV with h | h
      · exact hn1 h
      · exact hn2 h
  have hnX : ∀ s φ : ℝ, 0 < s → s ≤ r → thetaS γ u < φ → φ ≤ Real.pi →
      s * Real.cos φ ≠ polarX γ u s := by
    intro s φ hs hsr hφ hφ1 h
    have hsub : Subsonic γ u ‖(s * exp (φ * I) : ℂ)‖ := by
      rw [norm_polar hs.le]; exact hr.mono hγ hs.le hsr
    have := (mem_polarA_iff hγ hu hsub).2 (by rw [re_polar, norm_polar hs.le, h])
    exact absurd (arg_le_of_polar_mem hs (hS0.trans hφ.le) hφ1 this) (not_le.2 hφ)
  have hrot : ∀ s, Continuous fun φ : ℝ => (s * exp (φ * I) : ℂ) := by intro s; fun_prop
  have hrad : ∀ φ : ℝ, Continuous fun s : ℝ => (s * exp (φ * I) : ℂ) := by intro φ; fun_prop
  -- the exterior
  have hext : ∀ s φ : ℝ, r < s → JoinedIn F (s * exp (φ * I)) ((r + 1 : ℝ) : ℂ) := by
    intro s φ hs
    have e : ((r + 1 : ℝ) : ℂ) = ((r + 1 : ℝ) : ℂ) * exp ((0 : ℝ) * I) := by simp
    rw [e]
    refine (joinedIn_of_curve (hrot s) (a := φ) (b := 0) fun t _ => hout s t hs).trans
      (joinedIn_of_curve (hrad 0) (a := s) (b := r + 1) fun t ht => hout t 0 ?_)
    exact lt_of_lt_of_le (lt_min hs (by linarith)) ht.1
  -- moving outwards along a ray
  have hray : ∀ s φ : ℝ, s ≤ r → (∀ t, s ≤ t → t ≤ r → (t * exp (φ * I) : ℂ) ∈ F) →
      JoinedIn F (s * exp (φ * I)) ((r + 1 : ℝ) : ℂ) := by
    intro s φ hsr h
    refine (joinedIn_of_curve (hrad φ) (a := s) (b := r + 1) fun t ht => ?_).trans
      (hext (r + 1) φ (by linarith))
    rw [uIcc_of_le (by linarith)] at ht
    rcases le_or_gt t r with h' | h'
    · exact h t ht.1 h'
    · exact hout t φ h'
  -- upper half plane
  have hup : ∀ q ∈ F, 0 ≤ q.im → JoinedIn F q ((r + 1 : ℝ) : ℂ) := by
    intro q hq him
    have hφ0 : 0 ≤ arg q := arg_nonneg_iff.2 him
    have hφ1 := arg_le_pi q
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hq ⟨Or.inr (by simp [linesV]), by simpa using hr0⟩
    have hs : 0 < ‖q‖ := norm_pos_iff.2 hq0
    have eq := norm_mul_exp_arg_mul_I q
    set s := ‖q‖ with hsdef
    set φ := arg q with hφdef
    rw [← eq] at hq ⊢
    rcases lt_or_ge r s with hsr | hsr
    · exact hext s φ hsr
    have hsub : Subsonic γ u s := hr.mono hγ hs.le hsr
    have hnV : φ ≠ θ ∧ φ ≠ Real.pi - θ := by
      constructor <;> intro h <;> apply hq <;>
        refine ⟨Or.inr ((polar_mem_linesV h0 h2 hs hφ0 hφ1).2 (by tauto)), ?_⟩ <;>
        rwa [mem_closedBall_zero_iff, norm_polar hs.le]
    have hnA : s * Real.cos φ ≠ polarX γ u s := by
      intro h
      apply hq
      refine ⟨Or.inl ((mem_polarA_iff hγ hu ?_).2 ?_), ?_⟩
      · rwa [norm_polar hs.le]
      · rw [re_polar, norm_polar hs.le, h]
      · rwa [mem_closedBall_zero_iff, norm_polar hs.le]
    rcases lt_or_ge (thetaS γ u) φ with hφS | hφS
    · exact hray s φ hsr fun t hst htr => hin t φ (hs.trans_le hst) hφ0 hφ1 hnV.1 hnV.2
        fun _ => hnX t φ (hs.trans_le hst) htr hφS hφ1
    rcases lt_or_gt_of_ne hnA with hlt | hgt
    · -- rotate up to the middle angle
      obtain ⟨m, hm1, hm2⟩ := exists_between h1
      refine JoinedIn.trans (joinedIn_of_curve (hrot s) (a := φ) (b := m) fun t ht => ?_)
        (hray s m hsr fun t hst htr => hin t m (hs.trans_le hst) (by linarith) (by linarith)
          (by linarith) (by linarith) fun _ => hnX t m (hs.trans_le hst) htr hm1 (by linarith))
      rw [uIcc_of_le (by linarith)] at ht
      refine hin s t hs (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.2])
        (by linarith [ht.2]) fun _ => ne_of_lt (lt_of_le_of_lt ?_ hlt)
      exact mul_le_mul_of_nonneg_left
        (Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith [ht.2]) ht.1) hs.le
    · -- rotate down to the axis
      refine JoinedIn.trans (joinedIn_of_curve (hrot s) (a := φ) (b := 0) fun t ht => ?_)
        (hray s 0 hsr fun t hst htr => hin t 0 (hs.trans_le hst) le_rfl hpi.le h0.ne
          (by linarith) fun _ => ?_)
      · rw [uIcc_of_ge hφ0] at ht
        refine hin s t hs ht.1 (by linarith [ht.2]) (by linarith [ht.2]) (by linarith [ht.2])
          fun _ => ne_of_gt (lt_of_lt_of_le hgt ?_)
        exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi ht.1 hφ1 ht.2) hs.le
      · have hXs : polarX γ u s < s :=
          lt_of_lt_of_le hgt (mul_le_of_le_one_right hs.le (Real.cos_le_one φ))
        have hfl := (polarX_lt_iff hγ hu hs.le hsub).1 hXs
        have htsub : Subsonic γ u t := hr.mono hγ (hs.le.trans hst) htr
        have hfl' : u < dens γ u t * t := by
          rcases hst.eq_or_lt with rfl | hlt
          · exact hfl
          · exact hfl.trans (flux_lt hγ hs hlt htsub)
        have := (polarX_lt_iff hγ hu (hs.le.trans hst) htsub).2 hfl'
        rw [Real.cos_zero, mul_one]
        exact this.ne'
  have hconjF : ∀ q ∈ F, (starRingEnd ℂ) q ∈ F := by
    rintro q hq ⟨h, hb⟩
    refine hq ⟨h.imp (conj_mem_polarA hγ hu).1 conj_mem_linesV.1, ?_⟩
    simpa using hb
  refine ⟨((r + 1 : ℝ) : ℂ), by simpa using hout (r + 1) 0 (by linarith), fun {q} hq => ?_⟩
  symm
  rcases le_total 0 q.im with h | h
  · exact hup q hq h
  · obtain ⟨p, hp⟩ := hup _ (hconjF q hq) (by simpa using h)
    refine ⟨(p.map continuous_conj).cast (by simp) (by simp), fun t => ?_⟩
    simpa using hconjF _ (hp t)

theorem isConnected_compl_setK (hγ : 1 < γ) (hu : 1 < u) {θ r : ℝ}
    (h1 : thetaS γ u < θ) (h2 : θ < Real.pi / 2) (hr0 : 0 ≤ r) (hr : Subsonic γ u r) :
    IsConnected (setK γ u θ r)ᶜ :=
  (isPathConnected_compl_setK hγ hu h1 h2 hr0 hr).isConnected

/-! ### Compactness -/

theorem continuousOn_dens (hγ : 1 < γ) {r : ℝ} (hr : Subsonic γ u r) :
    ContinuousOn (fun q : ℂ => dens γ u ‖q‖) (Metric.closedBall 0 r) := by
  unfold dens
  refine ContinuousOn.rpow_const (by unfold soundSq; fun_prop) fun q hq => Or.inl ?_
  rw [mem_closedBall_zero_iff] at hq
  exact (hr.mono hγ (norm_nonneg _) hq).pos.ne'

theorem isCompact_polarA_inter (hγ : 1 < γ) (hu : 1 < u) {r : ℝ} (hr : Subsonic γ u r) :
    IsCompact (polarA γ u ∩ Metric.closedBall 0 r) := by
  have hsub : ∀ q ∈ Metric.closedBall (0 : ℂ) r, Subsonic γ u ‖q‖ := fun q hq =>
    hr.mono hγ (norm_nonneg _) (mem_closedBall_zero_iff.1 hq)
  have e : polarA γ u ∩ Metric.closedBall 0 r = Metric.closedBall 0 r ∩
      (fun q : ℂ => dens γ u ‖q‖ * (u * q.re - ‖q‖ ^ 2) - (u ^ 2 - u * q.re)) ⁻¹' {0} := by
    ext q
    constructor
    · rintro ⟨h, hb⟩
      exact ⟨hb, sub_eq_zero.2 ((isShockState_iff hγ hu (hsub q hb)).1 h.2)⟩
    · rintro ⟨hb, h⟩
      exact ⟨⟨hsub q hb, (isShockState_iff hγ hu (hsub q hb)).2 (sub_eq_zero.1 h)⟩, hb⟩
  rw [e]
  refine (isCompact_closedBall 0 r).of_isClosed_subset ?_ inter_subset_left
  exact (((continuousOn_dens hγ hr).mul (by fun_prop)).sub (by fun_prop)).preimage_isClosed_of_isClosed
    Metric.isClosed_closedBall isClosed_singleton

theorem isCompact_linesV_inter (θ r : ℝ) :
    IsCompact (linesV θ ∩ Metric.closedBall 0 r) :=
  (isCompact_closedBall 0 r).inter_left (isClosed_eq (by fun_prop) (by fun_prop))

theorem isCompact_setK (hγ : 1 < γ) (hu : 1 < u) {θ r : ℝ} (hr : Subsonic γ u r) :
    IsCompact (setK γ u θ r) := by
  rw [setK, union_inter_distrib_right]
  exact (isCompact_polarA_inter hγ hu hr).union (isCompact_linesV_inter θ r)

end WedgeShock
