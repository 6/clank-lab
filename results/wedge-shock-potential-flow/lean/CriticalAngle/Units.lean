import CriticalAngle.Admissible
import CriticalAngle.Scale

/-! # Change of units

Densities are multiplied by `r` and velocities (so also the self-similar coordinates) by `k`, with
`r^(γ-1) = k²`. This carries states (2), steady shocks and admissible solutions to those of the new data, so `θ_d`,
`θ_s` and `θ_c` don't depend on the units. No cited theorem is used. -/

open Set Filter Topology Complex

namespace CriticalAngle

open DetachedShock

/-- `D'` is `D` in other units. -/
structure Scaled (D D' : Data) (r k : ℝ) : Prop where
  r_pos : 0 < r
  k_pos : 0 < k
  rk : r ^ (D.γ - 1) = k ^ 2
  γ : D'.γ = D.γ
  ρ₀ : D'.ρ₀ = r * D.ρ₀
  ρ₁ : D'.ρ₁ = r * D.ρ₁
  u₁ : D'.u₁ = k * D.u₁
  ξ₀ : D'.ξ₀ = k * D.ξ₀

variable {D D' : Data} {r k θ : ℝ}

theorem Scaled.symm (S : Scaled D D' r k) : Scaled D' D r⁻¹ k⁻¹ where
  r_pos := inv_pos.2 S.r_pos
  k_pos := inv_pos.2 S.k_pos
  rk := by rw [S.γ, Real.inv_rpow S.r_pos.le, S.rk, inv_pow]
  γ := S.γ.symm
  ρ₀ := by rw [S.ρ₀, inv_mul_cancel_left₀ S.r_pos.ne']
  ρ₁ := by rw [S.ρ₁, inv_mul_cancel_left₀ S.r_pos.ne']
  u₁ := by rw [S.u₁, inv_mul_cancel_left₀ S.k_pos.ne']
  ξ₀ := by rw [S.ξ₀, inv_mul_cancel_left₀ S.k_pos.ne']

theorem mul_rpow_pos {a : ℝ} (ha : 0 < a) (c e : ℝ) : (a * c) ^ e = a ^ e * c ^ e := by
  rcases le_or_gt 0 c with h | h
  · exact Real.mul_rpow ha.le h
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg ha h), Real.rpow_def_of_neg h,
      Real.log_mul ha.ne' h.ne, add_mul, Real.exp_add, Real.rpow_def_of_pos ha]
    ring

theorem dot_k (k : ℝ) (a b : ℂ) : dot (k * a) (k * b) = k ^ 2 * dot a b := by
  simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring

theorem dot_k_left (k : ℝ) (a b : ℂ) : dot (k * a) b = k * dot a b := by
  simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring

theorem dot_k_right (k : ℝ) (a b : ℂ) : dot a (k * b) = k * dot a b := by
  simp only [dot, re_ofReal_mul, im_ofReal_mul]; ring

theorem normSq_k (k : ℝ) (a : ℂ) : normSq (k * a) = k ^ 2 * normSq a := by
  rw [normSq_mul, normSq_ofReal]; ring

namespace Scaled

variable (S : Scaled D D' r k)
include S

theorem c₁sq : D'.c₁sq = k ^ 2 * D.c₁sq := by
  rw [Data.c₁sq, S.γ, S.ρ₁, Real.mul_rpow S.r_pos.le D.ρ₁_pos.le, S.rk, Data.c₁sq]

theorem cSq (s z : ℝ) : D'.cSq (k ^ 2 * s) (k ^ 2 * z) = k ^ 2 * D.cSq s z := by
  rw [Data.cSq, S.γ, S.ρ₀, Real.mul_rpow S.r_pos.le D.ρ₀_pos.le, S.rk, Data.cSq]; ring

theorem root (c : ℝ) : (k ^ 2 * c) ^ (1 / (D.γ - 1)) = r * c ^ (1 / (D.γ - 1)) := by
  rw [mul_rpow_pos (pow_pos S.k_pos 2), ← S.rk, ← Real.rpow_mul S.r_pos.le,
    mul_one_div_cancel D.γ_sub_pos.ne', Real.rpow_one]

theorem dens (s z : ℝ) : D'.ρ (k ^ 2 * s) (k ^ 2 * z) = r * D.ρ s z := by
  rw [Data.ρ, S.cSq, S.γ, S.root, Data.ρ]

theorem φ₁ (x : ℂ) : D'.φ₁ (k * x) = k ^ 2 * D.φ₁ x := by
  simp only [Data.φ₁, normSq_k, S.u₁, S.ξ₀, re_ofReal_mul]; ring

theorem P₀ (θ : ℝ) : D'.P₀ θ = k * D.P₀ θ := by
  rw [Data.P₀, Data.P₀, S.ξ₀, mul_div_assoc, ofReal_mul, mul_assoc]

theorem W₀ (θ : ℝ) : D'.W₀ θ = k * D.W₀ θ := by
  rw [Data.W₀, Data.W₀, S.P₀, S.u₁, ofReal_mul, mul_sub]

theorem W (x : ℂ) : (D'.u₁ : ℂ) - k * x = k * ((D.u₁ : ℂ) - x) := by
  rw [S.u₁, ofReal_mul, mul_sub]

theorem φ₂ (θ q₂ : ℝ) (x : ℂ) : D'.φ₂ θ (k * q₂) (k * x) = k ^ 2 * D.φ₂ θ q₂ x := by
  rw [Data.φ₂, Data.φ₂, S.P₀, ofReal_mul, mul_assoc, ← mul_sub, dot_k, normSq_k]; ring

theorem isState₂ {q : ℂ} (h : D.IsState₂ θ q) : D'.IsState₂ θ (k * q) := by
  obtain ⟨ν, h1, ⟨a, ha, hW⟩, hc, hm, h2, h3, h4⟩ := h
  have hk := S.k_pos
  refine ⟨ν, h1, ⟨k * a, by positivity, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.W₀, ← mul_sub, hW, ofReal_mul, mul_assoc]
  · rw [S.P₀, S.φ₁, normSq_k, S.cSq]; positivity
  · rw [S.P₀, S.φ₁, normSq_k, S.dens, S.W₀, dot_k_left, dot_k_left, S.ρ₁]
    linear_combination r * k * hm
  · rw [S.W₀, dot_k_left, dot_k_left]; exact mul_lt_mul_of_pos_left h2 hk
  · rw [dot_k_left]; positivity
  · rw [dot_k_left, h4, mul_zero]

theorem isShockState {q : ℂ} (h : D.IsShockState q) : D'.IsShockState (k * q) := by
  obtain ⟨ν, h1, ⟨a, ha⟩, h2, h3, h4⟩ := h
  have hc : D'.c₁sq + (D'.γ - 1) / 2 * (D'.u₁ ^ 2 - normSq (k * q)) =
      k ^ 2 * (D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - normSq q)) := by
    rw [S.c₁sq, S.γ, S.u₁, normSq_k]; ring
  have hs : D'.ρSteady (k * q) = r * D.ρSteady q := by
    rw [Data.ρSteady, hc, S.γ, S.root, Data.ρSteady]
  refine ⟨ν, h1, ⟨k * a, ?_⟩, ?_, ?_, ?_⟩
  · rw [S.u₁, ofReal_mul, ← mul_sub, ha, ofReal_mul, mul_assoc]
  · rw [hs, S.u₁, ofReal_mul, dot_k_left, dot_k_left, S.ρ₁]
    linear_combination r * k * h2
  · rw [hs, S.ρ₁]; exact mul_lt_mul_of_pos_left h3 S.r_pos
  · rw [hc]; exact mul_pos (pow_pos S.k_pos 2) h4

theorem twoStateAngles_subset : D.twoStateAngles ⊆ D'.twoStateAngles := fun θ' h =>
  ⟨h.1, fun θ hθ => by
    obtain ⟨q, q', hne, h1, h2⟩ := h.2 θ hθ
    exact ⟨k * q, k * q', fun he => hne (mul_left_cancel₀ (ofReal_ne_zero.2 S.k_pos.ne') he),
      S.isState₂ h1, S.isState₂ h2⟩⟩

theorem θd : D'.θd = D.θd := by
  rw [Data.θd, Data.θd, (S.symm.twoStateAngles_subset).antisymm S.twoStateAngles_subset]

theorem turnAngles_subset : D.turnAngles ⊆ D'.turnAngles := fun θ' h => by
  obtain ⟨h1, s, hs, h2⟩ := h
  refine ⟨h1, k * s, mul_pos S.k_pos hs, ?_⟩
  rw [ofReal_mul, mul_assoc]; exact S.isShockState h2

theorem θs : D'.θs = D.θs := by
  rw [Data.θs, Data.θs, (S.symm.turnAngles_subset).antisymm S.turnAngles_subset]

end Scaled

/-! ## The map of the plane -/

/-- `x ↦ k x`. -/
noncomputable def dil {k : ℝ} (hk : 0 < k) : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (k : ℂ) (ofReal_ne_zero.2 hk.ne')

theorem dil_apply (hk : 0 < k) (x : ℂ) : dil hk x = k * x := rfl

theorem mem_dil (hk : 0 < k) {s : Set ℂ} {x : ℂ} : (k * x : ℂ) ∈ dil hk '' s ↔ x ∈ s :=
  (dil hk).injective.mem_set_image

theorem dil_surj (hk : 0 < k) (y : ℂ) : ∃ x, y = k * x :=
  ⟨(k : ℂ)⁻¹ * y, by rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hk.ne')]⟩

theorem mul_smul_comb (k a b : ℝ) (p q : ℂ) : a • (k * p : ℂ) + b • (k * q : ℂ) = k * (a • p + b • q) := by
  simp only [real_smul]; ring

theorem dil_segment (hk : 0 < k) (p q : ℂ) : dil hk '' segment ℝ p q = segment ℝ (k * p : ℂ) (k * q) := by
  ext y
  obtain ⟨x, rfl⟩ := dil_surj hk y
  rw [mem_dil]
  have hk' := ofReal_ne_zero.2 hk.ne'
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩; exact ⟨a, b, ha, hb, hab, mul_smul_comb _ _ _ _ _⟩
  · rintro ⟨a, b, ha, hb, hab, h⟩
    rw [mul_smul_comb] at h
    exact ⟨a, b, ha, hb, hab, mul_left_cancel₀ hk' h⟩

theorem dil_openSegment (hk : 0 < k) {p q x : ℂ} (h : (k * x : ℂ) ∈ openSegment ℝ (k * p : ℂ) (k * q)) :
    x ∈ openSegment ℝ p q := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := h
  rw [mul_smul_comb] at h
  exact ⟨a, b, ha, hb, hab, mul_left_cancel₀ (ofReal_ne_zero.2 hk.ne') h⟩

theorem inv_dil (hk : 0 < k) (x : ℂ) : (k : ℂ)⁻¹ * (k * x) = x :=
  inv_mul_cancel_left₀ (ofReal_ne_zero.2 hk.ne') x

theorem sub_dil (k : ℝ) (x y : ℂ) : (k * y - k * x : ℂ) = k * (y - x) := (mul_sub _ _ _).symm

theorem mem_ball_dil (hk : 0 < k) {x y : ℂ} {ε : ℝ} (h : (k * y : ℂ) ∈ Metric.ball (k * x : ℂ) (k * ε)) :
    y ∈ Metric.ball x ε := by
  rw [mem_ball_iff_norm, sub_dil, norm_mul, norm_real, Real.norm_of_nonneg hk.le] at h
  exact mem_ball_iff_norm.2 (lt_of_mul_lt_mul_left h hk.le)

/-- `(k x)` tends into `s` scaled when `x` tends into `s`. -/
theorem tendsto_undil (hk : 0 < k) (s : Set ℂ) (x : ℂ) :
    Tendsto (fun y : ℂ => (k : ℂ)⁻¹ * y) (𝓝[dil hk '' s] (k * x)) (𝓝[s] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (continuous_const_mul (k : ℂ)⁻¹).tendsto (k * x)
    rw [inv_dil hk] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z, rfl⟩ := dil_surj hk y
    rw [inv_dil hk]; exact (mem_dil hk).1 hy

theorem continuousOn_dil {E : Type*} [TopologicalSpace E] (hk : 0 < k) {s : Set ℂ} {g : ℂ → E}
    (h : ContinuousOn g s) : ContinuousOn (fun y : ℂ => g ((k : ℂ)⁻¹ * y)) (dil hk '' s) := by
  intro y hy
  obtain ⟨x, rfl⟩ := dil_surj hk y
  have := (h x ((mem_dil hk).1 hy)).tendsto.comp (tendsto_undil hk s x)
  rw [ContinuousWithinAt, inv_dil hk]; exact this

theorem contDiff_undil {n : WithTop ℕ∞} : ContDiff ℝ n fun y : ℂ => (k : ℂ)⁻¹ * y := by fun_prop

theorem undil_eq (k : ℝ) : (fun y : ℂ => (k : ℂ)⁻¹ * y) = fun y => 0 + k⁻¹ • y := by
  ext1 y; rw [zero_add, real_smul, ofReal_inv]

/-- The potential `k² ϕ(x/k)`. -/
noncomputable def dilφ (k : ℝ) (φ : ℂ → ℝ) (y : ℂ) : ℝ := k ^ 2 * φ ((k : ℂ)⁻¹ * y)

theorem dilφ_apply (hk : 0 < k) (φ : ℂ → ℝ) (x : ℂ) : dilφ k φ (k * x) = k ^ 2 * φ x := by
  rw [dilφ, inv_dil hk]

theorem contDiffAt_dilφ (hk : 0 < k) {n : WithTop ℕ∞} {φ : ℂ → ℝ} {x : ℂ} (h : ContDiffAt ℝ n φ x) :
    ContDiffAt ℝ n (dilφ k φ) (k * x) := by
  refine contDiffAt_const.mul (ContDiffAt.comp (k * x : ℂ) ?_ contDiff_undil.contDiffAt)
  rwa [inv_dil hk]

theorem hasFDerivAt_dilφ (hk : 0 < k) {φ : ℂ → ℝ} {x v : ℂ} (h : HasFDerivAt φ (dotL v) x) :
    HasFDerivAt (dilφ k φ) (dotL (k * v)) (k * x) := by
  have h1 : HasFDerivAt (fun y : ℂ => (k : ℂ)⁻¹ * y) ((k⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) (k * x) := by
    have := (hasFDerivAt_id (𝕜 := ℝ) (k * x : ℂ)).const_smul (k⁻¹ : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change (k : ℂ)⁻¹ * y = (k⁻¹ : ℝ) • y
    rw [real_smul, ofReal_inv]
  have h2 : HasFDerivAt φ (dotL v) ((k : ℂ)⁻¹ * (k * x)) := by rwa [inv_dil hk]
  refine ((h2.comp (k * x : ℂ) h1).const_mul (k ^ 2)).congr_fderiv ?_
  ext z
  change k ^ 2 * dotL v ((k⁻¹ : ℝ) • z) = dotL (k * v) z
  rw [map_smul, dotL_apply, dotL_apply, dot_k_left, smul_eq_mul]
  field_simp

theorem hess_dilφ (hk : 0 < k) (φ : ℂ → ℝ) (x : ℂ) :
    fderiv ℝ (fderiv ℝ (dilφ k φ)) (k * x) = fderiv ℝ (fderiv ℝ φ) x := by
  have h1 : dilφ k φ = fun y => (fun z => k ^ 2 * φ z) (0 + k⁻¹ • y) := by
    ext1 y; rw [dilφ, congrFun (undil_eq k) y]
  have h3 : (0 : ℂ) + k⁻¹ • (k * x : ℂ) = x := by
    rw [zero_add, real_smul, ofReal_inv, inv_dil hk]
  have h4 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E),
      fderiv ℝ (fun z => k ^ 2 • g z) = fun z => k ^ 2 • fderiv ℝ g z := by
    intro E _ _ g; ext1 z
    letI := invertibleOfNonzero (pow_ne_zero 2 hk.ne')
    exact fderiv_const_smul_of_invertible (f := g) (k ^ 2)
  rw [h1, fderiv_affine₂ (fun z => k ^ 2 * φ z) 0 k⁻¹]
  simp only
  rw [h3]
  have h5 : fderiv ℝ (fderiv ℝ fun z => k ^ 2 * φ z) = fun z => k ^ 2 • fderiv ℝ (fderiv ℝ φ) z := by
    rw [show (fun z => k ^ 2 * φ z) = fun z => k ^ 2 • φ z from rfl, h4]
    exact h4 (fderiv ℝ φ)
  rw [h5, smul_smul]
  have : k⁻¹ * k⁻¹ * k ^ 2 = 1 := by field_simp
  rw [this, one_smul]

theorem tendsto_fderiv_undil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hk : 0 < k) {W : ℂ → E}
    {Ω : Set ℂ} {x : ℂ} {l : ℂ →L[ℝ] E} (h : Tendsto (fderiv ℝ W) (𝓝[Ω] x) (𝓝 l)) :
    Tendsto (fderiv ℝ fun y : ℂ => W ((k : ℂ)⁻¹ * y)) (𝓝[dil hk '' Ω] (k * x)) (𝓝 (k⁻¹ • l)) := by
  have e : (fun y : ℂ => W ((k : ℂ)⁻¹ * y)) = fun y => W (0 + k⁻¹ • y) := by
    ext1 y; rw [congrFun (undil_eq k) y]
  rw [e, fderiv_affine]
  have h2 := (h.comp (tendsto_undil hk Ω x)).const_smul k⁻¹
  refine h2.congr fun y => ?_
  rw [Function.comp_apply, congrFun (undil_eq k) y]

/-- A graph in other units. -/
noncomputable def dilg (k : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := k * g (k⁻¹ * t)

theorem dilg_apply (hk : 0 < k) (g : ℝ → ℝ) (t : ℝ) : dilg k g (k * t) = k * g t := by
  rw [dilg, inv_mul_cancel_left₀ hk.ne']

theorem contDiff_dilg {n : WithTop ℕ∞} {g : ℝ → ℝ} (h : ContDiff ℝ n g) : ContDiff ℝ n (dilg k g) :=
  contDiff_const.mul (h.comp (contDiff_const.mul contDiff_id))

theorem sonicPt_k (k θ q₂ c₂ α : ℝ) : sonicPt θ (k * q₂) (k * c₂) α = k * sonicPt θ q₂ c₂ α := by
  simp only [sonicPt, ofReal_mul]; ring

theorem eS₁_k (S : Scaled D D' r k) (θ q₂ : ℝ) : eS₁ D' θ (k * q₂) = eS₁ D θ q₂ := by
  have hk := S.k_pos
  have h1 : ((D'.u₁ : ℂ) - ((k * q₂ : ℝ) : ℂ) * wedgeDir θ) = k * ((D.u₁ : ℂ) - q₂ * wedgeDir θ) := by
    rw [S.u₁, ofReal_mul, ofReal_mul]; ring
  rw [eS₁, eS₁, h1, norm_mul, norm_real, Real.norm_of_nonneg hk.le, S.u₁, mul_inv, neg_inj]
  apply Complex.ext
  · rw [re_ofReal_mul, re_ofReal_mul]; field_simp
  · rw [im_ofReal_mul, im_ofReal_mul]; field_simp

theorem frame_k (k : ℝ) (ν x y : ℂ) : dot ν (k * y - k * x) = k * dot ν (y - x) := by
  rw [sub_dil, dot_k_right]

/-- The part without state (2), in other units. -/
noncomputable def coreMap (S : Scaled D D' r k) (F : FlowCore D θ) : FlowCore D' θ where
  Ω := dil S.k_pos '' F.Ω
  Γshock := dil S.k_pos '' F.Γshock
  Γsonic := dil S.k_pos '' F.Γsonic
  P₁ := k * F.P₁
  P₂ := k * F.P₂
  T₄ := k * F.T₄
  σ := fun t => k * F.σ t
  ν := fun y => F.ν ((k : ℂ)⁻¹ * y)
  φ := dilφ k F.φ
  V := fun y => k * F.V ((k : ℂ)⁻¹ * y)
  isOpen := (dil S.k_pos).isOpenMap _ F.isOpen
  bounded := by
    refine (F.bounded.isCompact_closure.image (dil S.k_pos).continuous).isBounded.subset ?_
    exact image_mono subset_closure
  subset_Lam := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := F.subset_Lam hx
    refine ⟨?_, ?_⟩
    · rw [dil_apply, im_ofReal_mul]; exact mul_pos S.k_pos h1
    · rw [dil_apply, dot_k_right]; exact mul_pos S.k_pos h2
  frontier_eq := by
    rw [← (dil S.k_pos).image_frontier, F.frontier_eq, image_union, image_union, image_union,
      dil_segment, dil_segment, mul_zero, ofReal_mul, mul_assoc]
  P₂_im := by rw [im_ofReal_mul, F.P₂_im, mul_zero]
  P₂_re := by rw [re_ofReal_mul]; exact mul_neg_of_pos_of_neg S.k_pos F.P₂_re
  T₄_pos := mul_pos S.k_pos F.T₄_pos
  σ_cont := continuousOn_const.mul F.σ_cont
  σ_zero := by rw [F.σ_zero]
  σ_one := by rw [F.σ_one]
  σ_image := by rw [F.σ_image, image_image]; rfl
  sonic_closed := (dil S.k_pos).isClosedMap _ F.sonic_closed
  P₁_mem := (mem_dil S.k_pos).2 F.P₁_mem
  P₄_mem := by rw [ofReal_mul, mul_assoc]; exact (mem_dil S.k_pos).2 F.P₄_mem
  sonic_sym := by
    have h := (disjoint_image_iff (dil S.k_pos).injective).2 F.sonic_sym
    rwa [dil_segment, mul_zero] at h
  shock_sonic := (disjoint_image_iff (dil S.k_pos).injective).2 F.shock_sonic
  shock_Lam := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := F.shock_Lam hx
    refine ⟨?_, ?_⟩
    · rw [dil_apply, im_ofReal_mul]; exact mul_pos S.k_pos h1
    · rw [dil_apply, dot_k_right]; exact mul_pos S.k_pos h2
  shock_outside := by
    rintro _ ⟨x, hx, rfl⟩
    rw [dil_apply, S.W, normSq_k, S.c₁sq]
    exact mul_le_mul_of_nonneg_left (F.shock_outside x hx) (sq_nonneg k)
  shock_left := by
    rintro _ ⟨x, hx, rfl⟩
    rw [dil_apply, re_ofReal_mul, re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (F.shock_left x hx) S.k_pos.le
  ν_unit := by
    rintro _ ⟨x, hx, rfl⟩
    rw [dil_apply, inv_dil S.k_pos]; exact F.ν_unit x hx
  shock_graph := by
    rintro _ ⟨x, hx, rfl⟩
    have hk := S.k_pos
    obtain ⟨ε, f, hε, h0, h1, h2⟩ := F.shock_graph x hx
    refine ⟨k * ε, dilg k f, mul_pos hk hε, by simp [dilg, h0], ?_, fun y hy => ?_⟩
    · have h3 : HasDerivAt (fun t : ℝ => k⁻¹ * t) k⁻¹ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul k⁻¹
      have h4 : HasDerivAt f 0 (k⁻¹ * 0) := by rwa [mul_zero]
      have h5 := (h4.comp (0 : ℝ) h3).const_mul k
      rw [zero_mul, mul_zero] at h5
      exact h5
    · obtain ⟨z, rfl⟩ := dil_surj hk y
      obtain ⟨h3, h4⟩ := h2 z (mem_ball_dil hk hy)
      rw [mem_dil, mem_dil, dil_apply, inv_dil hk, frame_k, frame_k, dilg_apply hk, h3, h4]
      exact ⟨(mul_lt_mul_iff_right₀ hk).symm, (mul_right_inj' hk.ne').symm⟩
  σ_deriv := fun t ht => by
    obtain ⟨σ', h0, h1, h2⟩ := F.σ_deriv t ht
    refine ⟨k * σ', mul_ne_zero (ofReal_ne_zero.2 S.k_pos.ne') h0, h1.const_mul _, ?_⟩
    rw [inv_dil S.k_pos, dot_k_left, h2, mul_zero]
  ν_cont := by
    have h := continuousOn_dil S.k_pos F.ν_cont
    rwa [image_insert_eq] at h
  ν_P₂ := by rw [inv_dil S.k_pos]; exact F.ν_P₂
  φ_cont := by
    rw [← (dil S.k_pos).image_closure]
    exact continuousOn_const.mul (continuousOn_dil S.k_pos F.φ_cont)
  hasDeriv := by
    rintro _ ⟨x, hx, rfl⟩
    rw [dil_apply, inv_dil S.k_pos]; exact hasFDerivAt_dilφ S.k_pos (F.hasDeriv x hx)
  V_cont := by
    rw [← (dil S.k_pos).image_closure]
    exact continuousOn_const.mul (continuousOn_dil S.k_pos F.V_cont)
  contDiff := by
    rintro _ ⟨x, hx, rfl⟩
    exact contDiffAt_dilφ S.k_pos (F.contDiff x hx)
  equation := by
    rintro _ ⟨x, hx, rfl⟩
    have h := F.equation x hx
    rw [dil_apply, inv_dil S.k_pos, dilφ_apply S.k_pos, hess_dilφ S.k_pos, normSq_k, S.cSq,
      re_ofReal_mul, im_ofReal_mul]
    linear_combination k ^ 2 * h
  elliptic := by
    intro y hy hs
    rw [← (dil S.k_pos).image_closure] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [dil_apply] at hs ⊢
    rw [inv_dil S.k_pos, dilφ_apply S.k_pos, normSq_k, S.cSq]
    exact mul_lt_mul_of_pos_left (F.elliptic x hx fun h => hs ((mem_dil S.k_pos).2 h))
      (pow_pos S.k_pos 2)
  shock_eq := by
    rintro _ ⟨x, hx, rfl⟩
    rw [dil_apply, dilφ_apply S.k_pos, S.φ₁, F.shock_eq x hx]
  shock_mass := by
    rintro _ ⟨x, hx, rfl⟩
    have h := F.shock_mass x hx
    rw [dil_apply, inv_dil S.k_pos, dilφ_apply S.k_pos, normSq_k, S.dens, S.W, dot_k_left, dot_k_left,
      S.ρ₁]
    linear_combination r * k * h
  slip_wedge := by
    intro y hy
    obtain ⟨x, rfl⟩ := dil_surj S.k_pos y
    rw [inv_dil S.k_pos, dot_k_left, F.slip_wedge x, mul_zero]
    refine dil_openSegment S.k_pos ?_
    rwa [mul_zero, ← mul_assoc, ← ofReal_mul]
  slip_sym := by
    intro y hy
    obtain ⟨x, rfl⟩ := dil_surj S.k_pos y
    rw [inv_dil S.k_pos, im_ofReal_mul, F.slip_sym x, mul_zero]
    refine dil_openSegment S.k_pos ?_
    rwa [mul_zero]

theorem speed_k (S : Scaled D D' r k) (q₂ : ℝ) :
    D'.ξ₀ / Real.cos θ - k * q₂ = k * (D.ξ₀ / Real.cos θ - q₂) := by
  rw [S.ξ₀]; ring

theorem image_sonic (hk : 0 < k) (θ q₂ c₂ : ℝ) (s : Set ℝ) :
    dil hk '' (sonicPt θ q₂ c₂ '' s) = sonicPt θ (k * q₂) (k * c₂) '' s := by
  rw [image_image]
  exact image_congr fun α _ => (sonicPt_k k θ q₂ c₂ α).symm

/-- A detached reflection, in other units. -/
noncomputable def reflMap (S : Scaled D D' r k) (R : DetachedReflection D θ) : DetachedReflection D' θ where
  toFlowCore := coreMap S R.toFlowCore
  q₂ := k * R.q₂
  c₂ := k * R.c₂
  c₂_pos := mul_pos S.k_pos R.c₂_pos
  state₂ := by
    rw [speed_k S]
    rcases R.state₂ with ⟨h1, ⟨α, hα, h2, h3⟩, h4⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨mul_lt_mul_of_pos_left h1 S.k_pos, ⟨α, hα, ?_, ?_⟩, ?_⟩
      · change dil S.k_pos '' R.Γsonic = _
        rw [h2, image_sonic]
      · change (k * R.P₁ : ℂ) = _
        rw [h3, sonicPt_k]
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨h5, h6⟩ := h4 x hx
        change dilφ k R.φ (k * x) = _ ∧ k * R.V ((k : ℂ)⁻¹ * (k * x)) = _ - k * x
        rw [dilφ_apply S.k_pos, inv_dil S.k_pos, h5, h6]
        exact ⟨(S.φ₂ _ _ _).symm, by rw [ofReal_mul]; ring⟩
    · refine Or.inr ⟨?_, ?_⟩
      · change dil S.k_pos '' R.Γsonic = _
        rw [h1, image_singleton, dil_apply, S.P₀]
      · change dilφ k R.φ _ = _
        rw [S.P₀, dilφ_apply S.k_pos, h2, S.φ₂]

theorem dil_eq_singleton (hk : 0 < k) {s : Set ℂ} {p : ℂ} (h : dil hk '' s = {(k * p : ℂ)}) : s = {p} := by
  rw [← dil_apply hk, ← image_singleton] at h
  exact (dil hk).injective.image_injective h

theorem dist_dil (hk : 0 < k) (x y : ℂ) : dist (k * x : ℂ) (k * y) = k * dist x y := by
  rw [dist_eq_norm, sub_dil, norm_mul, norm_real, Real.norm_of_nonneg hk.le, dist_eq_norm]

/-- **An admissible solution, in other units.** -/
noncomputable def admMap (S : Scaled D D' r k) (R : Admissible D θ) : Admissible D' θ where
  toDetachedReflection := reflMap S R.toDetachedReflection
  connected := R.connected.image _ (dil S.k_pos).continuous.continuousOn
  σ_inj := fun s hs t ht h => R.σ_inj hs ht (mul_left_cancel₀ (ofReal_ne_zero.2 S.k_pos.ne') h)
  shock_strict := by
    rintro _ ⟨x, hx, rfl⟩
    rw [dil_apply, S.W, normSq_k, S.c₁sq]
    exact mul_lt_mul_of_pos_left (R.shock_strict x hx) (pow_pos S.k_pos 2)
  shock_right := by
    rintro _ ⟨x, hx, rfl⟩
    change (k * R.P₂ : ℂ).re ≤ (k * x : ℂ).re
    rw [re_ofReal_mul, re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (R.shock_right x hx) S.k_pos.le
  P₂_left := by
    change k * R.c₂ < _ - k * R.q₂ → (k * R.P₂ : ℂ).re < _ ∧ (k * R.P₂ : ℂ).re ≤ (k * R.P₁ : ℂ).re
    rw [speed_k S, re_ofReal_mul, re_ofReal_mul, S.c₁sq, S.u₁, Real.sqrt_mul (sq_nonneg k),
      Real.sqrt_sq S.k_pos.le, ← mul_sub]
    intro h
    obtain ⟨h1, h2⟩ := R.P₂_left (lt_of_mul_lt_mul_left h S.k_pos.le)
    exact ⟨mul_lt_mul_of_pos_left h1 S.k_pos, mul_le_mul_of_nonneg_left h2 S.k_pos.le⟩
  state₂_is := by
    have h := S.isState₂ R.state₂_is
    rwa [mul_sub, ← mul_assoc, ← ofReal_mul, ← S.P₀] at h
  state₂_weak := by
    intro q hq
    obtain ⟨p, rfl⟩ := dil_surj S.k_pos q
    have hp := S.symm.isState₂ hq
    rw [ofReal_inv, inv_dil S.k_pos] at hp
    change D'.ρ (normSq (((k * R.q₂ : ℝ) : ℂ) * wedgeDir θ - D'.P₀ θ)) _ ≤ _
    rw [S.P₀, S.φ₁, ofReal_mul, mul_assoc, ← mul_sub, normSq_k, normSq_k, S.dens, S.dens]
    exact mul_le_mul_of_nonneg_left (R.state₂_weak p hp) S.r_pos.le
  c₂_eq := by
    change (k * R.c₂) ^ 2 = D'.cSq (normSq (((k * R.q₂ : ℝ) : ℂ) * wedgeDir θ - D'.P₀ θ)) _
    rw [S.P₀, S.φ₁, ofReal_mul, mul_assoc, ← mul_sub, normSq_k, S.cSq, mul_pow, R.c₂_eq]
  P₁_on := by
    change D'.φ₁ (k * R.P₁) = D'.φ₂ θ (k * R.q₂) (k * R.P₁)
    rw [S.φ₁, S.φ₂, R.P₁_on]
  P₁_near := by
    change k * R.c₂ < _ - k * R.q₂ → ∀ y, normSq (y - ((k * R.q₂ : ℝ) : ℂ) * wedgeDir θ) = (k * R.c₂) ^ 2 →
      D'.φ₁ y = D'.φ₂ θ (k * R.q₂) y → dist (D'.P₀ θ) (k * R.P₁) ≤ dist (D'.P₀ θ) y
    rw [speed_k S]
    intro h y h1 h2
    obtain ⟨x, rfl⟩ := dil_surj S.k_pos y
    have hk2 := (pow_pos S.k_pos 2).ne'
    rw [S.P₀, dist_dil S.k_pos, dist_dil S.k_pos]
    refine mul_le_mul_of_nonneg_left (R.P₁_near (lt_of_mul_lt_mul_left h S.k_pos.le) x ?_ ?_) S.k_pos.le
    · rw [ofReal_mul, mul_assoc, ← mul_sub, normSq_k, mul_pow] at h1
      exact mul_left_cancel₀ hk2 h1
    · rw [S.φ₁, S.φ₂] at h2
      exact mul_left_cancel₀ hk2 h2
  regime := by
    intro h
    change D'.ξ₀ / Real.cos θ - k * R.q₂ ≤ k * R.c₂
    rw [S.P₀] at h
    rw [speed_k S]
    exact mul_le_mul_of_nonneg_left (R.regime (dil_eq_singleton S.k_pos h)) S.k_pos.le
  grad_P₀ := by
    intro h
    rw [S.P₀] at h
    change k * R.V ((k : ℂ)⁻¹ * D'.P₀ θ) = ((k * R.q₂ : ℝ) : ℂ) * wedgeDir θ - D'.P₀ θ
    rw [S.P₀, inv_dil S.k_pos, R.grad_P₀ (dil_eq_singleton S.k_pos h), ofReal_mul]; ring
  shock_C2 := by
    rintro _ ⟨x, hx, rfl⟩
    have hk := S.k_pos
    obtain ⟨e, ε, g, he, hε, hg, h⟩ := R.shock_C2 x hx
    refine ⟨e, k * ε, dilg k g, he, mul_pos hk hε, contDiff_dilg hg, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := dil_surj hk y
    change (k * z : ℂ) ∈ dil hk '' R.Γshock ↔ _
    rw [mem_dil, h z (mem_ball_dil hk hy), dot_k_right, dot_k_right, dilg_apply hk]
    exact (mul_right_inj' hk.ne').symm
  shock_C1 := by
    have hk := S.k_pos
    obtain ⟨e, ε, g, he, hε, hg, h⟩ := R.shock_C1
    refine ⟨e, k * ε, dilg k g, he, mul_pos hk hε, contDiff_dilg hg, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := dil_surj hk y
    change ((k * z : ℂ) ∈ insert (dil hk R.P₂) (dil hk '' R.Γshock) ∨
      (starRingEnd ℂ) (k * z) ∈ dil hk '' R.Γshock) ↔ _
    rw [← image_insert_eq, map_mul, conj_ofReal, mem_dil, mem_dil, h z (mem_ball_dil hk hy), dot_k_right,
      dot_k_right, dilg_apply hk]
    exact (mul_right_inj' hk.ne').symm
  contDiff₃ := by
    rintro _ ⟨x, hx, rfl⟩
    exact (contDiffAt_dilφ S.k_pos (R.contDiff₃.contDiffAt (R.isOpen.mem_nhds hx))).contDiffWithinAt
  smooth := by
    have hk := S.k_pos
    change ∀ y ∈ closure (dil hk '' R.Ω), y ∉ dil hk '' R.Γsonic → y ≠ k * R.P₂ → y ≠ 0 →
      (∃ l, Tendsto (fderiv ℝ (fderiv ℝ (dilφ k R.φ))) (𝓝[dil hk '' R.Ω] y) (𝓝 l)) ∧
        ∃ l, Tendsto (fderiv ℝ (fderiv ℝ (fderiv ℝ (dilφ k R.φ)))) (𝓝[dil hk '' R.Ω] y) (𝓝 l)
    rw [← (dil hk).image_closure]
    rintro _ ⟨x, hx, rfl⟩ h1 h2 h3
    obtain ⟨⟨l, h4⟩, l', h5⟩ := R.smooth x hx (fun h => h1 ((mem_dil hk).2 h)) (fun h => h2 (by rw [h]; rfl))
      (fun h => h3 (by rw [h, dil_apply, mul_zero]))
    have he : fderiv ℝ (fderiv ℝ (dilφ k R.φ)) = fun y : ℂ => fderiv ℝ (fderiv ℝ R.φ) ((k : ℂ)⁻¹ * y) := by
      ext1 y
      obtain ⟨z, rfl⟩ := dil_surj hk y
      rw [hess_dilφ hk, inv_dil hk]
    rw [he]
    exact ⟨⟨l, h4.comp (tendsto_undil hk _ x)⟩, k⁻¹ • l',
      tendsto_fderiv_undil (W := fderiv ℝ (fderiv ℝ R.φ)) hk h5⟩
  between := by
    rintro _ ⟨x, hx, rfl⟩
    change D'.φ₂ θ (k * R.q₂) (k * x) ≤ dilφ k R.φ (k * x) ∧ dilφ k R.φ (k * x) ≤ D'.φ₁ (k * x)
    rw [S.φ₁, S.φ₂, dilφ_apply S.k_pos]
    exact ⟨mul_le_mul_of_nonneg_left (R.between x hx).1 (sq_nonneg k),
      mul_le_mul_of_nonneg_left (R.between x hx).2 (sq_nonneg k)⟩
  mono_S₁ := by
    rintro _ ⟨x, hx, rfl⟩
    change dot ((D'.u₁ : ℂ) - k * x - k * R.V ((k : ℂ)⁻¹ * (k * x))) (eS₁ D' θ (k * R.q₂)) ≤ 0
    rw [S.W, inv_dil S.k_pos, ← mul_sub, eS₁_k S, dot_k_left]
    exact mul_nonpos_of_nonneg_of_nonpos S.k_pos.le (R.mono_S₁ x hx)
  mono_ξ₂ := by
    rintro _ ⟨x, hx, rfl⟩
    change ((D'.u₁ : ℂ) - k * x - k * R.V ((k : ℂ)⁻¹ * (k * x))).im ≤ 0
    rw [S.W, inv_dil S.k_pos, ← mul_sub, im_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos S.k_pos.le (R.mono_ξ₂ x hx)

namespace Scaled
variable (S : Scaled D D' r k)
include S

theorem separationAngles_subset : separationAngles D ⊆ separationAngles D' := by
  rintro θ' ⟨h1, h2⟩
  have hk := S.k_pos
  refine ⟨by rw [S.θd]; exact h1, fun ρ hρ => ?_⟩
  obtain ⟨ε, hε, H⟩ := h2 (k⁻¹ * ρ) (by positivity)
  refine ⟨k * ε, by positivity, fun θ hθ R x hx y hy hd => ?_⟩
  obtain ⟨a, rfl⟩ := dil_surj hk x
  obtain ⟨b, rfl⟩ := dil_surj hk y
  have hback : ∀ z : ℂ, z = ((k⁻¹ : ℝ) : ℂ) * (k * z) := fun z => by rw [ofReal_inv, inv_dil hk]
  rw [S.P₀, dist_dil hk] at hd
  rw [dist_dil hk]
  refine mul_le_mul_of_nonneg_left (H θ hθ (admMap S.symm R) a ?_ b ?_ ?_) hk.le
  · change a ∈ dil S.symm.k_pos '' R.Γshock
    rw [hback a]; exact (mem_dil _).2 hx
  · change b ∈ segment ℝ (0 : ℂ) (((k⁻¹ * R.T₄ : ℝ) : ℂ) * wedgeDir θ)
    have h3 := (mem_dil S.symm.k_pos).2 hy
    rw [dil_segment, mul_zero, ← mul_assoc, ← ofReal_mul, ← hback] at h3
    exact h3
  · rwa [inv_mul_le_iff₀ hk]

/-- The critical angle doesn't depend on the units. -/
theorem θc : θc D' = CriticalAngle.θc D := by
  rw [CriticalAngle.θc, CriticalAngle.θc,
    (S.symm.separationAngles_subset).antisymm S.separationAngles_subset]

end Scaled

/-- `D` in the units with `ρ₁ = c₁ = 1`. -/
noncomputable def unitData (D : Data) : Data where
  γ := D.γ
  ρ₀ := D.ρ₁⁻¹ * D.ρ₀
  ρ₁ := 1
  u₁ := (Real.sqrt D.c₁sq)⁻¹ * D.u₁
  ξ₀ := (Real.sqrt D.c₁sq)⁻¹ * D.ξ₀
  one_lt_γ := D.one_lt_γ
  ρ₀_pos := mul_pos (inv_pos.2 D.ρ₁_pos) D.ρ₀_pos
  ρ₀_lt := by rw [inv_mul_lt_iff₀ D.ρ₁_pos, mul_one]; exact D.ρ₀_lt
  u₁_pos := mul_pos (inv_pos.2 (Real.sqrt_pos.2 D.c₁sq_pos)) D.u₁_pos
  bernoulli := by
    have h := D.bernoulli
    have hc := D.c₁sq_pos
    have h2 : (Real.sqrt D.c₁sq)⁻¹ ^ 2 = D.c₁sq⁻¹ := by rw [inv_pow, Real.sq_sqrt hc.le]
    rw [Real.one_rpow, Real.mul_rpow (inv_pos.2 D.ρ₁_pos).le D.ρ₀_pos.le, Real.inv_rpow D.ρ₁_pos.le, ← h]
    change _ = D.c₁sq⁻¹ * (D.c₁sq + _)
    rw [mul_add, inv_mul_cancel₀ hc.ne']
    linear_combination (D.γ - 1) * (D.u₁ ^ 2 / 2 - D.u₁ * D.ξ₀) * h2
  mass := by
    have h := D.mass
    have h1 := D.ρ₁_pos.ne'
    have h2 : D.u₁ - D.ξ₀ = -(D.ρ₁⁻¹ * D.ρ₀ * D.ξ₀) := by field_simp; linarith
    linear_combination (Real.sqrt D.c₁sq)⁻¹ * h2

theorem scaled_unit (D : Data) : Scaled D (unitData D) D.ρ₁⁻¹ (Real.sqrt D.c₁sq)⁻¹ where
  r_pos := inv_pos.2 D.ρ₁_pos
  k_pos := inv_pos.2 (Real.sqrt_pos.2 D.c₁sq_pos)
  rk := by rw [Real.inv_rpow D.ρ₁_pos.le, inv_pow, Real.sq_sqrt D.c₁sq_pos.le]; rfl
  γ := rfl
  ρ₀ := rfl
  ρ₁ := (inv_mul_cancel₀ D.ρ₁_pos.ne').symm
  u₁ := rfl
  ξ₀ := rfl

theorem unit_u₁ (D : Data) (hu : D.c₁sq < D.u₁ ^ 2) : 1 < (unitData D).u₁ := by
  have hc := Real.sqrt_pos.2 D.c₁sq_pos
  change 1 < (Real.sqrt D.c₁sq)⁻¹ * D.u₁
  rw [lt_inv_mul_iff₀ hc, mul_one]
  exact (Real.sqrt_lt' D.u₁_pos).2 hu

end CriticalAngle
