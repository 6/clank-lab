import WedgeShock.Estimate

/-! # The interior estimate for a fixed radius, from the case `r = 1`

`InteriorEstimateOne` is [B] Theorem 4.2.1 for `r = 1`. Translation and scaling give `InteriorEstimate`: with
`w(y) = v(x₀ + r y)` the coefficients satisfy the same conditions with `r λ` in place of `λ`. -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock

/-- **[B] Theorem 4.2.1 for `r = 1`**; the quotation is at `Cited.InteriorEstimateOne`. The norms on `ℝ² × ℝ` and of
the derivatives are operator norms; the source sums over multi-indices, which changes only constants. -/
def InteriorEstimateOne : Prop :=
  ∀ lam M α : ℝ, 0 < lam → 0 < α → α < 1 → ∃ C > 0,
    ∀ (a : Fin 2 → Fin 2 → ℂ × ℝ → ℂ → ℝ) (b : ℂ × ℝ → ℂ → ℝ) (f v : ℂ → ℝ) (m₁ m₂ : ℝ),
      (∀ j k q x, a j k q x = a k j q x) →
      (∀ j k, ∀ x ∈ Metric.ball (0 : ℂ) 2, ContDiff ℝ 1 fun q => a j k q x) →
      (∀ x ∈ Metric.ball (0 : ℂ) 2, ContDiff ℝ 1 fun q => b q x) →
      (∀ x ∈ Metric.ball (0 : ℂ) 2, ∀ ξ : Fin 2 → ℝ,
        lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ ∑ j, ∑ k, a j k (grad v x, v x) x * ξ j * ξ k ∧
        ∑ j, ∑ k, a j k (grad v x, v x) x * ξ j * ξ k ≤ lam⁻¹ * (ξ 0 ^ 2 + ξ 1 ^ 2)) →
      (∀ j k q, HolderLE α (Metric.ball (0 : ℂ) 2) (a j k q) lam⁻¹) →
      (∀ q, HolderLE α (Metric.ball (0 : ℂ) 2) (fun x => fderiv ℝ (fun q => b q x) q) lam⁻¹) →
      (∀ j k q, ∀ x ∈ Metric.ball (0 : ℂ) 2, ‖fderiv ℝ (fun q => a j k q x) q‖ ≤ lam⁻¹) →
      (∀ x ∈ Metric.ball (0 : ℂ) 2, b 0 x = 0) →
      (∃ N, C2HolderLE α (Metric.ball (0 : ℂ) 2) v N) →
      (∀ x ∈ Metric.ball (0 : ℂ) 2,
        ∑ j, ∑ k, a j k (grad v x, v x) x * hess v x j k + b (grad v x, v x) x = f x) →
      (∀ x ∈ Metric.ball (0 : ℂ) 2, |v x| ≤ m₁) →
      HolderLE α (Metric.ball (0 : ℂ) 2) f m₂ → m₁ + m₂ ≤ M →
      C2HolderLE α (Metric.ball (0 : ℂ) 1) v (C * (m₁ + m₂))

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem holder_nonneg {α : ℝ} {Ω : Set ℂ} {w : ℂ → E} {N : ℝ} (h : HolderLE α Ω w N) : 0 ≤ N := by
  obtain ⟨a, b, ha, hb, hN, -⟩ := h; linarith

theorem norm_smul_id {c : ℝ} (hc : 0 ≤ c) : ‖c • ContinuousLinearMap.id ℝ E‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun z => by
    change ‖c • z‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hc]

/-- Hölder bounds under an affine change of variables and a linear map of the values. -/
theorem holder_scale {α t κ K : ℝ} {Ω Ω' : Set ℂ} {p : ℂ} {w : ℂ → E} {N : ℝ} (h : HolderLE α Ω w N)
    (ht : 0 < t) (hmap : ∀ y ∈ Ω', p + t • y ∈ Ω) (T : E →L[ℝ] G) (hκ : ‖T‖ ≤ κ) (hK : κ ≤ K)
    (hK' : κ * t ^ α ≤ K) : HolderLE α Ω' (fun y => T (w (p + t • y))) (K * N) := by
  obtain ⟨a, b, ha, hb, hN, h1, h2⟩ := h
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have hK0 : 0 ≤ K := hκ0.trans hK
  refine ⟨K * a, K * b, by positivity, by positivity, ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [← mul_add]; exact mul_le_mul_of_nonneg_left hN hK0
  · exact (T.le_of_opNorm_le hκ _).trans (mul_le_mul hK (h1 _ (hmap x hx)) (norm_nonneg _) hK0)
  · rw [← map_sub]
    have h3 := h2 _ (hmap x hx) _ (hmap y hy)
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
      Real.mul_rpow ht.le (norm_nonneg _)] at h3
    have h4 : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    calc _ ≤ κ * ‖w (p + t • x) - w (p + t • y)‖ := T.le_of_opNorm_le hκ _
      _ ≤ κ * (b * (t ^ α * ‖x - y‖ ^ α)) := mul_le_mul_of_nonneg_left h3 hκ0
      _ = κ * t ^ α * (b * ‖x - y‖ ^ α) := by ring
      _ ≤ K * (b * ‖x - y‖ ^ α) := mul_le_mul_of_nonneg_right hK' (by positivity)
      _ = _ := by ring

theorem fderiv_affine (v : ℂ → E) (p : ℂ) (t : ℝ) :
    fderiv ℝ (fun y => v (p + t • y)) = fun y => t • fderiv ℝ v (p + t • y) := by
  ext1 y
  have h := fderiv_comp_smul (𝕜 := ℝ) (f := fun z => v (p + z)) (x := y) t
  rw [fderiv_comp_add_left] at h
  exact h

theorem fderiv_affine₂ (v : ℂ → ℝ) (p : ℂ) (t : ℝ) :
    fderiv ℝ (fderiv ℝ fun y => v (p + t • y)) =
      fun y => (t * t) • fderiv ℝ (fderiv ℝ v) (p + t • y) := by
  rw [fderiv_affine]
  ext1 y
  have h := congrFun (fderiv_affine (fderiv ℝ v) p t) y
  have h2 : fderiv ℝ (fun y => t • fderiv ℝ v (p + t • y)) y =
      t • fderiv ℝ (fun y => fderiv ℝ v (p + t • y)) y := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · letI := invertibleOfNonzero ht
      exact fderiv_const_smul_of_invertible (f := fun y => fderiv ℝ v (p + t • y)) t
  rw [h2, h, smul_smul]

/-- `C^{2,α}` bounds under an affine change of variables. -/
theorem c2_scale {α t K : ℝ} {Ω Ω' : Set ℂ} {p : ℂ} {v : ℂ → ℝ} {N : ℝ} (h : C2HolderLE α Ω v N)
    (ht : 0 < t) (hmap : ∀ y ∈ Ω', p + t • y ∈ Ω) (h0 : 1 ≤ K) (h1 : t ≤ K) (h2 : t * t ≤ K)
    (h3 : t * t * t ^ α ≤ K) : C2HolderLE α Ω' (fun y => v (p + t • y)) (K * N) := by
  obtain ⟨hv, a, b, c, ha, hb, hN, h4, h5, h6⟩ := h
  have hK : 0 ≤ K := zero_le_one.trans h0
  refine ⟨hv.comp (by fun_prop : ContDiff ℝ 2 fun y : ℂ => p + t • y).contDiffOn hmap,
    K * a, K * b, K * c, by positivity, by positivity, ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left hN hK
  · exact (h4 _ (hmap x hx)).trans (le_mul_of_one_le_left ha h0)
  · rw [fderiv_affine, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul h1 (h5 _ (hmap x hx)) (norm_nonneg _) hK
  · rw [fderiv_affine₂]
    exact holder_scale h6 ht hmap ((t * t) • ContinuousLinearMap.id ℝ _) (norm_smul_id (by positivity))
      h2 h3

end

/-- The map `(p, z) ↦ (p / r, z)`. -/
noncomputable def squeeze (r : ℝ) : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  (r⁻¹ • ContinuousLinearMap.fst ℝ ℂ ℝ).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)

theorem squeeze_apply (r : ℝ) (q : ℂ × ℝ) : squeeze r q = (r⁻¹ • q.1, q.2) := rfl

theorem norm_squeeze {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) : ‖squeeze r‖ ≤ r⁻¹ := by
  have h2 := one_le_inv_iff₀.2 ⟨h0, h1⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [squeeze_apply, Prod.norm_def]
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_fst_le q) (by positivity)
  · exact (norm_snd_le q).trans (le_mul_of_one_le_left (norm_nonneg _) h2)

/-- **The estimate for a fixed radius**, with a constant that may depend on it. -/
theorem interiorEstimate_of_one (H : InteriorEstimateOne) : InteriorEstimate := by
  intro lam M α r hl hα hα1 hr hr1
  obtain ⟨C, hC, HC⟩ := H (lam * r) M α (by positivity) hα hα1
  refine ⟨C, hC, fun a b f v x₀ m₁ m₂ hsym ha hb hell haH hbH had hb0 hvN heq hvm hf hM => ?_⟩
  have hrα : r ^ α ≤ 1 := Real.rpow_le_one hr.le hr1 hα.le
  have hrα0 : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hrr : r * r ≤ 1 := by nlinarith
  have hinv := one_le_inv_iff₀.2 ⟨hr, hr1⟩
  have hmap : ∀ y ∈ Metric.ball (0 : ℂ) 2, x₀ + r • y ∈ Metric.ball x₀ (2 * r) := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  set w : ℂ → ℝ := fun y => v (x₀ + r • y) with hw
  have hw1 : ∀ y, grad w y = r • grad v (x₀ + r • y) := fun y => by
    rw [grad, hw, fderiv_affine]
    apply Complex.ext <;> simp [grad]
  have hw2 : ∀ y j k, hess w y j k = r * r * hess v (x₀ + r • y) j k := fun y j k => by
    rw [hess, hw, fderiv_affine₂]; simp [hess]
  have hq : ∀ y, squeeze r (grad w y, w y) = (grad v (x₀ + r • y), v (x₀ + r • y)) := fun y => by
    rw [squeeze_apply, hw1, inv_smul_smul₀ hr.ne']
  have hlam : lam⁻¹ ≤ (lam * r)⁻¹ := by
    rw [mul_inv]; exact le_mul_of_one_le_right (by positivity) hinv
  have hmono : ∀ {E : Type} [NormedAddCommGroup E] {Ω : Set ℂ} {g : ℂ → E} {N N' : ℝ},
      HolderLE α Ω g N → N ≤ N' → HolderLE α Ω g N' := by
    rintro E _ Ω g N N' ⟨s, t, h1, h2, h3, h4⟩ h; exact ⟨s, t, h1, h2, h3.trans h, h4⟩
  have hid : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
      ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hm2 : 0 ≤ m₂ := holder_nonneg hf
  have key := HC (fun j k q y => a j k (squeeze r q) (x₀ + r • y))
    (fun q y => r * r * b (squeeze r q) (x₀ + r • y)) (fun y => r * r * f (x₀ + r • y)) w m₁ (r * r * m₂)
    (fun j k q y => hsym j k _ _)
    (fun j k y hy => (ha j k _ (hmap y hy)).comp (squeeze r).contDiff)
    (fun y hy => contDiff_const.mul ((hb _ (hmap y hy)).comp (squeeze r).contDiff))
    (fun y hy ξ => by
      simp only [hq]
      obtain ⟨h1, h2⟩ := hell _ (hmap y hy) ξ
      have h3 : 0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by positivity
      exact ⟨(mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hl.le hr1) h3).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hlam h3)⟩)
    (fun j k q => by
      have := holder_scale (haH j k (squeeze r q)) hr hmap (ContinuousLinearMap.id ℝ ℝ) hid le_rfl
        (by rwa [one_mul])
      rw [one_mul] at this
      exact hmono this hlam)
    (fun q => by
      -- the derivative in `q` is composed with `squeeze`
      let T : (ℂ × ℝ →L[ℝ] ℝ) →L[ℝ] (ℂ × ℝ →L[ℝ] ℝ) :=
        (r * r) • (ContinuousLinearMap.compL ℝ (ℂ × ℝ) (ℂ × ℝ) ℝ).flip (squeeze r)
      have hT : ‖T‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
        change ‖(r * r) • z.comp (squeeze r)‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc _ ≤ r * r * (‖z‖ * r⁻¹) := by
              gcongr
              exact (z.opNorm_comp_le _).trans
                (mul_le_mul_of_nonneg_left (norm_squeeze hr hr1) (norm_nonneg _))
          _ = r * ‖z‖ := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
      have := holder_scale (hbH (squeeze r q)) hr hmap T hT le_rfl (by rwa [one_mul])
      rw [one_mul] at this
      obtain ⟨s, t, h1, h2, h3, h4, h5⟩ := hmono this hlam
      have he : ∀ y ∈ Metric.ball (0 : ℂ) 2,
          fderiv ℝ (fun q => r * r * b (squeeze r q) (x₀ + r • y)) q =
            T (fderiv ℝ (fun q => b q (x₀ + r • y)) (squeeze r q)) := by
        intro y hy
        have hd := (((hb _ (hmap y hy)).differentiable (by norm_num) (squeeze r q)).hasFDerivAt.comp q
          (squeeze r).hasFDerivAt).const_mul (r * r)
        exact hd.fderiv
      exact ⟨s, t, h1, h2, h3, fun y hy => by simp only [he y hy]; exact h4 y hy,
        fun y hy z hz => by simp only [he y hy, he z hz]; exact h5 y hy z hz⟩)
    (fun j k q y hy => by
      have hd := ((ha j k _ (hmap y hy)).differentiable (by norm_num) (squeeze r q)).hasFDerivAt.comp q
        (squeeze r).hasFDerivAt
      have h1 := hd.fderiv
      change ‖fderiv ℝ ((fun q => a j k q (x₀ + r • y)) ∘ squeeze r) q‖ ≤ _
      rw [h1, mul_inv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (had j k _ _ (hmap y hy)) (norm_squeeze hr hr1) (norm_nonneg _) (by positivity)))
    (fun y hy => by rw [map_zero, hb0 _ (hmap y hy), mul_zero])
    (by
      obtain ⟨N, hN⟩ := hvN
      exact ⟨1 * N, c2_scale hN hr hmap le_rfl hr1 hrr (by nlinarith)⟩)
    (fun y hy => by
      simp only [hq, hw2, ← heq _ (hmap y hy), Fin.sum_univ_two]; ring)
    (fun y hy => hvm _ (hmap y hy))
    (holder_scale hf hr hmap ((r * r) • ContinuousLinearMap.id ℝ ℝ) (κ := r * r)
      (norm_smul_id (by positivity)) le_rfl (mul_le_of_le_one_right (by positivity) hrα))
    (by nlinarith)
  have hP : r ^ (2 + α) = r * r * r ^ α := by
    rw [Real.rpow_add hr, Real.rpow_two, sq]
  have hP0 : 0 < r * r * r ^ α := by positivity
  have hback : ∀ x ∈ Metric.ball x₀ r, -(r⁻¹ • x₀) + r⁻¹ • x ∈ Metric.ball (0 : ℂ) 1 := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    rw [mem_ball_zero_iff, neg_add_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ hr, mul_one]
    exact hx
  have hfin := c2_scale (K := (r * r * r ^ α)⁻¹) key (inv_pos.2 hr) hback
    ((one_le_inv₀ hP0).2 (by nlinarith))
    (inv_anti₀ hP0 (by nlinarith [mul_pos hr hr]))
    (by rw [← mul_inv]; exact inv_anti₀ hP0 (mul_le_of_le_one_right (by positivity) hrα))
    (by rw [Real.inv_rpow hr.le, ← mul_inv, ← mul_inv])
  have he : (fun x => w (-(r⁻¹ • x₀) + r⁻¹ • x)) = v := by
    ext1 x
    simp only [hw]
    congr 1
    rw [smul_add, smul_neg, smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne']; ring
  rw [he] at hfin
  rw [hP, div_mul_eq_mul_div, div_eq_inv_mul, sq]
  exact hfin

end CriticalAngle
