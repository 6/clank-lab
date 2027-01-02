import Flight.Scattering

/-! # Transverse momentum after scattering -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter
open scoped Topology RealInnerProductSpace

variable [Setting] {M T w : ℝ} {Y U : ℝ → Space}

lemma transverse_change (H : Escape M Y U) (hα : α = 1)
    (A : Space →L[ℝ] ℝ) (hA : A (Y 0) = 0) (hT : 0 ≤ T)
    {D : ℝ} (hD : ∀ t ∈ Icc 0 T, ‖A (U t)‖ ≤ D) :
    ‖A (U T) - A (U 0)‖ ≤ 8*M / (‖Y 0‖ * ‖U 0‖^2) * D := by
  have hM := H.mass
  have hr := H.rpos
  have hw := H.wpos
  have hd := (norm_nonneg _).trans (hD 0 (left_mem_Icc.mpr hT))
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < ‖Y 0‖ + t*‖U 0‖ := by
    have := ht.1
    positivity
  have hi := integral_inverse_sq hr hw (show 0 ≤ 8*M*D/‖U 0‖ by positivity) le_rfl hT
  rw [zero_mul,add_zero,show 8*M*D/‖U 0‖/(‖U 0‖*‖Y 0‖) =
    8*M/(‖Y 0‖*‖U 0‖^2)*D by ring] at hi
  refine le_trans ?_ hi
  apply change_le_integral (f := A ∘ U) hT (continuousOn_const.div (by fun_prop)
    (fun t ht => pow_ne_zero _ (hp t ht).ne'))
  intro t ht
  refine ⟨_, A.hasFDerivAt.comp_hasDerivAt t (H.vel t ht.1),?_⟩
  have hy := H.lower hα le_rfl ht.1
  have h := hp t ht
  have hyt := (half_pos h).trans_le hy
  have hx := change_le_const (f := A ∘ Y) ht.1 (C := D) fun s hs =>
    ⟨_,A.hasFDerivAt.comp_hasDerivAt s (H.pos s hs.1),hD s (Icc_subset_Icc_right ht.2 hs)⟩
  simp only [Function.comp_apply,hA,sub_zero] at hx
  rw [grav,hα,one_mul,show (1:ℝ)+2 = 3 by norm_num,Real.rpow_neg hyt.le,Real.rpow_ofNat,
    map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hM,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (‖Y t‖^3)⁻¹)]
  have hb : (‖Y t‖^3)⁻¹ ≤ (((‖Y 0‖ + t*‖U 0‖)/2)^3)⁻¹ := by gcongr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hb hx (norm_nonneg _) (by positivity)) hM.le).trans ?_
  simp only [Pi.div_apply]
  have ht₀ := ht.1
  field_simp
  nlinarith [mul_nonneg hr.le hd]

lemma transverse_limit (H : Escape M Y U) (hα : α = 1)
    (A : Space →L[ℝ] ℝ) (hA : A (Y 0) = 0) (hs : 16*M ≤ ‖Y 0‖ * ‖U 0‖^2)
    {u : Space} (hu : Tendsto U atTop (𝓝 u)) :
    ‖A u‖ ≤ 2 * ‖A (U 0)‖ := by
  apply le_of_tendsto (A.continuous.continuousAt.tendsto.comp hu).norm
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hr := H.rpos
  have hw := H.wpos
  have hc : ContinuousOn (fun t => ‖A (U t)‖) (Icc 0 T) :=
    fun t ht => (A.continuous.continuousAt.comp (H.vel t ht.1).continuousAt).norm.continuousWithinAt
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc
  have hh := transverse_change H hα A hA ht.1 (D := ‖A (U t)‖)
    (fun s h => hmax (Icc_subset_Icc_right ht.2 h))
  have hq : 8*M / (‖Y 0‖ * ‖U 0‖^2) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (show ‖A (U T)‖ ≤ ‖A (U t)‖ from hmax (right_mem_Icc.mpr hT)).trans ?_
  linarith [norm_sub_norm_le (A (U t)) (A (U 0)),mul_le_mul_of_nonneg_right hq (norm_nonneg (A (U t)))]

theorem scatter_minor (hα : α = 1) {b : PairMass} {y p : Space}
    (hw : 0 < w) (hs : 10240*b.total ≤ ‖y‖ * w^2) (hp : p ∈ cone b y w)
    (i j : Fin Setting.d) :
    |minor y (scatter b (y,p)) i j| ≤ 2 * |minor y p i j| := by
  obtain ⟨Y,U,u,hY,hU,H,hu,ep⟩ := path_of_cone hα hw hs hp
  let A : Space →L[ℝ] ℝ := y i • EuclideanSpace.proj j - y j • EuclideanSpace.proj i
  have ha (z : Space) : A z = minor y z i j := by
    change y i * z j - y j * z i = y i * z j - z i * y j
    ring
  have hh := transverse_limit H hα A (by rw [hY,ha,minor]; ring)
    (by
      rw [hY,hU]
      exact (show 16*b.total ≤ ‖y‖*w^2 by linarith [b.total_pos]).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hp.1 _) (norm_nonneg _))) hu
  rw [← ha,← ha,ep,map_smul,← Real.norm_eq_abs]
  rw [hU,initialU,map_smul,norm_smul,Real.norm_eq_abs b.μ⁻¹,abs_of_pos (inv_pos.mpr b.μ_pos)] at hh
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos b.μ_pos]
  refine (mul_le_mul_of_nonneg_left hh b.μ_pos.le).trans_eq ?_
  rw [Real.norm_eq_abs]
  have := b.μ_pos
  field_simp

end SixSeven.Flight
