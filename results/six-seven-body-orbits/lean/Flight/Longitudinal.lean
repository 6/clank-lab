import Flight.Transverse
import NBody.Volume

/-! # Longitudinal and orthogonal coordinates for the outgoing third point -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

variable [Setting] {b : PairMass} {y p : Space} {w : ℝ}

theorem scatter_norm (hα : α = 1) (hw : 0 < w)
    (hs : 10240*b.total ≤ ‖y‖ * w^2) (hp : p ∈ cone b y w) :
    ‖p‖ / 2 ≤ ‖scatter b (y,p)‖ ∧ ‖scatter b (y,p)‖ ≤ 2 * ‖p‖ := by
  obtain ⟨Y,U,u,hY,hU,H,hu,ep⟩ := path_of_cone hα hw hs hp
  obtain ⟨u',hu',h⟩ := H.limit hα
  obtain rfl := tendsto_nhds_unique hu' hu
  have hr := H.rpos
  have hv := H.wpos
  have h₁ : 8*b.total ≤ ‖Y 0‖ * ‖U 0‖^2 := by
    rw [hY,hU]
    exact (show 8*b.total ≤ ‖y‖*w^2 by linarith [b.total_pos]).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hp.1 _) (norm_nonneg _))
  have h₂ : ‖u' - U 0‖ ≤ ‖U 0‖ / 2 := by
    refine (h 0 le_rfl).trans ?_
    rw [zero_mul,add_zero,div_le_iff₀ (by positivity)]
    linarith
  have hμ := b.μ_pos
  have he : b.μ * ‖U 0‖ = ‖p‖ := by
    rw [hU, initialU_norm]
    field_simp
  rw [ep,norm_smul,Real.norm_eq_abs,abs_of_pos hμ,← he]
  have ht := mul_le_mul_of_nonneg_left (norm_sub_norm_le u' (U 0)) hμ.le
  have ht' := mul_le_mul_of_nonneg_left (norm_sub_norm_le (U 0) u') hμ.le
  rw [norm_sub_rev (U 0)] at ht'
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₂ hμ.le, mul_pos hμ hv]

def axis (p : Space) := ‖p‖⁻¹ • p
def along (y p : Space) : ℝ := (NBody.split (axis p) y).1 / ‖p‖

lemma axis_norm (hp : 0 < ‖p‖) : ‖axis p‖ = 1 := by
  rw [axis,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hp.ne']

lemma along_measurable : Measurable (fun z : Space × Space => along z.1 z.2) := by
  unfold along NBody.split axis
  fun_prop

lemma along_bound (y : Space) (hp : 0 < ‖p‖) : |along y p| ≤ ‖y‖ / ‖p‖ := by
  rw [along,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (split_fst_le (axis_norm hp) y) hp.le

lemma along_eq (y : Space) (hp : 0 < ‖p‖) :
    y = along y p • p + ((NBody.split (axis p) y).2 : Space) := by
  refine (split_sum (axis_norm hp) y).trans ?_
  rw [along,div_eq_mul_inv,mul_smul]
  rfl

lemma transverse_size {B : ℝ} (hp : 0 < ‖p‖) (hB : 0 ≤ B)
    (h : ∀ i j, |minor y p i j| ≤ B) :
    ‖(NBody.split (axis p) y).2‖ ≤ Setting.d * B / ‖p‖ := by
  let e := (NBody.split (axis p) y).2
  have hor : ⟪p,(e : Space)⟫ = 0 := by
    have he := Submodule.mem_orthogonal_singleton_iff_inner_right.mp e.property
    change ⟪‖p‖⁻¹ • p,(e : Space)⟫ = 0 at he
    rw [real_inner_smul_left] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_pos.mpr hp).ne'
  have hs : (∑ i, ∑ j, (minor (e : Space) p i j)^2) ≤
      ∑ _i : Fin Setting.d, ∑ _j : Fin Setting.d, B^2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have he : minor (e : Space) p i j = minor y p i j := by
      conv => rhs; rw [along_eq y hp]
      simp only [minor,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,e]
      ring
    rw [he,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
  rw [gram,real_inner_comm,hor] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Submodule.norm_coe] at hs
  change ‖e‖ ≤ _
  rw [le_div_iff₀ hp]
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg (‖e‖ * ‖p‖)]) (by positivity)

end SixSeven.Flight
