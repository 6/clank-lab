import Flight.Projection
import Flight.Cone
import Flight.Fraction

/-! # Impact parameters in coordinates and on unit vectors -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped RealInnerProductSpace

variable [Setting] {L V X U : Space} {J : ℝ}

lemma area_nonneg (L V : Space) : 0 ≤ area L V := Real.sqrt_nonneg _

lemma area_le (L V : Space) : area L V ≤ ‖L‖ * ‖V‖ :=
  le_of_sq_le_sq (by rw [area_sq]; exact sub_le_self _ (sq_nonneg _)) (by positivity)

lemma area_neg (L V : Space) : area (-L) (-V) = area L V := by simp [area]

lemma area_shear (L V : Space) (t : ℝ) : area (L - t • V) V = area L V := by
  unfold area
  rw [mul_pow,norm_sub_sq_real,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
  ring_nf

lemma wedge_area (L V a b : Space) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |wedge L V a b| ≤ 2 * area L V := by
  by_cases h : L = 0
  · subst L; simp [area,wedge]
  have hp := norm_pos_iff.mpr h
  let k := ⟪L,V⟫ / ‖L‖^2
  have hw : wedge L V a b = wedge L (V - k • L) a b := by
    simp only [wedge,inner_sub_left,real_inner_smul_left]
    ring
  have he : ‖L‖ * ‖V - k • L‖ ≤ area L V := by
    apply le_of_sq_le_sq _ (area_nonneg _ _)
    rw [area_sq,mul_pow,mul_pow,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right,real_inner_comm L]
    unfold k
    field_simp
    exact le_of_eq (by ring)
  rw [hw]
  exact (unit_wedge _ _ _ _ ha hb).trans (by rw [mul_assoc]; gcongr)

lemma area_of_minors {B : ℝ} (hb : 0 ≤ B) (h : ∀ i j, |minor L V i j| ≤ B) :
    area L V ≤ Setting.d * B := by
  have hs : (∑ i, ∑ j, (minor L V i j)^2) ≤
      ∑ _i : Fin Setting.d, ∑ _j : Fin Setting.d, B^2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
  rw [gram,← area_sq] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (area L V)]

lemma impact_floor (hj : 0 < area L V)
    (he : ∀ i j, 2 * Setting.d * |minor X U i j - minor L V i j| ≤ area L V) :
    area L V ≤ 4 * Setting.d * ‖U‖ * ‖X‖ := by
  have hd : 0 < (Setting.d : ℝ) := by exact_mod_cast Nat.lt_of_succ_lt Setting.two_le
  have hb :=  area_of_minors (L := L) (V := V)
    (show 0 ≤ 2 * (‖X‖ * ‖U‖) + area L V / (2 * Setting.d) by positivity) (by
      intro i j
      have hh := (le_div_iff₀' (by positivity : 0 < 2 * (Setting.d : ℝ))).mpr (he i j)
      simpa only [sub_sub_cancel] using (abs_sub (minor X U i j)
        (minor X U i j - minor L V i j)).trans (add_le_add (minor_bound X U i j) hh))
  field_simp at hb
  linarith

end SixSeven.Flight
