import Binding.Replacement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace SixSeven.Binding
open NBody Set

def cutoff (x : ℝ) : ℝ := Real.smoothTransition ((-0.6 - x) * (10 / 3))

theorem cutoff_spec : Cutoff cutoff where
  smooth := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).mul contDiff_const)
  decreasing := fun _ _ h => Real.smoothTransition.monotone (by linarith)
  one := fun _ h => Real.smoothTransition.one_of_one_le (by linarith)
  zero := fun _ h => Real.smoothTransition.zero_of_nonpos (by linarith)

namespace Cutoff

variable {G : ℝ → ℝ} (hG : Cutoff G)
include hG

lemma nonneg (x : ℝ) : 0 ≤ G x := by
  rcases le_total x (-0.6) with h|h
  · exact (hG.zero _ le_rfl).symm.le.trans (hG.decreasing h)
  · exact (hG.zero x h).ge

lemma le_one (x : ℝ) : G x ≤ 1 := by
  rcases le_total x (-0.9) with h|h
  · exact (hG.one x h).le
  · exact (hG.decreasing h).trans (hG.one _ le_rfl).le

lemma contribution {x : ℝ} (hp : 0 < G x) : x < -0.6 :=
  lt_of_not_ge fun h => hp.ne' (hG.zero _ h)

/-- Outside the band no corrected energy is required. -/
def extend (e E : ℝ) : ℝ :=
  if e ∈ Icc (-1 : ℝ) (-1/2) then G E else G e

lemma extend_one {e E : ℝ} (he : e ≤ -0.95)
    (hE : e ∈ Icc (-1 : ℝ) (-1/2) → |E-e| ≤ 0.05) :
    extend (G := G) e E = 1 := by
  unfold extend
  split
  · rename_i h
    exact hG.one _ (by linarith [(abs_le.mp (hE h)).2])
  · exact hG.one _ (by linarith)

lemma extend_zero {e E : ℝ} (he : -0.55 ≤ e)
    (hE : e ∈ Icc (-1 : ℝ) (-1/2) → |E-e| ≤ 0.05) :
    extend (G := G) e E = 0 := by
  unfold extend
  split
  · rename_i h
    exact hG.zero _ (by linarith [(abs_le.mp (hE h)).1])
  · exact hG.zero _ (by linarith)

end Cutoff

lemma interpolate {a b e t δ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : t ≠ 1 → |a-e| ≤ δ) (hb : t ≠ 0 → |b-e| ≤ δ) :
    |(1-t)*a + t*b - e| ≤ δ := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simpa using ha zero_ne_one
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    simpa using hb one_ne_zero
  rw [show (1-t)*a + t*b - e = (1-t)*(a-e) + t*(b-e) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr h'), abs_of_pos h]
  exact (add_le_add (mul_le_mul_of_nonneg_left (ha h'.ne) (sub_nonneg.mpr h'.le))
    (mul_le_mul_of_nonneg_left (hb h.ne') h.le)).trans_eq (by ring)

end SixSeven.Binding
