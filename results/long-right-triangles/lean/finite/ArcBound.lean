import ArcOverlap
import Pollard

/-!
# The bound for three functions

We prove the precise specialization of Christ–Iliopoulou, Theorem 1.5, used
in the disproof. Truncate the convolution at a level chosen from the three
masses. The linear bound from Pollard's inequality at that level gives the
centred-arc value computed in `ArcOverlap`. All endpoints are allowed.
-/

noncomputable section

open MeasureTheory Set

namespace Graham.Pollard

open ArcOverlap

/-- An optimal truncation in the linear range of Pollard's inequality. -/
theorem exists_level {a b c : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ a ∧ t ≤ b ∧ a + b ≤ 1 + t ∧
      arcL a b (1 - c) = t * (a + b - c - t) := by
  have hc' : 1 - c ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hc.2, sub_le_self _ hc.1⟩
  rcases arcL_cases ha hb hc' with
    ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ | ⟨h₁, h₂, h₃, h₄, he⟩
  · exact ⟨0, le_rfl, ha.1, hb.1, by linarith [hc.2], by rw [he, zero_mul]⟩
  · refine ⟨a + b - 1, by linarith [hc.2], by linarith [hb.2], by linarith [ha.2],
      by linarith, ?_⟩
    rw [he]; ring
  · refine ⟨b, hb.1, by linarith [hc.1], le_rfl, by linarith [ha.2], ?_⟩
    rw [he]; ring
  · refine ⟨a, ha.1, le_rfl, by linarith [hc.1], by linarith [hb.2], ?_⟩
    rw [he]; ring
  · refine ⟨(a + b - c) / 2, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rw [he]; ring

private theorem trunc_bound (C t h : ℝ) (hh : h ∈ Icc (0 : ℝ) 1) :
    C * h ≤ C - min C t + t * h := by
  rcases le_total C t with hCt|hCt
  · rw [min_eq_left hCt, sub_self, zero_add]
    exact mul_le_mul_of_nonneg_right hCt hh.1
  · rw [min_eq_right hCt]
    linarith [mul_nonneg (sub_nonneg.mpr hCt) (sub_nonneg.mpr hh.2)]

/-- The compact group inequality required by the measurable obstruction. -/
theorem arc_bound : ChristIliopoulouThm1_5 := by
  intro G _ _ _ _ _ _ _ _ _ μ _ _ f g h mf mg mh bf bg bh
  have hf : Valid f := ⟨mf, bf⟩
  have hg : Valid g := ⟨mg, bg⟩
  have hh : Valid h := ⟨mh, bh⟩
  obtain ⟨t, ht, hta, htb, hab, heq⟩ := exists_level (hf.mass μ) (hg.mass μ) (hh.mass μ)
  have hP := truncated_convolution μ hf hg ht hta htb hab
  have hi := conv_integrable μ hf hg
  have hj := cap_integrable μ hf hg t
  have hk : Integrable (fun x => conv μ f g x * h x) μ :=
    (hh.integrable μ).bdd_mul (c := 1) hi.aestronglyMeasurable (.of_forall fun x => by
      unfold conv
      rw [Real.norm_of_nonneg (((hf.reflect x).mul hg).mass μ).1]
      exact (((hf.reflect x).mul hg).mass μ).2)
  have ht' := (hh.integrable μ).const_mul t
  have bound := integral_mono hk ((hi.sub hj).add ht') (fun x => trunc_bound _ t _ (bh x))
  rw [integral_add' (hi.sub hj) ht', integral_sub' hi hj,
    integral_const_mul, conv_mass μ hf hg] at bound
  rw [circleUpper_eq (hf.mass μ) (hg.mass μ) (hh.mass μ), heq]
  change (∫ x, conv μ f g x * h x ∂μ) ≤ _
  unfold cap at hP
  linarith

#print axioms arc_bound

end Graham.Pollard
