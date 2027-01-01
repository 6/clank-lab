import NBody.PairDynamics
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The force on configuration space

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

lemma grav_le {d : ℝ} (hd : 0 < d) {x : Space} (h : d ≤ ‖x‖) :
    ‖grav x‖ ≤ α * d ^ (-(α+1)) := by
  have ha := α_pos
  rw [grav_norm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hd h (by linarith : -(α+1) ≤ 0)) ha.le

lemma source_bound {d m : ℝ} {x : Space} (hm : 0 ≤ m) (hd : 0 < d) (h : d ≤ ‖x‖) :
    ‖m • grav x‖ ≤ m * (α * d ^ (-(α+1))) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (grav_le hd h) hm

abbrev Config (ι : Type*) := ι → Space

variable {ι : Type*} [Fintype ι]

def force (m : ι → ℝ) (q : Config ι) : Config ι := fun i => field m q (q i)

def Separated (d : ℝ) (q : Config ι) := ∀ i j, i ≠ j → d ≤ ‖q j-q i‖

lemma measurable_grav : Measurable grav := by
  unfold grav
  fun_prop

lemma measurable_force (m : ι → ℝ) : Measurable (force m) := by
  apply Measurable.of_eval
  intro i
  apply Finset.measurable_fun_sum
  intro j _
  have he : Measurable (fun c : Config ι => c j - c i) := by fun_prop
  exact (measurable_const (a := m j)).smul (measurable_grav.comp he)

variable {m : ι → ℝ} {d : ℝ} {q w : Config ι}

lemma force_bound (hm : ∀ i, 0 < m i) (hd : 0 < d) (hs : Separated d q) :
    ‖force m q‖ ≤ (∑ i, m i) * (α * d ^ (-(α+1))) := by
  have ha := α_pos
  have hh : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  unfold force field
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases he : i = j
  · subst j
    simp only [sub_self,grav,smul_zero,norm_zero]
    have := (hm i).le
    positivity
  · exact source_bound (hm j).le hd (hs i j he)

lemma separation_change (q w : Config ι) (i j : ι) :
    ‖(w j-w i)-(q j-q i)‖ ≤ 2*‖w-q‖ := by
  rw [show (w j-w i)-(q j-q i) = (w-q) j - (w-q) i by simp only [Pi.sub_apply]; abel,
    two_mul]
  exact norm_sub_le_of_le (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)

lemma force_variation (hm : ∀ i, 0 < m i) (hd : 0 < d) (hs : Separated d q)
    (hw : ‖w-q‖ ≤ d/4) : ‖force m w - force m q‖ ≤
      ((∑ i, m i)*(640 * d ^ (-(α+2))))*‖w-q‖ := by
  have ha := α_pos
  have hh : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply,force,field,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (hm j)]
  apply mul_le_mul_of_nonneg_left _ (hm j).le
  by_cases he : i = j
  · subst j
    simp only [sub_self,norm_zero]
    positivity
  have h₁ := hs i j he
  have h₂ := separation_change q w i j
  have h₃ := grav_variation (norm_pos_iff.mp (hd.trans_le h₁))
    (show ‖(w j-w i)-(q j-q i)‖ ≤ ‖q j-q i‖/2 by linarith)
  rw [add_sub_cancel] at h₃
  have h₄ := Real.rpow_le_rpow_of_nonpos hd h₁ (by linarith : -(α+2) ≤ 0)
  calc
    _ ≤ 320 * d ^ (-(α+2)) * (2*‖w-q‖) := h₃.trans (by gcongr)
    _ = _ := by ring

end NBody
