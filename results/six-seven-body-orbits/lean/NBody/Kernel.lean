import NBody.Polar
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic.Module

/-!
# The inverse power potential, its gradient and its Taylor remainders

The dimension and the exponent are fixed once and for all by an instance of `Setting`.
The layout of this file follows `TruthMines/FiveBody/Kernel.lean` by Tanaka (MIT licence), which
treats `1/r` in dimension three. The proofs for a real exponent are new.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-- The dimension `d ≥ 2` and the exponent `0 < α < 2`. -/
class Setting where
  d : ℕ
  α : ℝ
  two_le : 2 ≤ d
  pos : 0 < α
  lt_two : α < 2

export Setting (α)

variable [Setting]

abbrev Space := EuclideanSpace ℝ (Fin Setting.d)

lemma α_pos : 0 < α := Setting.pos
lemma α_lt : α < 2 := Setting.lt_two

instance : Nontrivial Space := by
  have : Nonempty (Fin Setting.d) := ⟨⟨0, by have := Setting.two_le; omega⟩⟩
  infer_instance

/-- Potential per unit mass product, `-r ^ (-α)`. -/
def newton (y : Space) : ℝ := -(‖y‖ ^ (-α))

/-- Its gradient at nonzero separation. -/
def grav (y : Space) : Space := (α * ‖y‖ ^ (-(α+2))) • y

/-- The derivative of the gradient. -/
def tidal (y z : Space) : Space :=
  (α * ‖y‖ ^ (-(α+2))) • z - (α * (α+2) * ‖y‖ ^ (-(α+4)) * ⟪y,z⟫) • y

lemma newton_zero : newton (0 : Space) = 0 := by
  simp [newton, Real.zero_rpow (neg_ne_zero.mpr α_pos.ne')]

lemma grav_neg (y : Space) : grav (-y) = -grav y := by simp [grav]

lemma rpow_shift {r : ℝ} (hr : 0 < r) (s : ℝ) (n : ℕ) : r ^ (-(s+n)) * r^n = r ^ (-s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hr]
  congr 1
  ring

lemma grav_norm (y : Space) : ‖grav y‖ = α * ‖y‖ ^ (-(α+1)) := by
  rcases eq_or_ne y 0 with rfl | h
  · rw [norm_zero, Real.zero_rpow (show -(α+1) ≠ 0 by linarith [α_pos])]
    simp [grav]
  have hp := norm_pos_iff.mpr h
  have ha := α_pos
  rw [grav, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
  have he := rpow_shift hp (α+1) 1
  rw [pow_one, Nat.cast_one, add_assoc, one_add_one_eq_two] at he
  rw [he]

lemma tidal_smul (y z : Space) (r : ℝ) : tidal y (r • z) = r • tidal y z := by
  rw [tidal, tidal, real_inner_smul_right]
  module

lemma half_norm {y z : Space} (h : ‖z‖ ≤ ‖y‖/2) : ‖y‖ ≤ 2*‖y+z‖ := by
  have he := norm_sub_norm_le y (y+z)
  rw [sub_add_cancel_left, norm_neg] at he
  linarith

lemma perturb_nonzero {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) : y+z ≠ 0 :=
  norm_pos_iff.mp (by linarith [half_norm h,norm_pos_iff.mpr hy])

lemma norm_deriv {f : ℝ → Space} {v : Space} {t : ℝ} (hf : HasDerivAt f v t)
    (ht : f t ≠ 0) : HasDerivAt (fun s => ‖f s‖) (⟪f t,v⟫/‖f t‖) t := by
  have hn := norm_pos_iff.mpr ht
  have h := hf.norm_sq.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  field_simp

lemma norm_rpow_deriv {f : ℝ → Space} {v : Space} {t : ℝ} (hf : HasDerivAt f v t)
    (ht : f t ≠ 0) (p : ℝ) :
    HasDerivAt (fun s => ‖f s‖ ^ (-p)) (-(p * ‖f t‖ ^ (-(p+2)) * ⟪f t,v⟫)) t := by
  have hn := norm_pos_iff.mpr ht
  have h := (norm_deriv hf ht).rpow_const (p := -p) (Or.inl hn.ne')
  convert h using 1
  have he := rpow_shift hn (p+1) 1
  rw [pow_one, Nat.cast_one, add_assoc, one_add_one_eq_two] at he
  rw [show -p - 1 = -(p+1) by ring, ← he]
  field_simp

lemma newton_deriv {f : ℝ → Space} {v : Space} {t : ℝ} (hf : HasDerivAt f v t)
    (ht : f t ≠ 0) : HasDerivAt (fun s => newton (f s)) ⟪grav (f t),v⟫ t := by
  have h := (norm_rpow_deriv hf ht α).fun_neg
  simp only [newton, grav, real_inner_smul_left]
  convert h using 1
  ring

lemma grav_deriv {f : ℝ → Space} {v : Space} {t : ℝ} (hf : HasDerivAt f v t)
    (ht : f t ≠ 0) : HasDerivAt (fun s => grav (f s)) (tidal (f t) v) t := by
  have h := ((norm_rpow_deriv hf ht (α+2)).const_mul α).fun_smul hf
  simp only [grav]
  convert h using 1
  rw [tidal, show α + 2 + 2 = α + 4 by ring]
  module

/-- The derivative of `tidal` along a path, in the base point. -/
lemma tidal_deriv {f : ℝ → Space} {v z : Space} {t : ℝ} (hf : HasDerivAt f v t)
    (ht : f t ≠ 0) : ∃ w, HasDerivAt (fun s => tidal (f s) z) w t ∧
      ‖w‖ ≤ 72 * ‖f t‖ ^ (-(α+3)) * (‖z‖ * ‖v‖) := by
  have hn := norm_pos_iff.mpr ht
  have h₁ := ((norm_rpow_deriv hf ht (α+2)).const_mul α).smul_const z
  have h₂ := (((norm_rpow_deriv hf ht (α+4)).const_mul (α*(α+2))).mul
    (hf.inner ℝ (hasDerivAt_const t z))).fun_smul hf
  refine ⟨_, h₁.fun_sub h₂, ?_⟩
  have ha := α_pos
  have ha' := α_lt
  have e₁ : ‖f t‖ ^ (-(α+4)) * ‖f t‖ = ‖f t‖ ^ (-(α+3)) := by
    have := rpow_shift hn (α+3) 1
    rwa [pow_one, Nat.cast_one, add_assoc, show (3:ℝ)+1 = 4 by norm_num] at this
  have e₂ : ‖f t‖ ^ (-(α+6)) * ‖f t‖^3 = ‖f t‖ ^ (-(α+3)) := by
    have := rpow_shift hn (α+3) 3
    rwa [Nat.cast_ofNat, add_assoc, show (3:ℝ)+3 = 6 by norm_num] at this
  set r := ‖f t‖
  have i₁ : |⟪f t,v⟫| ≤ r * ‖v‖ := abs_real_inner_le_norm _ _
  have i₂ : |⟪f t,z⟫| ≤ r * ‖z‖ := abs_real_inner_le_norm _ _
  have i₃ : |⟪v,z⟫| ≤ ‖v‖ * ‖z‖ := abs_real_inner_le_norm _ _
  have p₄ : 0 ≤ r ^ (-(α+4)) := by positivity
  have p₆ : 0 ≤ r ^ (-(α+6)) := by positivity
  rw [show α + 2 + 2 = α + 4 by ring, show α + 4 + 2 = α + 6 by ring, inner_zero_right, zero_add]
  have hc : α * (α+2) ≤ 8 := by nlinarith
  have hc₀ : 0 ≤ α * (α+2) := by positivity
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add le_rfl (norm_add_le _ _)).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
  have b₁ : |α| * (|α+2| * |r ^ (-(α+4))| * |⟪f t,v⟫|) * ‖z‖ ≤
      8 * r ^ (-(α+3)) * (‖z‖ * ‖v‖) := by
    rw [abs_of_pos ha, abs_of_pos (by linarith : 0 < α+2), abs_of_nonneg p₄, ← e₁]
    calc
      _ = (α*(α+2)) * (r ^ (-(α+4)) * |⟪f t,v⟫|) * ‖z‖ := by ring
      _ ≤ 8 * (r ^ (-(α+4)) * (r * ‖v‖)) * ‖z‖ := by gcongr
      _ = _ := by ring
  have b₂ : |α * (α+2) * r ^ (-(α+4)) * ⟪f t,z⟫| * ‖v‖ ≤
      8 * r ^ (-(α+3)) * (‖z‖ * ‖v‖) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α * (α+2) * r ^ (-(α+4))), ← e₁]
    calc
      _ ≤ 8 * r ^ (-(α+4)) * (r * ‖z‖) * ‖v‖ := by gcongr
      _ = _ := by ring
  have b₃ : |α * (α+2) * -((α+4) * r ^ (-(α+6)) * ⟪f t,v⟫) * ⟪f t,z⟫ +
      α * (α+2) * r ^ (-(α+4)) * ⟪v,z⟫| * r ≤ 56 * r ^ (-(α+3)) * (‖z‖ * ‖v‖) := by
    have h6 : α + 4 ≤ 6 := by linarith
    calc
      _ ≤ (|α * (α+2) * -((α+4) * r ^ (-(α+6)) * ⟪f t,v⟫) * ⟪f t,z⟫| +
          |α * (α+2) * r ^ (-(α+4)) * ⟪v,z⟫|) * r := by gcongr; exact abs_add_le _ _
      _ = (α*(α+2) * ((α+4) * r ^ (-(α+6)) * |⟪f t,v⟫|) * |⟪f t,z⟫| +
          α*(α+2) * r ^ (-(α+4)) * |⟪v,z⟫|) * r := by
        simp only [abs_mul, abs_neg, abs_of_pos ha, abs_of_pos (by linarith : 0 < α+2),
          abs_of_pos (by linarith : 0 < α+4), abs_of_nonneg p₄, abs_of_nonneg p₆]
      _ ≤ (8 * (6 * r ^ (-(α+6)) * (r * ‖v‖)) * (r * ‖z‖) +
          8 * r ^ (-(α+4)) * (‖v‖ * ‖z‖)) * r := by gcongr
      _ = 48 * (r ^ (-(α+6)) * r^3) * (‖z‖ * ‖v‖) + 8 * (r ^ (-(α+4)) * r) * (‖z‖ * ‖v‖) := by ring
      _ = _ := by rw [e₁, e₂]; ring
  exact (add_le_add b₁ (add_le_add b₂ b₃)).trans_eq (by ring)

lemma tidal_bound (y z : Space) (hy : y ≠ 0) :
    ‖tidal y z‖ ≤ 10 * ‖y‖ ^ (-(α+2)) * ‖z‖ := by
  have hn := norm_pos_iff.mpr hy
  have ha := α_pos
  have ha' := α_lt
  have e₁ : ‖y‖ ^ (-(α+4)) * ‖y‖^2 = ‖y‖ ^ (-(α+2)) := by
    have := rpow_shift hn (α+2) 2
    rwa [Nat.cast_ofNat, add_assoc, show (2:ℝ)+2 = 4 by norm_num] at this
  have i := abs_real_inner_le_norm y z
  have hc : α * (α+2) ≤ 8 := by nlinarith
  rw [tidal]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul _ ⟪y,z⟫,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * ‖y‖ ^ (-(α+2)) * ‖z‖ + 8 * ‖y‖ ^ (-(α+4)) * (‖y‖*‖z‖) * ‖y‖ := by gcongr
    _ = 2 * ‖y‖ ^ (-(α+2)) * ‖z‖ + 8 * (‖y‖ ^ (-(α+4)) * ‖y‖^2) * ‖z‖ := by ring
    _ = _ := by rw [e₁]; ring

/-- Along the segment from `y` to `y+z` negative powers of the norm grow by a bounded factor. -/
lemma segment_rpow {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) {t : ℝ} (ht : t ∈ Icc 0 1)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 5) :
    y + t • z ≠ 0 ∧ ‖y + t • z‖ ^ (-s) ≤ 32 * ‖y‖ ^ (-s) := by
  have hz : ‖t • z‖ ≤ ‖y‖/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h
  have hn := perturb_nonzero hy hz
  refine ⟨hn, ?_⟩
  have h₁ := norm_pos_iff.mpr hy
  have h₂ := norm_pos_iff.mpr hn
  rw [Real.rpow_neg h₂.le, Real.rpow_neg h₁.le, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (2*‖y+t•z‖)^s := Real.rpow_le_rpow h₁.le (half_norm hz) hs
    _ = 2^s * ‖y+t•z‖^s := Real.mul_rpow (by norm_num) h₂.le
    _ ≤ 2^(5:ℝ) * ‖y+t•z‖^s := by gcongr; norm_num
    _ = _ := by norm_num

lemma segment_deriv (y z : Space) (t : ℝ) : HasDerivAt (fun s : ℝ => y + s • z) z t := by
  simpa using ((hasDerivAt_id t).smul_const z).const_add y

lemma grav_variation_segment {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) {t : ℝ}
    (ht : t ∈ Icc 0 1) : ‖grav (y+t•z) - grav y‖ ≤ 320 * ‖y‖ ^ (-(α+2)) * ‖z‖ := by
  have ha := α_pos
  have ha' := α_lt
  have hz : ‖t • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => grav (y + s • (t • z))) (f' := fun s => tidal (y + s • (t•z)) (t•z))
    (C := 320 * ‖y‖ ^ (-(α+2)) * ‖z‖)
    (fun s hs => (grav_deriv (segment_deriv y _ s)
      (segment_rpow hy (hz.trans h) hs (by linarith : 0 ≤ α+2)
        (by linarith)).1).hasDerivWithinAt) (by
      intro s hs
      obtain ⟨h₁,h₂⟩ := segment_rpow hy (hz.trans h) (Ico_subset_Icc_self hs)
        (by linarith : 0 ≤ α+2) (by linarith)
      refine (tidal_bound _ _ h₁).trans ?_
      calc
        _ ≤ 10 * (32 * ‖y‖ ^ (-(α+2))) * ‖z‖ := by gcongr
        _ = _ := by ring)
  simpa using he

lemma grav_variation {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) :
    ‖grav (y+z) - grav y‖ ≤ 320 * ‖y‖ ^ (-(α+2)) * ‖z‖ := by
  simpa using grav_variation_segment hy h (right_mem_Icc.mpr zero_le_one)

lemma newton_error {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) :
    |newton (y+z) - newton y - ⟪grav y,z⟫| ≤ 320 * ‖y‖ ^ (-(α+2)) * ‖z‖^2 := by
  have ha := α_pos
  have ha' := α_lt
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => newton (y + s • z) - s * ⟪grav y,z⟫)
    (f' := fun s => ⟪grav (y + s • z),z⟫ - ⟪grav y,z⟫) (C := 320 * ‖y‖ ^ (-(α+2)) * ‖z‖^2)
    (fun s hs => by
      have h₁ := (segment_rpow hy h hs (by linarith : 0 ≤ α+2) (by linarith)).1
      simpa using ((newton_deriv (segment_deriv y z s) h₁).fun_sub
        ((hasDerivAt_id s).mul_const ⟪grav y,z⟫)).hasDerivWithinAt) (by
      intro s hs
      rw [← inner_sub_left]
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc
        _ ≤ (320 * ‖y‖ ^ (-(α+2)) * ‖z‖) * ‖z‖ := by
          gcongr; exact grav_variation_segment hy h (Ico_subset_Icc_self hs)
        _ = _ := by ring)
  rw [← Real.norm_eq_abs]
  convert he using 2
  simp
  ring

lemma tidal_variation {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    ‖tidal (y+t•z) z - tidal y z‖ ≤ 2304 * ‖y‖ ^ (-(α+3)) * ‖z‖^2 := by
  have ha := α_pos
  have ha' := α_lt
  have hz : ‖t • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hw (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) := tidal_deriv (z := z) (segment_deriv y (t•z) s)
    (segment_rpow hy (hz.trans h) hs (by linarith : 0 ≤ α+3) (by linarith)).1
  choose! w hw hw' using hw
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => tidal (y + s • (t • z)) z) (f' := w)
    (C := 2304 * ‖y‖ ^ (-(α+3)) * ‖z‖^2)
    (fun s hs => (hw s hs).hasDerivWithinAt) (by
      intro s hs
      have h₂ := (segment_rpow hy (hz.trans h) (Ico_subset_Icc_self hs)
        (by linarith : 0 ≤ α+3) (by linarith)).2
      refine (hw' s (Ico_subset_Icc_self hs)).trans ?_
      calc
        _ ≤ 72 * (32 * ‖y‖ ^ (-(α+3))) * (‖z‖ * ‖z‖) := by gcongr
        _ = _ := by ring)
  simpa using he

lemma grav_error {y z : Space} (hy : y ≠ 0) (h : ‖z‖ ≤ ‖y‖/2) :
    ‖grav (y+z) - grav y - tidal y z‖ ≤ 2304 * ‖y‖ ^ (-(α+3)) * ‖z‖^2 := by
  have ha := α_pos
  have ha' := α_lt
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => grav (y + s • z) - s • tidal y z)
    (f' := fun s => tidal (y + s • z) z - tidal y z) (C := 2304 * ‖y‖ ^ (-(α+3)) * ‖z‖^2)
    (fun s hs => by
      have h₁ := (segment_rpow hy h hs (by linarith : 0 ≤ α+2) (by linarith)).1
      simpa using ((grav_deriv (segment_deriv y z s) h₁).fun_sub
        ((hasDerivAt_id s).smul_const (tidal y z))).hasDerivWithinAt)
    (fun s hs => tidal_variation hy h (Ico_subset_Icc_self hs))
  convert he using 2
  simp
  abel

end NBody
