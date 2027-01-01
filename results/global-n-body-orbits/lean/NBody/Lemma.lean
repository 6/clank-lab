import NBody.Volume
import Mathlib.Analysis.Matrix.Normed

/-!
# Lemma 2 of the paper, `lem:volume`

Bivectors are written as the antisymmetric matrices `x ∧ p = x pᵀ - p xᵀ`, as in Section 3 of the
paper, with the Frobenius norm. The stronger entrywise form also covers every other norm on
matrices, after changing the constant.
-/

noncomputable section

namespace NBody

open Set MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

/-- `x ∧ p = x pᵀ - p xᵀ`. -/
def bivector {d : ℕ} (x p : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => x i * p j - p i * x j

/-- The region of `lem:volume`, with the constraint read entry by entry. -/
theorem volume_entrywise (d k : ℕ) {H₀ : ℝ} (hH : 0 < H₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Fin k → ℝ) (V : ℝ) (a : Matrix (Fin d) (Fin d) ℝ),
      (∀ i, 0 < R i) → 0 < V →
      volume {z : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        (∀ i, ‖(z i).1‖ ≤ R i) ∧ (∀ i, ‖(z i).2‖ ≤ V) ∧
          ∀ s t, |(∑ i, bivector (z i).1 (z i).2 - a) s t| ≤ H₀} ≤
        ENNReal.ofReal (C * ∏ i, (R i * V) ^ min (i.val + 1) d) := by
  have hH' : 0 ≤ (d : ℝ) ^ 2 * H₀ := by positivity
  refine ⟨spinConst ((d : ℝ) ^ 2 * H₀) d k, spinConst_nonneg hH' _ _, fun R V a hR hV => ?_⟩
  refine le_trans (measure_mono ?_) (volume_spinSet_le hH' d k (EuclideanSpace ℝ (Fin d)) (by simp)
    R V (fun u w => ∑ s, ∑ t, u s * w t * a s t) hR hV)
  rintro z ⟨h₁, h₂, h₃⟩
  refine ⟨fun i => ⟨h₁ i, h₂ i⟩, fun u w hu hw => ?_⟩
  have he : ∑ i, wedge (z i).1 (z i).2 u w - ∑ s, ∑ t, u s * w t * a s t =
      ∑ s, ∑ t, u s * w t * (∑ i, bivector (z i).1 (z i).2 - a) s t := by
    have h (i : Fin k) : wedge (z i).1 (z i).2 u w =
        ∑ s, ∑ t, u s * w t * bivector (z i).1 (z i).2 s t := by
      simp only [wedge, bivector, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Finset.sum_mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    simp only [h, Matrix.sub_apply, Matrix.sum_apply, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
  rw [he]
  have hc (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) (s : Fin d) : |x s| ≤ 1 := by
    simpa [hx] using PiLp.norm_apply_le x s
  calc
    _ ≤ ∑ s, ∑ t, |u s * w t * (∑ i, bivector (z i).1 (z i).2 - a) s t| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _s : Fin d, ∑ _t : Fin d, H₀ := by
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
      rw [abs_mul, abs_mul]
      calc
        _ ≤ 1 * 1 * H₀ := by
          gcongr
          · exact hc u hu s
          · exact hc w hw t
          · exact h₃ s t
        _ = H₀ := by ring
    _ = _ := by simp; ring

open scoped Matrix.Norms.Frobenius in
/-- **`lem:volume`.** For positive radii `Rᵢ`, `V` and `H₀`, the phase volume of
`|Xᵢ| ≤ Rᵢ`, `|Pᵢ| ≤ V`, `|∑ Xᵢ ∧ Pᵢ - a| ≤ H₀` is at most `C(d,k,H₀) ∏ᵢ (Rᵢ V) ^ min(i,d)`,
uniformly in `a`. The index `i : Fin k` is the paper's `i + 1`. -/
theorem volume_bound (d k : ℕ) {H₀ : ℝ} (hH : 0 < H₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Fin k → ℝ) (V : ℝ) (a : Matrix (Fin d) (Fin d) ℝ),
      (∀ i, 0 < R i) → 0 < V →
      volume {z : Fin k → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        (∀ i, ‖(z i).1‖ ≤ R i) ∧ (∀ i, ‖(z i).2‖ ≤ V) ∧
          ‖∑ i, bivector (z i).1 (z i).2 - a‖ ≤ H₀} ≤
        ENNReal.ofReal (C * ∏ i, (R i * V) ^ min (i.val + 1) d) := by
  obtain ⟨C, hC, h⟩ := volume_entrywise d k hH
  refine ⟨C, hC, fun R V a hR hV => (measure_mono ?_).trans (h R V a hR hV)⟩
  rintro z ⟨h₁, h₂, h₃⟩
  refine ⟨h₁, h₂, fun s t => le_trans ?_ h₃⟩
  generalize ∑ i, bivector (z i).1 (z i).2 - a = M
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h₁ := Finset.single_le_sum (f := fun j => ‖M s j‖ ^ (2 : ℝ))
    (fun _ _ => by positivity) (Finset.mem_univ t)
  have h₂ := Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖ ^ (2 : ℝ))
    (fun _ _ => by positivity) (Finset.mem_univ s)
  simpa using h₁.trans h₂

end NBody

#print axioms NBody.volume_bound
