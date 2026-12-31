import Reduction
import Energy
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace HJ.Normalized
open Bridge Matrix Finset

/-- In the product of two lower Toeplitz matrices only the intermediate
indices between the column and row contribute. -/
private theorem lower_mul (n : ℕ) (u a c : Word)
    (hc : ∀ i < n, conv u a i = c i) :
    lower n u * lower n a = lower n c := by
  ext i l
  rw [Matrix.mul_apply]
  simp only [lower, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (if j ≤ i.val then (u (i.val-j) : ℝ) else 0) *
    (if l.val ≤ j then (a (j-l.val) : ℝ) else 0))]
  by_cases h : l.val ≤ i.val
  · rw [ite_eq_left h, ← hc _ (by omega), conv, Int.cast_sum]
    simp only [Int.cast_mul]
    let s := (range n).filter fun j => l.val ≤ j ∧ j ≤ i.val
    refine (sum_subset (show s ⊆ range n from filter_subset _ _) ?_).symm.trans ?_
    · intro j hj hjs
      by_cases hji : j ≤ i.val
      · have hlj : ¬ l.val ≤ j := fun hlj => hjs (mem_filter.mpr ⟨hj, hlj, hji⟩)
        rw [ite_eq_right hlj, mul_zero]
      · rw [ite_eq_right hji, zero_mul]
    · apply sum_nbij' (i.val - ·) (i.val - ·)
      all_goals try solve
        | simp only [s, mem_filter, mem_range]
          intros
          omega
      · intro j hj
        obtain ⟨_, hlj, hji⟩ := mem_filter.mp hj
        rw [ite_eq_left hji, ite_eq_left hlj, show i.val-l.val-(i.val-j) = j-l.val by omega]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro j _
    by_cases hji : j ≤ i.val
    · rw [ite_eq_right (show ¬ l.val ≤ j by omega), mul_zero]
    · rw [ite_eq_right hji, zero_mul]

private theorem transpose_inj (n : ℕ) (u : Word) (hu : u 0 = 1) :
    Function.Injective (lower n u)ᵀ.mulVec := by
  have h : (lower n u).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    exact ite_eq_right (not_le.mpr hij')
  apply Matrix.mulVec_injective_of_isUnit
  rw [Matrix.isUnit_transpose, Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ h]
  simp [lower, hu]

private theorem sum_shift (f g : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    (∑ j ∈ range n, (if i ≤ j then f (j-i) else 0) * g j) =
      ∑ h ∈ range (n-i), f h * g (i+h) := by
  rw [← sum_range_add_sum_Ico _ hi, sum_Ico_eq_sum_range]
  have hz : (∑ j ∈ range i, (if i ≤ j then f (j-i) else 0) * g j) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [ite_eq_right (not_le.mpr (mem_range.mp hj)), zero_mul]
  rw [hz, zero_add]
  simp

/-- Padding allows the forward sum to use every lag below n. -/
private theorem transpose_apply (n : ℕ) (c : Word) (x : Vec) (hx : pad n x)
    (i : Fin n) :
    ((lower n c)ᵀ *ᵥ (fun j => x j.val)) i =
      ∑ h ∈ range n, (c h : ℝ) * x (i.val+h) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, lower, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (if i.val ≤ j then (c (j-i.val) : ℝ) else 0) * x j)]
  rw [sum_shift (fun h => (c h : ℝ)) x i.isLt.le]
  apply sum_subset (range_mono (Nat.sub_le _ _))
  intro h _ hh
  rw [mem_range] at hh
  rw [hx _ (by omega), mul_zero]

theorem split_apply (k : ℕ) (hk : 56 ≤ k) (A R : Word)
    (x : Vec) (hx : pad (k+16) x) (i : Fin (k+16)) :
    ((lower (k+16) (Bridge.split k A R))ᵀ *ᵥ (fun j => x j.val)) i =
      low A x i.val + high k R x i.val := by
  rw [transpose_apply _ _ x hx]
  simp only [Bridge.split, Int.cast_add, apply_ite Int.cast, Int.cast_zero, add_mul,
    sum_add_distrib]
  congr 1
  · unfold low
    symm
    refine Eq.trans ?_ (sum_subset (range_mono (show 9 ≤ k+16 by omega)) ?_)
    · apply sum_congr rfl
      intro h hh
      rw [ite_eq_left (mem_range.mp hh)]
    · intro h _ hh
      rw [ite_eq_right (show ¬ h < 9 from fun hh' => hh (mem_range.mpr hh')), zero_mul]
  · rw [sum_shift (fun h => (R h : ℝ)) (fun j => x (i.val+j)) (Nat.le_add_right k 16)]
    simp only [Nat.add_sub_cancel_left, ← Nat.add_assoc, high]

theorem gram {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    y ⬝ᵥ (M * Mᵀ) *ᵥ y = (Mᵀ *ᵥ y) ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- Evaluate the original form on the image of the padded vector under
the transpose of the triangular normalizer. -/
private theorem form_energy (k : ℕ) (hk : 56 ≤ k) (u a b A B R S : Word)
    (hc : ∀ i < k+16, conv u a i = Bridge.split k A R i ∧
      conv u b i = Bridge.split k B S i)
    (x : Vec) (hx : pad (k+16) x) :
    let y := (lower (k+16) u)ᵀ *ᵥ (fun j => x j.val)
    y ⬝ᵥ (form (k+16) a b) *ᵥ y = energy k A B R S x := by
  dsimp only
  rw [form, sub_mulVec, dotProduct_sub, gram, gram]
  have ha := lower_mul (k+16) u a (Bridge.split k A R) (fun i hi => (hc i hi).1)
  have hb := lower_mul (k+16) u b (Bridge.split k B S) (fun i hi => (hc i hi).2)
  simp only [mulVec_mulVec, ← transpose_mul, ha, hb]
  rw [energy, ← Fin.sum_univ_eq_sum_range (term k A B R S x)]
  unfold dotProduct
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [split_apply k hk A R x hx, split_apply k hk B S x hx, term, sq, sq]

/-- A nonpositive three-dimensional plane for the normalized energy would
give a nonpositive three-dimensional subspace for the original form. -/
theorem no_plane : ∀ k a b A B R S, 56 ≤ k → live (k+16) a b →
    normal k a b A B R S → ¬ plane k A B R S := by
  intro k a b A B R S hk hl hn hp
  obtain ⟨u, hu, hc⟩ := hn
  obtain ⟨F, hF, hE⟩ := hp
  let G : (Fin 3 → ℝ) →ₗ[ℝ] (Fin (k+16) → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp F
  have hG : Function.Injective G := by
    intro v w hvw
    apply hF
    funext i
    by_cases hi : i < k+16
    · exact congrFun hvw ⟨i, hi⟩
    · rw [(hE v).1 i (le_of_not_gt hi), (hE w).1 i (le_of_not_gt hi)]
  let P := LinearMap.toMatrix' ((lower (k+16) u)ᵀ.mulVecLin.comp G)
  have hP (v : Fin 3 → ℝ) :
      P *ᵥ v = (lower (k+16) u)ᵀ *ᵥ (fun j => F v j.val) := by
    exact LinearMap.toMatrix'_mulVec ((lower (k+16) u)ᵀ.mulVecLin.comp G) v
  have hinj : Function.Injective P.mulVec := by
    intro v w h
    rw [hP, hP] at h
    exact hG (transpose_inj (k+16) u hu h)
  obtain ⟨v, hv⟩ := hl.2.2 P hinj
  rw [hP, form_energy k hk u a b A B R S hc (F v) (hE v).1] at hv
  exact (hE v).2.not_gt hv

end HJ.Normalized
