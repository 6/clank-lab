import RankThreshold
import Interfaces

/-! Uniform bounds on the full kinetic energy and the energy after a single merge. -/

noncomputable section
namespace RankThreshold
open Set Finset

variable {n d : ℕ} {m : Fin n → ℝ} {z : State n d} {x : ℝ → State n d} {T : ℝ}

private def pairMass (m : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j with i < j, m i * m j

/-- Remove any chosen potential terms, with a common distance bound on the rest. -/
private theorem potential_sub_le (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r)
    (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, i < j → f i j = m i * m j / ‖z.1 i - z.1 j‖ ∨
      (f i j = 0 ∧ r ≤ ‖z.1 i - z.1 j‖)) :
    potential m z - (∑ i, ∑ j with i < j, f i j) ≤ pairMass m * (1 / r) := by
  simp only [potential, pairMass, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  rw [← mul_div_assoc, mul_one]
  have hp := (mul_pos (hm i) (hm j)).le
  rcases hf i j (mem_filter.mp hj).2 with he | ⟨he, hdist⟩
  · rw [he, sub_self]
    exact div_nonneg hp hr.le
  · rw [he, sub_zero]
    exact div_le_div_of_nonneg_left hp hr hdist

private theorem potential_sub_pair_le (hm : ∀ i, 0 < m i) {i j : Fin n} (hij : i ≠ j)
    {R : ℝ} (hR : 0 < R)
    (hsep : ∀ k l, k ≠ l → (k,l) ≠ (i,j) → (k,l) ≠ (j,i) → R ≤ ‖z.1 k - z.1 l‖) :
    potential m z - m i * m j / ‖z.1 i - z.1 j‖ ≤ pairMass m * (1 / R) := by
  let p := m i * m j / ‖z.1 i - z.1 j‖
  let f (k l : Fin n) :=
    (if k = i then if l = j then p else 0 else 0) +
    (if k = j then if l = i then p else 0 else 0)
  have hsum : (∑ k, ∑ l with k < l, f k l) = p := by
    rcases hij.lt_or_gt with h | h <;> simp [f, sum_add_distrib, h, h.not_gt]
  change potential m z - p ≤ _
  rw [← hsum]
  apply potential_sub_le hm hR
  intro k l hkl
  by_cases h₁ : (k,l) = (i,j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    exact Or.inl (by simp [f, p, hij])
  by_cases h₂ : (k,l) = (j,i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    exact Or.inl (by simp [f, p, hij.symm, norm_sub_rev, mul_comm])
  right
  refine ⟨?_, hsep k l hkl.ne h₁ h₂⟩
  simp only [Prod.mk.injEq] at h₁ h₂
  simp [f, ← ite_and, h₁, h₂]

/-- The constant depends only on the masses and the conserved initial energy.
The pair removed in the second bound need not be a closest pair. -/
theorem FiniteEnd.orbitKinetic (_hn : 3 ≤ n) (_hd : 2 ≤ d) (hm : ∀ i, 0 < m i)
    (h : FiniteEnd m z x T) : OrbitKinetic m x T := by
  let C := max (|energy m z| + 1) (pairMass m)
  have hc : |energy m z| + 1 ≤ C := le_max_left _ _
  have hmass (r : ℝ) (hr : 0 < r) : pairMass m * (1 / r) ≤ C * (1 / r) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨C, lt_of_lt_of_le (by positivity) hc, ?_⟩
  intro t ht
  have hkin : Merge.kinetic m (x t).2 = kinetic m (x t) := by
    unfold Merge.kinetic kinetic
    exact sum_congr rfl fun i _ => by ring
  have hE : Merge.kinetic m (x t).2 - potential m (x t) = energy m z := by
    rw [hkin]
    exact h.energy_eq ht
  constructor
  · intro r hr hsep
    have hp := potential_sub_le (z := x t) hm hr (fun _ _ => 0)
      (fun i j hij => Or.inr ⟨rfl, hsep i j hij.ne⟩)
    simp only [sum_const_zero, sub_zero] at hp
    linarith only [hE, hp, hmass r hr, le_abs_self (energy m z), hc]
  · intro i j hij R hR hsep
    rw [Merge.kinetic_merge_binding hij (add_pos (hm i) (hm j)).ne' (x t)]
    have hp := potential_sub_pair_le (z := x t) hm hij hR hsep
    have hb := mul_le_mul_of_nonneg_left (one_le_B m (x t)) (abs_nonneg (energy m z))
    have hcb := mul_le_mul_of_nonneg_right hc (zero_le_one.trans (one_le_B m (x t)))
    linarith only [hE, hp, hmass R hR, binding_le_B m (x t) i j,
      le_abs_self (energy m z), hb, hcb]

#print axioms FiniteEnd.orbitKinetic

end RankThreshold
