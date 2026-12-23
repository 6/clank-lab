import FoxLi.Rand
import Mathlib.Analysis.Complex.ExponentialBounds

set_option linter.unusedSectionVars false

/-! The nested vertex sets of the host, chosen level by level. Every large set is sampled well by
almost all children in every bin, and every pair of vertices lies in few nodes. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {L M S : ℕ}

/-- Number of nodes at depth `m` that contain both vertices. -/
noncomputable def Zn (W : List (Fin L × Fin M) → Finset V) (m : ℕ) (u v : V) : ℝ :=
  ∑ π : List.Vector (Fin L × Fin M) m, ind (u ∈ W π.toList ∧ v ∈ W π.toList)

/-- The next level, from one coin per node, child and vertex. -/
noncomputable def ext [NeZero S] (W : List (Fin L × Fin M) → Finset V) (m : ℕ)
    (χ : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S) :
    List (Fin L × Fin M) → Finset V
  | [] => W []
  | e :: π => if h : π.length = m then W π ∩ univ.filter (fun v => χ (⟨π, h⟩, e) v = 0) else W (e :: π)

lemma ext_old [NeZero S] (W : List (Fin L × Fin M) → Finset V) (m : ℕ)
    (χ : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S) (π : List (Fin L × Fin M))
    (h : π.length ≠ m + 1) : ext W m χ π = W π := by
  cases π with
  | nil => rfl
  | cons e π =>
    have : ¬ π.length = m := fun h' => h (by simp [h'])
    simp [ext, this]

lemma ext_new [NeZero S] (W : List (Fin L × Fin M) → Finset V) (m : ℕ)
    (χ : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S)
    (π : List.Vector (Fin L × Fin M) m) (e : Fin L × Fin M) :
    ext W m χ (e :: π.toList) = W π.toList ∩ univ.filter (fun v => χ (π, e) v = 0) := by
  have h : π.toList.length = m := π.2
  simp only [ext, dif_pos h]
  rfl

lemma Zn_old [NeZero S] (W : List (Fin L × Fin M) → Finset V) (m : ℕ)
    (χ : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S) {k : ℕ} (hk : k ≤ m) (u v : V) :
    Zn (ext W m χ) k u v = Zn W k u v := by
  refine sum_congr rfl fun π _ => ?_
  have h : π.toList.length = k := π.2
  rw [ext_old W m χ _ (by omega)]

lemma Zn_new [NeZero S] (W : List (Fin L × Fin M) → Finset V) (m : ℕ)
    (χ : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S) (u v : V) :
    Zn (ext W m χ) (m+1) u v = ∑ i : List.Vector (Fin L × Fin M) m × (Fin L × Fin M),
      ind (u ∈ W i.1.toList ∧ v ∈ W i.1.toList) * (ind (χ i u = 0) * ind (χ i v = 0)) := by
  unfold Zn
  let eqv : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) ≃ List.Vector (Fin L × Fin M) (m+1) :=
    { toFun := fun i => i.2 ::ᵥ i.1
      invFun := fun π => (π.tail, π.head)
      left_inv := fun i => by simp
      right_inv := fun π => by simp }
  rw [← eqv.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  have : (eqv i).toList = i.2 :: i.1.toList := by simp [eqv]
  rw [this, ext_new]
  simp only [mem_inter, mem_filter, mem_univ, true_and]
  unfold ind
  by_cases h1 : u ∈ W i.1.toList <;> by_cases h2 : v ∈ W i.1.toList <;>
    by_cases h3 : χ i u = 0 <;> by_cases h4 : χ i v = 0 <;> simp [h1, h2, h3, h4]

/-- Average growth of the pair count. -/
lemma pair_growth [NeZero S] (hLM : L * M = S ^ 2) (W : List (Fin L × Fin M) → Finset V) (m : ℕ)
    {u v : V} (huv : u ≠ v) {y : ℝ} (hy : 0 ≤ y) :
    av (fun χ : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S =>
      Real.exp (y * Zn (ext W m χ) (m+1) u v)) ≤ Real.exp ((Real.exp y - 1) * Zn W m u v) := by
  have hS : (0:ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne S)
  let z : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → ℝ := fun i =>
    ind (u ∈ W i.1.toList ∧ v ∈ W i.1.toList)
  have e1 : ∀ χ : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S,
      Real.exp (y * Zn (ext W m χ) (m+1) u v)
        = ∏ i, (1 + z i * (Real.exp y - 1) * (ind (χ i u = 0) * ind (χ i v = 0))) := by
    intro χ
    rw [Zn_new, mul_sum, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    simp only [z]; unfold ind
    split_ifs <;> simp
  simp only [e1]
  rw [av_prod (fun i (ω : V → Fin S) =>
    1 + z i * (Real.exp y - 1) * (ind (ω u = 0) * ind (ω v = 0)))]
  have ey : 0 ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
  have e2 : ∀ i, av (fun ω : V → Fin S =>
      1 + z i * (Real.exp y - 1) * (ind (ω u = 0) * ind (ω v = 0)))
      ≤ Real.exp (z i * (Real.exp y - 1) * (1 / S * (1 / S))) := by
    intro i
    rw [av_two huv (z i * (Real.exp y - 1)) (fun x : Fin S => ind (x = 0)) (fun x => ind (x = 0)),
      av_zero]
    linarith [Real.add_one_le_exp (z i * (Real.exp y - 1) * (1 / S * (1 / S)))]
  refine (prod_le_prod₀ (fun i _ => av_nonneg fun ω => ?_) fun i _ => e2 i).trans ?_
  · have := mul_nonneg (mul_nonneg (ind_nonneg (u ∈ W i.1.toList ∧ v ∈ W i.1.toList)) ey)
      (mul_nonneg (ind_nonneg (ω u = 0)) (ind_nonneg (ω v = 0)))
    simp only [z]; linarith
  · rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    rw [← sum_mul, ← sum_mul, Fintype.sum_prod_type]
    simp only [z, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    have : ((L * M : ℕ) : ℝ) = (S:ℝ) ^ 2 := by exact_mod_cast hLM
    rw [this]; unfold Zn; field_simp

/-- A random subset rarely misses its expected share of `A`. -/
lemma share_fail [NeZero S] (A : Finset V) {η : ℝ} (hη : 0 ≤ η) :
    av (fun ω : V → Fin S => ind ((#(A.filter fun v => ω v = 0) : ℝ) < (1 - η) * (A.card / S)))
      ≤ Real.exp (-(A.card * η ^ 2 / (2 * S))) := by
  have hS : (0:ℝ) < S := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne S)
  have b1 : ∀ ω : V → Fin S,
      ind ((#(A.filter fun v => ω v = 0) : ℝ) < (1 - η) * (A.card / S))
        ≤ Real.exp (η * ((1 - η) * (A.card / S))) *
          ∏ v, (if v ∈ A then Real.exp (-η * ind (ω v = 0)) else 1) := by
    intro ω
    have : ∏ v, (if v ∈ A then Real.exp (-η * ind (ω v = 0)) else 1)
        = Real.exp (-η * #(A.filter fun v => ω v = 0)) := by
      rw [prod_ite_mem, univ_inter, ← Real.exp_sum, ← mul_sum]
      congr 2
      rw [card_filter]; push_cast
      exact sum_congr rfl fun v _ => by unfold ind; split_ifs <;> rfl
    rw [this, ← Real.exp_add]
    by_cases h : (#(A.filter fun v => ω v = 0) : ℝ) < (1 - η) * (A.card / S)
    · rw [ind_true h]
      refine Real.one_le_exp ?_
      nlinarith [mul_le_mul_of_nonneg_left h.le hη]
    · rw [ind_false h]; exact (Real.exp_pos _).le
  refine (av_mono b1).trans ?_
  rw [av_mul, av_prod (fun v (x : Fin S) => if v ∈ A then Real.exp (-η * ind (x = 0)) else 1)]
  have e : ∀ v, av (fun x : Fin S => if v ∈ A then Real.exp (-η * ind (x = 0)) else 1)
      ≤ if v ∈ A then Real.exp ((-η + η ^ 2 / 2) / S) else 1 := by
    intro v
    split_ifs with hv
    · have : ∀ x : Fin S, Real.exp (-η * ind (x = 0)) = 1 + (Real.exp (-η) - 1) * ind (x = 0) := by
        intro x; unfold ind; split_ifs <;> simp
      simp only [this]
      rw [av_add, av_const, av_mul, av_zero]
      have q : Real.exp (-η) ≤ 1 - η + η ^ 2 / 2 := by
        have h1 := Real.quadratic_le_exp_of_nonneg hη
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by nlinarith [sq_nonneg (η - 1)])]
        refine le_trans ?_ h1
        rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (η - 1)])]
        nlinarith [sq_nonneg η, sq_nonneg (η^2), mul_nonneg hη (sq_nonneg η)]
      have : (Real.exp (-η) - 1) * (1 / S) ≤ (-η + η ^ 2 / 2) / S := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS.le
      linarith [Real.add_one_le_exp ((-η + η ^ 2 / 2) / (S:ℝ))]
    · exact (av_const _).le
  refine (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun v _ => av_nonneg fun x => ?_)
    fun v _ => e v) (Real.exp_pos _).le).trans ?_
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact zero_le_one
  · rw [prod_ite_mem, univ_inter, prod_const, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    field_simp; ring

/-- Few children in a bin miss their share, except with small probability. -/
lemma bin_fail [NeZero S] (m b : ℕ) (π : List.Vector (Fin L × Fin M) m) (β : Fin L) (A : Finset V)
    {η : ℝ} (hη : 0 ≤ η) :
    av (fun χ : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S =>
      ind (b < #{i : Fin M | (#(A.filter fun v => χ (π, (β, i)) v = 0) : ℝ)
        < (1 - η) * (A.card / S)}))
      ≤ 2 ^ M * Real.exp (-(A.card * η ^ 2 / (2 * S))) ^ b := by
  set p := Real.exp (-(A.card * η ^ 2 / (2 * S)))
  have p0 : 0 < p := Real.exp_pos _
  have p1 : p ≤ 1 := by
    simp only [p]; rw [Real.exp_le_one_iff]; simp only [Left.neg_nonpos_iff]; positivity
  have R1 : 0 ≤ p⁻¹ - 1 := by linarith [(one_le_inv₀ p0).mpr p1]
  let B : (V → Fin S) → Prop := fun ω =>
    (#(A.filter fun v => ω v = 0) : ℝ) < (1 - η) * (A.card / S)
  let g : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → (V → Fin S) → ℝ := fun j ω =>
    if j.1 = π ∧ j.2.1 = β then 1 + (p⁻¹ - 1) * ind (B ω) else 1
  have only : ∀ f : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → ℝ,
      ∏ j, (if j.1 = π ∧ j.2.1 = β then f j else 1) = ∏ i : Fin M, f (π, (β, i)) := by
    intro f
    rw [Fintype.prod_prod_type, prod_eq_single π, Fintype.prod_prod_type, prod_eq_single β]
    · simp
    · intro b' _ hb; exact prod_eq_one fun i _ => by simp [hb]
    · simp
    · intro b' _ hb; exact prod_eq_one fun i _ => by simp [hb]
    · simp
  have b1 : ∀ χ : List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S,
      ind (b < #{i : Fin M | B (χ (π, (β, i)))}) ≤ p ^ b * ∏ j, g j (χ j) := by
    intro χ
    simp only [g]
    rw [only (fun j => 1 + (p⁻¹ - 1) * ind (B (χ j)))]
    have e : ∏ i : Fin M, (1 + (p⁻¹ - 1) * ind (B (χ (π, (β, i)))))
        = p⁻¹ ^ #{i : Fin M | B (χ (π, (β, i)))} := by
      have : ∀ i : Fin M, (1 + (p⁻¹ - 1) * ind (B (χ (π, (β, i)))))
          = if B (χ (π, (β, i))) then p⁻¹ else 1 := by
        intro i; unfold ind; split_ifs <;> ring
      simp only [this]; rw [prod_ite]; simp
    rw [e]
    by_cases h : b < #{i : Fin M | B (χ (π, (β, i)))}
    · rw [ind_true h]
      have : p⁻¹ ^ b ≤ p⁻¹ ^ #{i : Fin M | B (χ (π, (β, i)))} :=
        pow_le_pow_right₀ (by linarith) h.le
      calc (1:ℝ) = p ^ b * p⁻¹ ^ b := by rw [← mul_pow, mul_inv_cancel₀ p0.ne', one_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    · rw [ind_false h]; positivity
  refine (av_mono b1).trans ?_
  rw [av_mul, av_prod g, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e : ∀ j, av (g j) ≤ if j.1 = π ∧ j.2.1 = β then 2 else 1 := by
    intro j
    simp only [g]
    split_ifs
    · rw [av_add, av_const, av_mul]
      have h1 := mul_le_mul_of_nonneg_left (share_fail (S := S) A hη) R1
      have h2 : (p⁻¹ - 1) * p ≤ 1 := by rw [sub_mul, inv_mul_cancel₀ p0.ne']; linarith
      have h3 : (p⁻¹ - 1) * av (fun ω : V → Fin S => ind (B ω)) ≤ (p⁻¹ - 1) * p := h1
      linarith
    · exact (av_const _).le
  refine (prod_le_prod₀ (fun j _ => av_nonneg fun ω => ?_) fun j _ => e j).trans ?_
  · simp only [g]; split_ifs
    · have := mul_nonneg R1 (ind_nonneg (B ω)); linarith
    · exact zero_le_one
  · rw [only (fun _ => 2)]; simp

/-- Sum over all large sets. -/
lemma sum_large (a0 : ℕ) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) (hr : r * Fintype.card V ≤ 1) :
    ∑ A ∈ univ.filter (fun A : Finset V => a0 ≤ A.card), r ^ (2 * A.card) ≤ 3 * r ^ a0 := by
  have h1 : ∑ A ∈ univ.filter (fun A : Finset V => a0 ≤ A.card), r ^ (2 * A.card)
      ≤ ∑ A : Finset V, r ^ a0 * r ^ A.card := by
    refine (sum_le_sum fun A hA => ?_).trans (sum_le_univ_sum_of_nonneg fun A => by positivity)
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one r0.le r1 (mem_filter.mp hA).2) (by positivity)
  refine h1.trans ?_
  have h2 : ∑ A : Finset V, r ^ A.card = (r + 1) ^ Fintype.card V := by
    have := Finset.sum_pow_mul_eq_add_pow r 1 (univ : Finset V)
    simpa using this
  rw [← mul_sum, h2, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (r + 1) ^ Fintype.card V ≤ Real.exp r ^ Fintype.card V :=
        pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp r) _
    _ = Real.exp (Fintype.card V * r) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

end FoxLi
