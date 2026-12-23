import DW.Defs

/-! # The recursive matrices `Mat`: invertibility and the graph equation -/

open Finset

namespace DW.Limit

theorem Mat_zero {d i j : ℕ} (h : d ≤ i ∨ d ≤ j) : Mat d i j = 0 := by
  cases d with
  | zero => rfl
  | succ d => simp only [Mat]; exact dite_eq_right (by omega)

/-- The matrix inverted by `Mat (d+1)`. -/
noncomputable def Amat (d i j : ℕ) : ℚ :=
  (if i = j then 4 else 0) - (if i + 1 = j ∨ j + 1 = i then 1 else 0) - Mat d i j

theorem sum_adj {R : Type*} [CommRing R] (d i : ℕ) (hi : i < d + 1) (x : ℕ → R) :
    ∑ j ∈ range (d + 1), (if i + 1 = j ∨ j + 1 = i then (1 : R) else 0) * x j =
      (if i + 1 < d + 1 then x (i + 1) else 0) + (if 0 < i then x (i - 1) else 0) := by
  have e : ∀ j, (if i + 1 = j ∨ j + 1 = i then (1 : R) else 0) * x j =
      (if i + 1 = j then x j else 0) + (if i = j + 1 then x j else 0) := by
    intro j
    by_cases h1 : i + 1 = j
    · have : ¬ i = j + 1 := by omega
      simp [h1, this]
    · by_cases h2 : j + 1 = i
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
  simp_rw [e, sum_add_distrib]
  congr 1
  · rw [sum_ite_eq]; simp
  · rcases i with _ | i
    · simp
    · have : ∀ j, (i + 1 = j + 1) = (i = j) := fun j => by simp
      simp_rw [this]
      rw [sum_ite_eq]
      simp
      intro h; omega

theorem Amat_mul (d i : ℕ) (hi : i < d + 1) (x : ℕ → ℚ) :
    ∑ j ∈ range (d + 1), Amat d i j * x j =
      4 * x i - ((if i + 1 < d + 1 then x (i + 1) else 0) + (if 0 < i then x (i - 1) else 0))
        - ∑ j ∈ range d, Mat d i j * x j := by
  rw [← sum_adj d i hi x]
  have : ∑ j ∈ range d, Mat d i j * x j = ∑ j ∈ range (d + 1), Mat d i j * x j := by
    rw [sum_range_succ, Mat_zero (Or.inr le_rfl)]; simp
  rw [this]
  have h4 : 4 * x i = ∑ j ∈ range (d + 1), (if i = j then 4 else 0) * x j := by
    simp [ite_mul, sum_ite_eq, hi]
  rw [h4, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Amat]; ring

/-- `Mat d` has sup norm at most one. -/
def Contr (d : ℕ) : Prop := ∀ (x : ℕ → ℚ) (B : ℚ), 0 ≤ B → (∀ j < d, |x j| ≤ B) →
  ∀ i, |∑ j ∈ range d, Mat d i j * x j| ≤ B

theorem Amat_bound {d : ℕ} (hd : Contr d) (x : ℕ → ℚ) (B : ℚ)
    (h : ∀ i < d + 1, |∑ j ∈ range (d + 1), Amat d i j * x j| ≤ B) :
    ∀ i < d + 1, |x i| ≤ B := by
  obtain ⟨i0, h0, hmax⟩ := exists_max_image (range (d + 1)) (fun i => |x i|) ⟨0, by simp⟩
  rw [mem_range] at h0
  have hm : ∀ j < d + 1, |x j| ≤ |x i0| := fun j hj => hmax j (mem_range.2 hj)
  have key : |x i0| ≤ B := by
    have h1 := h i0 h0
    rw [Amat_mul d i0 h0] at h1
    have h2 := hd x _ (abs_nonneg (x i0)) (fun j hj => hm j (by omega)) i0
    have h3 : |(if i0 + 1 < d + 1 then x (i0 + 1) else 0)| ≤ |x i0| := by
      split_ifs with c
      · exact hm _ c
      · simp
    have h4 : |(if 0 < i0 then x (i0 - 1) else 0)| ≤ |x i0| := by
      split_ifs with c
      · exact hm _ (by omega)
      · simp
    rw [abs_le] at h1 h2 h3 h4
    rcases abs_cases (x i0) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h2 h3 h4 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  exact fun i hi => (hm i hi).trans key

/-- The matrix as a `Fin` matrix. -/
noncomputable def AF (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
  Matrix.of fun a b => Amat d a b

theorem Mat_succ (d : ℕ) (i j : Fin (d + 1)) : Mat (d + 1) i j = (AF d)⁻¹ i j := by
  have e : AF d = Matrix.of fun a b : Fin (d + 1) =>
      (if a = b then 4 else 0) - (if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then 1 else 0)
        - Mat d a b := by
    ext a b
    simp only [AF, Matrix.of_apply, Amat, Fin.ext_iff]
  rw [e]
  simp only [Mat]
  rw [dite_eq_left (show (i : ℕ) < d + 1 ∧ (j : ℕ) < d + 1 from ⟨i.2, j.2⟩)]

theorem mulVec_AF (d : ℕ) (x : ℕ → ℚ) (i : Fin (d + 1)) :
    (AF d).mulVec (fun j => x j) i = ∑ j ∈ range (d + 1), Amat d i j * x j := by
  rw [Matrix.mulVec, dotProduct, ← Fin.sum_univ_eq_sum_range (fun j => Amat d i j * x j)]
  rfl

/-- Extension of a vector by zero. -/
def ext0 {d : ℕ} (v : Fin d → ℚ) (j : ℕ) : ℚ := if h : j < d then v ⟨j, h⟩ else 0

theorem ext0_coe {d : ℕ} (v : Fin d → ℚ) : (fun j : Fin d => ext0 v j) = v := by
  ext j; simp [ext0]

theorem isUnit_AF {d : ℕ} (hd : Contr d) : IsUnit (AF d).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hv
  have := Amat_bound hd (ext0 v) 0 (fun i hi => by
    rw [← mulVec_AF d (ext0 v) ⟨i, hi⟩, ext0_coe, h0]; simp)
  ext j
  have := this j j.2
  rw [← ext0_coe v]
  simpa using this

theorem contr : ∀ d, Contr d
  | 0 => fun x B hB _ i => by simpa using hB
  | d + 1 => by
    intro x B hB hx i
    have hu := isUnit_AF (contr d)
    by_cases hi : i < d + 1
    swap
    · rw [sum_eq_zero fun j _ => by rw [Mat_zero (Or.inl (by omega)), zero_mul]]; simpa using hB
    set y : Fin (d + 1) → ℚ := (AF d)⁻¹.mulVec (fun j => x j) with hy
    have e : (AF d).mulVec y = fun j : Fin (d + 1) => x j := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    have := Amat_bound (contr d) (ext0 y) B (fun i hi => by
      rw [← mulVec_AF d (ext0 y) ⟨i, hi⟩, ext0_coe, e]; exact hx i hi) i hi
    have e2 : ext0 y i = ∑ j ∈ range (d + 1), Mat (d + 1) i j * x j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => Mat (d + 1) i j * x j)]
      simp only [ext0, hi, dite_true, hy, Matrix.mulVec, dotProduct]
      exact sum_congr rfl fun j _ => by rw [← Mat_succ d ⟨i, hi⟩ j]
    rwa [e2] at this

theorem Mat_mul_Amat (d i l : ℕ) (hi : i < d + 1) (hl : l < d + 1) :
    ∑ j ∈ range (d + 1), Mat (d + 1) i j * Amat d j l = if i = l then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_AF (contr d))) ⟨i, hi⟩) ⟨l, hl⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Fin.ext_iff] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun j => Mat (d + 1) i j * Amat d j l)]
  exact sum_congr rfl fun j _ => by rw [← Mat_succ d ⟨i, hi⟩ j]; rfl

/-- Solving the limiting equation: `(4 - J - Mat d) R = p` gives `R = Mat (d+1) p`. -/
theorem graph {k : Type*} [Field k] [CharZero k] (d : ℕ) (R p : ℕ → k)
    (h : ∀ i < d + 1, 4 * R i - ((if i + 1 < d + 1 then R (i + 1) else 0) +
      (if 0 < i then R (i - 1) else 0)) - ∑ j ∈ range d, (Mat d i j : k) * R j = p i) :
    ∀ i < d + 1, R i = ∑ j ∈ range (d + 1), (Mat (d + 1) i j : k) * p j := by
  intro i hi
  have hA : ∀ j < d + 1, ∑ l ∈ range (d + 1), (Amat d j l : k) * R l = p j := by
    intro j hj
    rw [← h j hj, ← sum_adj d j hj R]
    have : ∑ l ∈ range d, (Mat d j l : k) * R l = ∑ l ∈ range (d + 1), (Mat d j l : k) * R l := by
      rw [sum_range_succ, Mat_zero (Or.inr le_rfl)]; simp
    rw [this]
    have h4 : 4 * R j = ∑ l ∈ range (d + 1), (if j = l then 4 else 0) * R l := by
      simp [ite_mul, sum_ite_eq, hj]
    rw [h4, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by
      rw [Amat]; push_cast [apply_ite (Rat.cast : ℚ → k)]; ring
  calc R i = ∑ l ∈ range (d + 1), (if i = l then 1 else 0) * R l := by simp [ite_mul, hi]
    _ = ∑ l ∈ range (d + 1), (∑ j ∈ range (d + 1), (Mat (d + 1) i j : k) * Amat d j l) * R l := by
        refine sum_congr rfl fun l hl => ?_
        have := congrArg (Rat.cast : ℚ → k) (Mat_mul_Amat d i l hi (mem_range.1 hl))
        push_cast [apply_ite (Rat.cast : ℚ → k)] at this
        rw [this]
    _ = ∑ j ∈ range (d + 1), (Mat (d + 1) i j : k) * ∑ l ∈ range (d + 1), (Amat d j l : k) * R l := by
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := sum_congr rfl fun j hj => by rw [hA j (mem_range.1 hj)]

end DW.Limit
