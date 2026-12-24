import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Tour.Parity

/-! Sign patterns of real polynomials of bounded degree. -/
namespace Alternating
open Polynomial Finset
set_option autoImplicit false
variable {n d : ℕ}

/-- The value at `t` of the polynomial with coefficients `c`. -/
def value (c : Fin d → ℝ) (t : ℝ) : ℝ := ∑ j, c j * t ^ (j : ℕ)

/-- `x` records the signs of `c` at the points `α`, with `true` for minus. -/
def SignsOf (α : Fin n → ℝ) (c : Fin d → ℝ) (x : Fin n → Bool) : Prop :=
  ∀ i, if x i then value c (α i) < 0 else 0 < value c (α i)

noncomputable def poly (c : Fin d → ℝ) : ℝ[X] := ∑ j, C (c j) * X ^ (j : ℕ)

theorem eval_poly (c : Fin d → ℝ) (t : ℝ) : (poly c).eval t = value c t := by
  simp [poly, value, eval_finsetSum]

/-- Places of the sign changes. -/
def breaks (x : Sign (n+1)) : Finset (Fin n) := univ.filter fun i => x i.castSucc ≠ x i.succ

theorem card_breaks (x : Sign (n+1)) : (breaks x).card = Changes x := by
  rw [changes_eq, breaks, card_filter]
  refine sum_congr rfl fun i _ => ?_
  cases x i.castSucc <;> cases x i.succ <;> simp

theorem few_changes {α : Fin (n+1) → ℝ} (mono : StrictMono α) (c : Fin d → ℝ)
    (x : Sign (n+1)) (h : SignsOf α c x) : Changes x ≤ d - 1 := by
  have nz : ∀ i, value c (α i) ≠ 0 := fun i => by
    have := h i; split at this
    · exact this.ne
    · exact this.ne'
  have p0 : poly c ≠ 0 := fun e => nz 0 (by rw [← eval_poly, e, eval_zero])
  have root : ∀ i ∈ breaks x, ∃ r, α i.castSucc < r ∧ r < α i.succ ∧ (poly c).eval r = 0 := by
    intro i hi
    have ne : x i.castSucc ≠ x i.succ := by simpa [breaks] using hi
    have lt := mono (Fin.castSucc_lt_succ (i := i))
    have cont : ContinuousOn (fun t => (poly c).eval t) (Set.Icc (α i.castSucc) (α i.succ)) :=
      (poly c).continuous.continuousOn
    have a := h i.castSucc
    have b := h i.succ
    simp only [← eval_poly] at a b
    cases xa : x i.castSucc <;> cases xb : x i.succ <;> simp only [xa, xb] at a b ne
    · exact absurd rfl ne
    · obtain ⟨r, hr, e⟩ := intermediate_value_Ioo' lt.le cont ⟨by simpa using b, by simpa using a⟩
      exact ⟨r, hr.1, hr.2, e⟩
    · obtain ⟨r, hr, e⟩ := intermediate_value_Ioo lt.le cont ⟨by simpa using a, by simpa using b⟩
      exact ⟨r, hr.1, hr.2, e⟩
    · exact absurd rfl ne
  choose! r r1 r2 r3 using root
  have lt_of : ∀ i ∈ breaks x, ∀ j ∈ breaks x, i < j → r i < r j := by
    intro i hi j hj ij
    refine (r2 i hi).trans_le (le_trans (mono.monotone ?_) (r1 j hj).le)
    exact Fin.succ_le_castSucc_iff.mpr ij
  have inj : Set.InjOn r (breaks x) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with g | g | g
    · exact absurd e (lt_of i hi j hj g).ne
    · exact g
    · exact absurd e (lt_of j hj i hi g).ne'
  rw [← card_breaks, ← card_image_of_injOn inj]
  have sub : (breaks x).image r ⊆ (poly c).roots.toFinset := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    rw [Multiset.mem_toFinset, mem_roots p0]
    exact r3 i hi
  have deg : (poly c).natDegree ≤ d - 1 := by
    have : (poly c).degree < d := degree_sum_fin_lt c
    have := (natDegree_lt_iff_degree_lt p0).mpr this
    omega
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg))

theorem few_changes_realized {α : Fin (n+1) → ℝ} (mono : StrictMono α) (x : Sign (n+1))
    (h : Changes x < d) : ∃ c : Fin d → ℝ, SignsOf α c x := by
  let β : Fin n → ℝ := fun i => (α i.castSucc + α i.succ) / 2
  have lt : ∀ i : Fin n, α i.castSucc < β i ∧ β i < α i.succ := by
    intro i
    have := mono (Fin.castSucc_lt_succ (i := i))
    constructor <;> simp only [β] <;> linarith
  let Q : ℝ[X] := ∏ i ∈ breaks x, (X - C (β i))
  have evQ : ∀ t, Q.eval t = ∏ i ∈ breaks x, (t - β i) := fun t => by simp [Q, eval_prod]
  have below : ∀ (i j : Fin n), i < j → α i.succ < β j := fun i j ij =>
    (mono.monotone (Fin.succ_le_castSucc_iff.mpr ij)).trans_lt (lt j).1
  have above : ∀ (i j : Fin n), j < i → β j < α i.castSucc := fun i j ij =>
    (lt j).2.trans_le (mono.monotone (Fin.succ_le_castSucc_iff.mpr ij))
  have same : ∀ i j : Fin n, j ≠ i → 0 < (α i.castSucc - β j) * (α i.succ - β j) := by
    intro i j ne
    rcases lt_or_gt_of_ne ne with g | g
    · have := above i j g
      have := mono (Fin.castSucc_lt_succ (i := i))
      exact mul_pos (by linarith) (by linarith)
    · have := below i j g
      have := mono (Fin.castSucc_lt_succ (i := i))
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have stay : ∀ i : Fin n, i ∉ breaks x → 0 < Q.eval (α i.castSucc) * Q.eval (α i.succ) := by
    intro i hi
    rw [evQ, evQ, ← prod_mul_distrib]
    exact prod_pos fun j hj => same i j fun e => hi (e ▸ hj)
  have flip : ∀ i : Fin n, i ∈ breaks x → Q.eval (α i.castSucc) * Q.eval (α i.succ) < 0 := by
    intro i hi
    rw [evQ, evQ, ← prod_mul_distrib, ← mul_prod_erase _ _ hi]
    refine mul_neg_of_neg_of_pos ?_ (prod_pos fun j hj => same i j (ne_of_mem_erase hj))
    exact mul_neg_of_neg_of_pos (by linarith [(lt i).1]) (by linarith [(lt i).2])
  have nz : ∀ i, Q.eval (α i) ≠ 0 := by
    intro i
    rw [evQ, prod_ne_zero_iff]
    intro j _ e
    rcases lt_or_ge i j.succ with g | g
    · have : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr g
      have := mono.monotone this
      linarith [(lt j).1]
    · have := mono.monotone g
      linarith [(lt j).2]
  -- orient the polynomial at the first point
  let e : Bool → ℝ := fun b => if b then -1 else 1
  let s : ℝ := e (x 0) * Q.eval (α 0)
  have key : ∀ i, 0 < e (x i) * (s * Q.eval (α i)) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have : e (x 0) * (s * Q.eval (α 0)) = (e (x 0) * Q.eval (α 0))^2 := by simp only [s]; ring
      rw [this]
      have : e (x 0) ≠ 0 := by simp only [e]; split <;> norm_num
      have := mul_ne_zero this (nz 0)
      positivity
    | succ i ih =>
      have mul : 0 < (e (x i.castSucc) * e (x i.succ)) *
          (Q.eval (α i.castSucc) * Q.eval (α i.succ)) := by
        by_cases hi : i ∈ breaks x
        · have a := flip i hi
          have ne : x i.castSucc ≠ x i.succ := by simpa [breaks] using hi
          have : e (x i.castSucc) * e (x i.succ) = -1 := by
            revert ne; cases x i.castSucc <;> cases x i.succ <;> simp [e]
          rw [this]; linarith
        · have a := stay i hi
          have eq : x i.castSucc = x i.succ := by simpa [breaks] using hi
          have : e (x i.castSucc) * e (x i.succ) = 1 := by
            rw [eq]; cases x i.succ <;> simp [e]
          rw [this]; linarith
      have := mul_pos ih mul
      have sq : e (x i.castSucc) * (s * Q.eval (α i.castSucc)) *
          ((e (x i.castSucc) * e (x i.succ)) * (Q.eval (α i.castSucc) * Q.eval (α i.succ))) =
          (e (x i.castSucc) * Q.eval (α i.castSucc))^2 * (e (x i.succ) * (s * Q.eval (α i.succ))) := by
        ring
      rw [sq] at this
      exact pos_of_mul_pos_right this (sq_nonneg _)
  let p : ℝ[X] := C s * Q
  have dp : p.natDegree < d := by
    refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans ?_) (card_breaks x ▸ h)
    exact (natDegree_prod_le _ _).trans (by simp)
  refine ⟨fun j => p.coeff j, fun i => ?_⟩
  have val : value (fun j : Fin d => p.coeff j) (α i) = s * Q.eval (α i) := by
    have := eval_eq_sum_range' dp (α i)
    rw [Finset.sum_range] at this
    rw [value, ← this]; simp [p]
  rw [val]
  have := key i
  cases h : x i <;> simp only [h, e] at this ⊢ <;> simp at this ⊢ <;> linarith

end Alternating
