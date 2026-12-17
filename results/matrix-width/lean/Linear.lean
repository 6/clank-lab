/- Scalar-line bound and conjugation invariance over arbitrary fields. -/
import Top
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Matrix.Mul

open scoped BigOperators

namespace Width

variable {K : Type} {n : Nat}

private theorem foldl_add_eq_add_sum [AddMonoid K] (xs : List K) (a : K) :
    xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.sum_cons, ih, add_assoc]

theorem sum_eq_finset [AddCommMonoid K] {r : Nat} (f : Fin r → K) :
    sum f = ∑ i, f i := by
  rw [sum, foldl_add_eq_add_sum, zero_add, Fin.sum_ofFn]

theorem prod_eq_mul [NonUnitalNonAssocSemiring K] (A B : Mat K n) :
    prod A B = Matrix.of.symm (Matrix.of A * Matrix.of B) := by
  funext i j
  change (sum fun k => A i k * B k j) = (Matrix.of A * Matrix.of B) i j
  simp [Matrix.mul_apply, sum_eq_finset]

private theorem matrix_of_prod [NonUnitalNonAssocSemiring K] (A B : Mat K n) :
    Matrix.of (prod A B) = Matrix.of A * Matrix.of B := by
  rw [prod_eq_mul, Equiv.apply_symm_apply]

theorem scalarLine [Field K] (p : Poly K) (hnc : ¬ Noncentral n p)
    (T : Mat K n) (hspan : Span p T) : Can p T 1 := by
  classical
  obtain ⟨r, A, c, hA, hT⟩ := hspan
  have hcentral (t : Fin r) : ∃ a, A t = scalar a := by
    by_contra h
    exact hnc ⟨A t, hA t, h⟩
  choose a ha using hcentral
  let s := sum fun t => c t * a t
  have hscalar : T = scalar s := by
    funext i j
    rw [hT i j]
    by_cases hij : i = j
    · simp [ha, scalar, diag, hij, s]
    · simp [ha, scalar, diag, hij, sum_eq_finset]
  by_cases h : ∃ b : K, b ≠ 0 ∧ InImage p (scalar (n := n) b)
  · obtain ⟨b, hb, hbin⟩ := h
    refine ⟨1, le_rfl, (fun _ => scalar b), (fun _ => s / b), (fun _ => hbin), ?_⟩
    intro i j
    rw [hscalar, sum_eq_finset, Fin.sum_univ_one]
    by_cases hij : i = j <;> simp [scalar, diag, hij, div_mul_cancel₀ s hb]
  · have hazero (t : Fin r) : a t = 0 := by
      by_contra ht
      exact h ⟨a t, ht, ha t ▸ hA t⟩
    have hszero : s = 0 := by
      simp [s, sum_eq_finset, hazero]
    refine ⟨0, Nat.zero_le 1, Fin.elim0, Fin.elim0, (fun i => i.elim0), ?_⟩
    intro i j
    simp [hscalar, hszero, scalar, diag, sum_eq_finset]

private abbrev Square (K : Type) (n : Nat) := Matrix (Fin n) (Fin n) K

private theorem scalar_eq_smul_one [Field K] (a : K) :
    Matrix.of (scalar (n := n) a) = a • (1 : Square K n) := by
  funext i j
  by_cases hij : i = j <;> simp [scalar, diag, Matrix.smul_apply, hij]

private theorem eval_conjugation [Field K] (x : Nat → Mat K n)
    (P Q : Square K n) (hPQ : P * Q = 1) (hQP : Q * P = 1) (p : Poly K) :
    Matrix.of (eval (fun i => P * Matrix.of (x i) * Q) p) =
      P * Matrix.of (eval x p) * Q := by
  let y : Nat → Mat K n := fun i => P * Matrix.of (x i) * Q
  change Matrix.of (eval y p) = _
  induction p with
  | const a =>
    change Matrix.of (scalar (n := n) a) = P * Matrix.of (scalar (n := n) a) * Q
    simp [scalar_eq_smul_one, Matrix.smul_mul, hPQ]
  | var i => rfl
  | add p q hp hq =>
    change
      Matrix.of (eval y p) + Matrix.of (eval y q) =
        P * (Matrix.of (eval x p) + Matrix.of (eval x q)) * Q
    rw [hp, hq, mul_add, add_mul]
  | mul p q hp hq =>
    simp only [eval, matrix_of_prod, hp, hq]
    let X : Square K n := eval x p
    let Y : Square K n := eval x q
    calc
      (P * X * Q) * (P * Y * Q) = P * X * (Q * P) * Y * Q := by simp only [mul_assoc]
      _ = P * (X * Y) * Q := by rw [hQP, mul_one, mul_assoc P X Y]

theorem conjugate [Field K] (p : Poly K) (D A : Mat K n)
    (hD : InImage p D) (hDA : Similar D A) : InImage p A := by
  obtain ⟨x, rfl⟩ := hD
  obtain ⟨P, Q, hPQ, hQP, hA⟩ := hDA
  change Matrix.of (prod P Q) = Matrix.of (scalar 1) at hPQ
  change Matrix.of (prod Q P) = Matrix.of (scalar 1) at hQP
  change Matrix.of (prod (prod P (eval x p)) Q) = Matrix.of A at hA
  rw [matrix_of_prod, scalar_eq_smul_one, one_smul] at hPQ hQP
  rw [matrix_of_prod, matrix_of_prod] at hA
  exact ⟨fun i => Matrix.of P * Matrix.of (x i) * Matrix.of Q,
    (eval_conjugation x P Q hPQ hQP p).trans hA⟩

#print axioms sum_eq_finset
#print axioms prod_eq_mul
#print axioms scalarLine
#print axioms conjugate

end Width
