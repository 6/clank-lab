/- A finite moment obstruction, independent of spectral theory. -/
import Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

namespace Width.Residual
open Matrix Moments
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
private lemma advance {Y Z U : M K n} {a b : K}
    (yy : Y * Y = a • (1 : M K n)) (zz : Z * Z = b • (1 : M K n))
    (cu : Y * U = U * Y) (ty : trace (U * Y) = 0) (tz : trace (U * Z) = 0) :
    ((Y + Z)^2 * U) * Y = Y * ((Y + Z)^2 * U) ∧
    trace (((Y + Z)^2 * U) * Y) = 0 := by
  have cy : (Y+Z)^2 * Y = Y * (Y+Z)^2 := by
    simp only [pow_two, add_mul, mul_add, mul_assoc, yy, zz, Matrix.mul_smul,
      Matrix.smul_mul, one_mul, mul_one]
    rw [← mul_assoc Y Y, yy, Matrix.smul_mul, one_mul]
    abel
  constructor
  · rw [mul_assoc, ← cu, ← mul_assoc, cy, mul_assoc]
  rw [mul_assoc, ← cu, pow_two, add_mul, mul_add, mul_add, yy, zz,
    add_mul, add_mul, add_mul, ← mul_assoc (Y * Z) Y, ← mul_assoc (Z * Y) Y, mul_assoc Z Y Y, yy]
  have mid : trace (Y * Z * Y * U) = 0 := by
    rw [mul_assoc (Y*Z), cu, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc,
      yy, Matrix.smul_mul, one_mul, Matrix.smul_mul, trace_smul,
      trace_mul_comm, tz, smul_zero]
  simp only [trace_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    trace_smul, smul_eq_mul, cu, ty, tz, mid, trace_mul_comm Z U, mul_zero, add_zero]

omit [CharZero K] in
private lemma odd {Y Z : M K n} {a b : K}
    (yy : Y * Y = a • (1 : M K n)) (zz : Z * Z = b • (1 : M K n))
    (ty : trace Y = 0) (tz : trace Z = 0) (k : ℕ) :
    trace ((Y+Z)^(2*k+1)) = 0 := by
  have aux (j : ℕ) :
      let U := ((Y+Z)^2)^j
      Y * U = U * Y ∧ Z * U = U * Z ∧ trace (U * Y) = 0 ∧ trace (U * Z) = 0 := by
    induction j with
    | zero => simp [ty,tz]
    | succ j ih =>
      obtain ⟨hy,hz,vy,vz⟩ := ih
      have h := advance yy zz hy vy vz
      have g := advance zz yy hz vz vy
      rw [add_comm Z Y] at g
      rw [pow_succ']
      exact ⟨h.1.symm,g.1.symm,h.2,g.2⟩
  obtain ⟨_,_,u,v⟩ := aux k
  rw [pow_succ,pow_mul,mul_add,trace_add,u,v,zero_add]

structure Data (K : Type) where
  t : K
  x : K
  e : K
  w : K

def step (N b z : K) (d : Data K) : Data K :=
  ⟨d.t-d.x-N*d.e, d.x-b*d.t-N*d.w, d.e-d.w-N*d.e, d.w-b*d.e-N*z*d.e⟩

def seq (N b z : K) : ℕ → Data K
  | 0 => ⟨N,0,1,z⟩
  | k+1 => step N b z (seq N b z k)

def data (X E U : M K n) : Data K :=
  ⟨trace U, trace (U*X), trace (E*U), trace (E*X*U)⟩

omit [CharZero K] in
private lemma moments {X E : M K n} {b z : K}
    (xx : X*X = b • (1 : M K n)) (tx : trace X = 0)
    (ee : E*E = E) (te : trace E = 1) (ex : E*X*E = z • E)
    (zx : trace (E*X) = z) (k : ℕ) :
    data X E ((1-X-(n:K) • E)^k) = seq (n:K) b z k := by
  let R := 1-X-(n:K) • E
  induction k with
  | zero =>
    simp [seq, data, tx, te, zx, trace_one]
  | succ k ih =>
    rw [seq, ← ih]
    change data X E (R^(k+1)) = step (n:K) b z (data X E (R^k))
    unfold step data
    congr 1
    · rw [pow_succ]
      conv_lhs => arg 1; rhs; unfold R
      simp only [mul_sub, mul_one, Matrix.mul_smul, trace_sub, trace_smul,
        smul_eq_mul, trace_mul_comm (R^k) E]
    · rw [pow_succ, mul_assoc]
      conv_lhs => arg 1; rhs; lhs; unfold R
      simp only [sub_mul, one_mul, xx, Matrix.smul_mul, mul_sub, Matrix.mul_smul,
        mul_one,trace_sub, trace_smul, smul_eq_mul, trace_mul_comm (R^k) (E*X)]
    · rw [pow_succ', ← mul_assoc]
      conv_lhs => arg 1; lhs; rhs; unfold R
      simp only [mul_sub, mul_one, ee, Matrix.mul_smul, sub_mul, Matrix.smul_mul,
        trace_sub, trace_smul, smul_eq_mul]
    · rw [pow_succ', ← mul_assoc]
      conv_lhs => arg 1; lhs; rhs; unfold R
      simp only [mul_sub, mul_one, ex, Matrix.mul_smul, sub_mul, Matrix.smul_mul,
        trace_sub, trace_smul, smul_eq_mul, mul_assoc E X X, xx, mul_assoc (n:K)]

set_option maxHeartbeats 1200000 in
private lemma incompat (N b z : K)
    (h : N*(N-6)*(N-4)*(N-3)*(N-2)*(N-1)*(N+2) ≠ 0)
    (u : (seq N b z 3).t = 0) (v : (seq N b z 5).t = 0)
    (w : (seq N b z 7).t = 0) : False := by
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨a,g⟩,d⟩,c⟩,e⟩,f⟩,j⟩ := h
  have t3 : (seq N b z 3).t = -N*(N-2)*(N+3*z-1) := by
    simp only [seq, step]
    ring
  rw [t3] at u
  have u' := (mul_eq_zero.mp u).resolve_left (mul_ne_zero (neg_ne_zero.mpr a) e)
  have hz : z = (1-N)/3 := by linear_combination u'/3
  subst z
  have t5 : (seq N b ((1-N)/3) 5).t =
      (-N*(N-4)*(N-2)/9)*(15*b-N^2+4*N-3) := by
    simp only [seq, step]
    ring
  rw [t5] at v
  have v' := (mul_eq_zero.mp v).resolve_left
    (div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr a) d) e) (by norm_num))
  have hb : b = (N-1)*(N-3)/15 := by linear_combination v'/15
  subst b
  have t7 : (seq N ((N-1)*(N-3)/15) ((1-N)/3) 7).t =
      4*N*(N-6)*(N-4)*(N-3)*(N-2)*(N-1)*(N+2)/675 := by
    simp only [seq, step]
    ring
  rw [t7] at w
  exact (by simp [mul_eq_zero,a,g,d,c,e,f,j] :
    4*N*(N-6)*(N-4)*(N-3)*(N-2)*(N-1)*(N+2)/675 ≠ 0) w
theorem noThree (hn : 7 ≤ n) {X Y Z E : M K n} {a b c z : K}
    (xx : X*X = a • (1 : M K n)) (tx : trace X = 0)
    (yy : Y*Y = b • (1 : M K n)) (ty : trace Y = 0)
    (zz : Z*Z = c • (1 : M K n)) (tz : trace Z = 0)
    (ee : E*E = E) (te : trace E = 1) (ex : E*X*E = z • E)
    (zx : trace (E*X) = z) : 1 - (n:K) • E ≠ X + Y + Z := by
  intro h
  have he : 1-X-(n:K) • E = Y+Z := by
    rw [sub_right_comm,h]
    abel
  have u (k : ℕ) : (seq (n:K) a z (2*k+1)).t = 0 := by
    rw [← moments xx tx ee te ex zx, he]
    exact odd yy zz ty tz k
  refine incompat (n:K) a z ?_ (u 1) (u 2) (u 3)
  simp only [mul_ne_zero_iff, sub_ne_zero]
  repeat' apply And.intro
  all_goals norm_cast <;> omega

#print axioms noThree
end Width.Residual
