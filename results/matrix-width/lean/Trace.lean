/- Trace obstruction for the Width definitions. -/
import Linear
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

namespace Width.Moments
open Matrix
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
abbrev M (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
def q (A : M K n) := trace (A * A)
def r (A : M K n) := trace (A * A * A)
def graph (A : M K n) : M K n :=
  (q A * q A) • A + (q A * r A) • (1 : M K n)

def Realized (p : Poly K) (n : ℕ) : Prop :=
  ∀ B : M K n, InImage p B ↔ ∃ A : M K n, trace A = 0 ∧ B = graph A

omit [CharZero K] in
private lemma scale {A : M K n} (ha : trace A = 0) (c : K) :
    ∃ H : M K n, ∃ b : K, c • graph A = H + b • (1 : M K n) ∧
      trace H = 0 ∧ r H = b * q H ∧ (q H = 0 → b = 0) := by
  refine ⟨(c * (q A * q A)) • A, c * (q A * r A), ?_, ?_, ?_, ?_⟩
  · rw [graph, smul_add, smul_smul, smul_smul]
  · rw [trace_smul, ha, smul_zero]
  · simp only [r, q, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    ring
  · simp only [q, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      mul_eq_zero]
    tauto

private lemma pair (hn : 0 < n) {A B : M K n} (ha : trace A = 0)
    (hb : trace B = 0) (c d : K) :
    c • graph A + d • graph B ≠ (1 : M K n) := by
  intro e
  obtain ⟨H,u,eu,hu,ru,qu⟩ := scale ha c
  obtain ⟨J,v,ev,hv,rv,qv⟩ := scale hb d
  rw [eu,ev, add_add_add_comm, ← add_smul] at e
  have t := congrArg Matrix.trace e
  simp only [trace_add, hu, hv, zero_add, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul] at t
  have tot : u + v = 1 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    (t.trans (one_mul _).symm)
  rw [tot, one_smul, add_eq_right] at e
  have h := eq_neg_of_add_eq_zero_left e
  have sq : q H = q J := by rw [h, q, neg_mul_neg, q]
  have cu : r H = -r J := by rw [h, r, neg_mul_neg, mul_neg, trace_neg, r]
  rw [ru,rv,sq] at cu
  have z : q J = 0 := by
    have f : (u + v) * q J = 0 := by rw [add_mul, cu, neg_add_cancel]
    rwa [tot, one_mul] at f
  rw [qu (sq.trans z),qv z,zero_add] at tot
  exact zero_ne_one tot

private lemma obstruct {p : Poly K} (hn : 0 < n) (h : Realized p n) :
    ¬ Can p (scalar (n := n) 1) 2 := by
  rintro ⟨k,hk,A,c,ha,e⟩
  have one : (scalar (n := n) (1 : K)) = (fun i j => (1 : M K n) i j) := rfl
  rw [one] at e
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · have d := e ⟨0,hn⟩ ⟨0,hn⟩
    simp [sum] at d
  · obtain ⟨U,hu,eu⟩ := (h (Matrix.of (A 0))).mp (ha 0)
    apply pair hn hu hu (c 0) 0
    rw [zero_smul, add_zero, ← eu]
    ext i j
    simpa [sum,List.ofFn_succ] using (e i j).symm
  · obtain ⟨U,hu,eu⟩ := (h (Matrix.of (A 0))).mp (ha 0)
    obtain ⟨V,hv,ev⟩ := (h (Matrix.of (A 1))).mp (ha 1)
    apply pair hn hu hv (c 0) (c 1)
    rw [← eu, ← ev]
    ext i j
    simpa [sum,List.ofFn_succ] using (e i j).symm
private def triple (m : ℕ) (a b c : K) : M K (m + 3) :=
  diagonal (Fin.cons a (Fin.cons b (Fin.cons c (fun _ => 0))))

omit [CharZero K] in
private lemma three (m : ℕ) (a b c : K) :
    trace (triple m a b c) = a + b + c ∧
    q (triple m a b c) = a*a + b*b + c*c ∧
    r (triple m a b c) = a*a*a + b*b*b + c*c*c := by
  simp [triple, q, r, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_succ, add_assoc]

private lemma span {p : Poly K} (m : ℕ) (h : Realized p (m+3)) :
    Span p (scalar (n := m+3) 1) := by
  let A := triple m (1:K) 1 (-2)
  let B := triple m (-2:K) 1 1
  let C := triple m (1:K) (-2) 1
  have a : trace A = 0 ∧ q A = 6 ∧ r A = -6 := by
    -- specialized power sums
    have e := three m (1:K) 1 (-2)
    norm_num at e
    exact e
  have b : trace B = 0 ∧ q B = 6 ∧ r B = -6 := by
    have e := three m (-2:K) 1 1
    norm_num at e
    exact e
  have c : trace C = 0 ∧ q C = 6 ∧ r C = -6 := by
    have e := three m (1:K) (-2) 1
    norm_num at e
    exact e
  have zero : A + B + C = 0 := by
    unfold A B C triple
    rw [diagonal_add,diagonal_add]
    convert diagonal_zero (n := Fin (m+3)) (α := K) using 2
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ ?_ k) j) i
    all_goals
      simp only [Fin.cons_zero, Fin.cons_succ]
      intros
      ring
  let X : Fin 3 → M K (m+3) := ![A,B,C]
  refine ⟨3,fun i => graph (X i),fun _ => (-108:K)⁻¹,?_,?_⟩
  · intro i
    apply (h _).mpr
    refine ⟨X i,?_,rfl⟩
    have t : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases t with rfl | rfl | rfl
    · exact a.1
    · exact b.1
    · exact c.1
  · intro i j
    change (1 : M K (m+3)) i j = _
    have z : A i j + B i j + C i j = 0 := congrArg (fun D => D i j) zero
    simp [sum, List.ofFn_succ, X, graph, a.2.1, a.2.2, b.2.1, b.2.2, c.2.1, c.2.2]
    rw [show C i j = -(A i j + B i j) from eq_neg_of_add_eq_zero_right z]
    ring

theorem traceGraph_of_realized (hn : 3 ≤ n) (realized : ∃ p : Poly K, Realized p n) :
    ∃ p : Poly K, Span p (scalar (n := n) 1) ∧ ¬ Can p (scalar (n := n) 1) 2 := by
  obtain ⟨p,h⟩ := realized
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨p, span m h, obstruct (by omega) h⟩

#print axioms traceGraph_of_realized

abbrev Subst (K : Type) (n : ℕ) := ℕ → Mat K n
def ev (x : Subst K n) (p : Poly K) : M K n := Matrix.of (eval x p)

/-- Substitution form of Špenko Proposition 2.1. Variable 0 is fresh for
    the central multiplier, which is multilinear and attains 1. -/
def TraceOps (K : Type) [Field K] (n : ℕ) : Prop :=
  ∃ (s : Poly K) (t : Poly K → Poly K) (c : Subst K n → K),
    (∀ x, ev x s = c x • (1 : M K n)) ∧
    (∀ x p, ev x (t p) = (c x * trace (ev x p)) • (1 : M K n)) ∧
    (∀ A : M K n, ∃ x, c x = 1 ∧ ev x (.var 0) = A)

omit [CharZero K] in
private lemma ev_mul (x : Subst K n) (p s : Poly K) :
    ev x (.mul p s) = ev x p * ev x s := by
  ext i j
  change sum (fun t => ev x p i t * ev x s t j) = _
  rw [Matrix.mul_apply, sum_eq_finset]

omit [CharZero K] in
private lemma ev_add (x : Subst K n) (p s : Poly K) :
    ev x (.add p s) = ev x p + ev x s := rfl

omit [CharZero K] in
private lemma ev_const (x : Subst K n) (k : K) :
    ev x (.const k) = k • (1 : M K n) := by
  ext i j
  change (if i = j then k else 0) = _
  simp [Matrix.one_apply]

omit [CharZero K] in
private lemma rescale (u : K) (A : M K n) :
    (u • (1 : M K n)) * ((u • (1 : M K n)) * ((u • (1 : M K n)) *
      (((u * q A) • (1 : M K n)) * (((u * q A) • (1 : M K n)) * A +
        ((u * r A) • (1 : M K n)))))) = graph (u • A) := by
  simp only [graph,q,r, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    trace_smul, smul_eq_mul, smul_add, smul_smul]
  congr 2 <;> ring

theorem realized_of_traceOps (hn : 3 ≤ n) (ops : TraceOps K n) :
    ∃ p : Poly K, Realized p n := by
  obtain ⟨s,t,c,hs,ht,hx⟩ := ops
  let Y := Poly.var (K := K) 0
  let Z := Poly.add (.mul s Y) (.mul (.const (-(n:K)⁻¹)) (t Y))
  let Q := t (.mul Z Z)
  let R := t (.mul (.mul Z Z) Z)
  let P := Poly.mul s (.mul s (.mul s (.mul Q (.add (.mul Q Z) R))))
  have hz (x : Subst K n) :
      ev x Z = c x • ev x Y + ((-(n:K)⁻¹) * (c x * trace (ev x Y))) • (1 : M K n) := by
    unfold Z
    rw [ev_add, ev_mul, ev_mul, hs, ht, ev_const, Matrix.smul_mul, one_mul,
      Matrix.smul_mul, one_mul, smul_smul]
  have hp (x : Subst K n) : ev x P = graph (c x • ev x Z) := by
    unfold P Q R
    rw [ev_mul,ev_mul,ev_mul,hs,ev_mul,ev_add,ev_mul,ht,ht, ev_mul x (.mul Z Z) Z, ev_mul x Z Z]
    exact rescale (c x) (ev x Z)
  refine ⟨P, fun B => ?_⟩
  constructor
  · rintro ⟨x,he⟩
    refine ⟨c x • ev x Z, ?_, (congrArg Matrix.of he).symm.trans (hp x)⟩
    have nz : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [trace_smul,hz,trace_add,trace_smul,trace_smul,trace_one,Fintype.card_fin]
    simp only [smul_eq_mul]
    rw [neg_mul, neg_mul, mul_right_comm ((n:K)⁻¹), inv_mul_cancel₀ nz, one_mul,
      add_neg_cancel, mul_zero]
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨x,hc,hy⟩ := hx A
    change ev x Y = A at hy
    refine ⟨x, ?_⟩
    apply Matrix.of.injective
    change ev x P = graph A
    rw [hp,hz,hc,hy,hA]
    simp

theorem traceGraph (ops : TraceOps K n) (hn : 3 ≤ n) :
    ∃ p : Poly K, Span p (scalar (n := n) 1) ∧ ¬ Can p (scalar (n := n) 1) 2 :=
  traceGraph_of_realized hn (realized_of_traceOps hn ops)

#print axioms traceGraph
end Width.Moments
