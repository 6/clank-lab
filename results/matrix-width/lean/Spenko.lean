import Trace
import Mathlib.Analysis.Complex.Basic

namespace Width.Moments.Spenko

open Matrix
variable {K : Type} [Field K] {n : ℕ}

/-- Replace each variable simultaneously by the indicated polynomial. -/
def subst (f : ℕ → Poly K) : Poly K → Poly K
  | .const a => .const a
  | .var j => f j
  | .add p q => .add (subst f p) (subst f q)
  | .mul p q => .mul (subst f p) (subst f q)

/-- Each variable appearing in the expression has index below the bound. -/
def VarsLt (d : ℕ) : Poly K → Prop
  | .const _ => True
  | .var j => j < d
  | .add p q | .mul p q => VarsLt d p ∧ VarsLt d q

theorem ev_subst (x : Subst K n) (f : ℕ → Poly K) (p : Poly K) :
    ev x (subst f p) = ev (fun j => eval x (f j)) p := by
  induction p with
  | const | var => rfl
  | add p q hp hq =>
    exact congrArg₂ (fun A B : M K n => A + B) hp hq
  | mul p q hp hq =>
    exact congrArg₂ (fun A B : M K n => Matrix.of (prod A B)) hp hq

theorem ev_congr {x y : Subst K n} {d : ℕ} {p : Poly K} (hp : VarsLt d p)
    (h : ∀ j < d, x j = y j) : ev x p = ev y p := by
  induction p with
  | const => rfl
  | var j => exact congrArg Matrix.of (h j hp)
  | add p q ihp ihq =>
    exact congrArg₂ (fun A B : M K n => A + B) (ihp hp.1) (ihq hp.2)
  | mul p q ihp ihq =>
    exact congrArg₂ (fun A B : M K n => Matrix.of (prod A B)) (ihp hp.1) (ihq hp.2)

/-- Move the variables of a polynomial past a prefix of length `d`. -/
def reserve (d : ℕ) : Poly K → Poly K :=
  subst fun j => .var (d + j)

theorem ev_reserve (d : ℕ) (p : Poly K) (x : Subst K n) :
    ev x (reserve d p) = ev (fun j => x (d + j)) p :=
  ev_subst x _ p

/-- Adjoin a prefix to a tuple of matrix inputs. -/
def splice (d : ℕ) (front x : Subst K n) : Subst K n :=
  fun j => if j < d then front j else x (j - d)

omit [Field K] in
theorem splice_of_lt {d j : ℕ} (front x : Subst K n) (hj : j < d) :
    splice d front x j = front j := by simp [splice, hj]

omit [Field K] in
@[simp] theorem splice_add (d j : ℕ) (front x : Subst K n) :
    splice d front x (d + j) = x j := by
  simp [splice]

@[simp] theorem ev_reserve_splice (d : ℕ) (p : Poly K) (front x : Subst K n) :
    ev (splice d front x) (reserve d p) = ev x p := by
  simp [ev_reserve]

theorem ev_var (x : Subst K n) (j : ℕ) : ev x (.var j) = Matrix.of (x j) := rfl

/-- Substitute `p` at the last variable of a trace numerator and shift the other variables. -/
def substLast (d t : ℕ) (p : Poly K) : Poly K → Poly K :=
  subst fun j => if j = t then p else .var (d + j)

theorem ev_substLast (d t : ℕ) (p u : Poly K) (x : Subst K n) :
    ev x (substLast d t p u) =
      ev (Function.update (fun j => x (d + j)) t (eval x p)) u := by
  rw [substLast, ev_subst]
  congr 1
  funext j
  rw [Function.update_apply]
  by_cases h : j = t <;> simp only [h, ite_true, ite_false, eval]

private theorem ev_mul (x : Subst K n) (p q : Poly K) :
    ev x (.mul p q) = ev x p * ev x q := by
  ext i j
  change sum (fun k => ev x p i k * ev x q k j) = _
  rw [Matrix.mul_apply, sum_eq_finset]

private theorem ev_const (x : Subst K n) (a : K) :
    ev x (.const a) = a • (1 : M K n) := by
  ext i j
  change (if i = j then a else 0) = _
  simp [Matrix.one_apply]

/-- The noncommutative monomial with the indicated variable order. -/
def word : List ℕ → Poly K
  | [] => .const 1
  | j :: w => .mul (.var j) (word w)

private theorem word_varsLt {d : ℕ} {w : List ℕ} (h : ∀ j ∈ w, j < d) :
    VarsLt d (word (K := K) w) := by
  induction w with
  | nil => trivial
  | cons j w ih =>
    exact ⟨h j (by simp), ih (fun k hk => h k (by simp [hk]))⟩

private theorem ev_word_update_of_notMem (x : Subst K n) (j : ℕ) (A : Mat K n)
    {w : List ℕ} (h : j ∉ w) : ev (Function.update x j A) (word w) = ev x (word w) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have hkj : k ≠ j := by
      intro e
      exact h (by simp [e])
    rw [word, ev_mul, ev_mul, ih (fun hj => h (List.mem_cons_of_mem _ hj))]
    simp only [ev_var, Function.update_of_ne hkj]

private theorem ev_word_scale (x : Subst K n) (j : ℕ) (a : K)
    {w : List ℕ} (hn : w.Nodup) (hj : j ∈ w) :
    ev (Function.update x j (a • x j)) (word w) = a • ev x (word w) := by
  induction w with
  | nil => exact (List.not_mem_nil hj).elim
  | cons k w ih =>
    obtain ⟨hk, hn⟩ := List.nodup_cons.mp hn
    rw [word, ev_mul, ev_mul]
    by_cases e : k = j
    · subst k
      rw [ev_word_update_of_notMem x j (a • x j) hk]
      rw [ev_var, ev_var, Function.update_self]
      exact Matrix.smul_mul a (Matrix.of (x j)) (ev x (word w))
    · have hw : j ∈ w := by simpa [Ne.symm e] using hj
      rw [ih hn hw]
      rw [ev_var, ev_var, Function.update_of_ne e, Matrix.mul_smul]

/-- A summand of a multilinear polynomial in all `d` variables. -/
structure MultilinearTerm (K : Type) (d : ℕ) where
  coefficient : K
  indices : List ℕ
  degree : indices.Perm (List.range d)

/-- Interpret a linear combination of words as an expression for `Width.eval`. -/
def multilinearPoly {d : ℕ} : List (MultilinearTerm K d) → Poly K
  | [] => .const 0
  | m :: ms => .add (.mul (.const m.coefficient) (word m.indices)) (multilinearPoly ms)

theorem multilinearPoly_varsLt {d : ℕ} (ms : List (MultilinearTerm K d)) :
    VarsLt d (multilinearPoly ms) := by
  induction ms with
  | nil => trivial
  | cons m ms ih =>
    exact ⟨⟨trivial, word_varsLt (fun j hj => List.mem_range.mp (m.degree.mem_iff.mp hj))⟩, ih⟩

theorem ev_multilinearPoly_scale {d j : ℕ} (hj : j < d)
    (ms : List (MultilinearTerm K d)) (x : Subst K n) (a : K) :
    ev (Function.update x j (a • x j)) (multilinearPoly ms) =
      a • ev x (multilinearPoly ms) := by
  induction ms with
  | nil => simp [multilinearPoly, ev_const]
  | cons m ms ih =>
    change ev _ (.mul (.const m.coefficient) (word m.indices)) + ev _ (multilinearPoly ms) =
      a • (ev x (.mul (.const m.coefficient) (word m.indices)) + ev x (multilinearPoly ms))
    rw [ih, smul_add, ev_mul, ev_mul,
      ev_word_scale x j a (m.degree.nodup_iff.mpr List.nodup_range)
        (m.degree.mem_iff.mpr (List.mem_range.mpr hj)),
      ev_const, ev_const, Matrix.mul_smul]

/-- Positive-degree multilinear forms have zero constant term. -/
theorem ev_multilinearPoly_zero {d : ℕ} (hd : 0 < d)
    (ms : List (MultilinearTerm K d)) : ev (0 : Subst K n) (multilinearPoly ms) = 0 := by
  have h := ev_multilinearPoly_scale hd ms (0 : Subst K n) 0
  simpa using h

/-- A central polynomial takes scalar values and is not a polynomial identity. -/
def IsCentral (p : Poly K) (n : ℕ) : Prop :=
  (∀ x : Subst K n, ∃ b : K, ev x p = b • (1 : M K n)) ∧
    ∃ x : Subst K n, ev x p ≠ 0

/-- A nonidentity multilinear central polynomial attains every scalar matrix. -/
theorem ev_multilinearPoly_surj {d : ℕ} (hd : 0 < d)
    {ms : List (MultilinearTerm K d)} (hs : IsCentral (multilinearPoly ms) n) (a : K) :
    ∃ x : Subst K n, ev x (multilinearPoly ms) = a • (1 : M K n) := by
  obtain ⟨x, hx⟩ := hs.2
  obtain ⟨b, hb⟩ := hs.1 x
  have hne : b ≠ 0 := by
    intro h
    exact hx (by simp [hb, h])
  refine ⟨Function.update x 0 ((a * b⁻¹) • x 0), ?_⟩
  rw [ev_multilinearPoly_scale hd, hb, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Scalar evaluations can be prescribed independently of any prefix of fresh variables. -/
theorem ev_reserve_multilinearPoly_surj {d : ℕ} (hd : 0 < d)
    {ms : List (MultilinearTerm K d)} (hs : IsCentral (multilinearPoly ms) n)
    (k : ℕ) (front : Subst K n) (a : K) :
    ∃ x : Subst K n, (∀ j < k, x j = front j) ∧
      ev x (reserve k (multilinearPoly ms)) = a • (1 : M K n) := by
  obtain ⟨x, hx⟩ := ev_multilinearPoly_surj hd hs a
  exact ⟨splice k front x, fun j hj => splice_of_lt front x hj,
    (ev_reserve_splice k _ front x).trans hx⟩

/-- The number of multilinear variables in Špenko's Proposition 2.1. -/
def arity (n : ℕ) : ℕ := 2 * n ^ 2

/-- Špenko, arXiv:1212.4600v2, Proposition 2.1 (p. 3). Over an algebraically
closed field F of characteristic zero, with t = 2n², there are a multilinear
central c₀ and central c₁,…,cₙ such that for every a,x₁,…,xₜ in Mₙ(F) and
1 ≤ i ≤ n, cᵢ(x₁,…,xₜ,a) = tr(aⁱ)c₀(x₁,…,xₜ). Central includes a nonzero
evaluation as well as scalar values. Here F = ℂ and n ≥ 2. Index i : Fin n
represents exponent i.val + 1 and the input a has variable index t. -/
structure Inputs (n : ℕ) : Prop where
  prop2_1 : 2 ≤ n →
    ∃ (ms : List (MultilinearTerm ℂ (arity n))) (numerator : Fin n → Poly ℂ),
      IsCentral (multilinearPoly ms) n ∧
      ∀ i : Fin n, VarsLt (arity n + 1) (numerator i) ∧ IsCentral (numerator i) n ∧
        ∀ x : Subst ℂ n,
          ev x (numerator i) =
            trace ((ev x (.var (arity n))) ^ (i.val + 1)) • ev x (multilinearPoly ms)

theorem traceOps (I : Inputs n) (hn : 3 ≤ n) : TraceOps ℂ n := by
  obtain ⟨ms, numerator, hs, hnum⟩ := I.prop2_1 (by omega)
  let i : Fin n := ⟨0, by omega⟩
  let s := reserve 1 (multilinearPoly ms)
  let t := fun p => substLast 1 (arity n) p (numerator i)
  let j : Fin n := ⟨0, by omega⟩
  let c := fun x : Subst ℂ n => ev x s j j
  have hc (x : Subst ℂ n) : ev x s = c x • (1 : M ℂ n) := by
    obtain ⟨a, ha⟩ := hs.1 (fun k => x (1 + k))
    have e : ev x s = a • (1 : M ℂ n) := (ev_reserve 1 _ x).trans ha
    have hca : c x = a := by
      change ev x s j j = _
      simp [e]
    rw [hca, e]
  refine ⟨s, t, c, hc, ?_, ?_⟩
  · intro x p
    let y : Subst ℂ n := fun k => x (1 + k)
    let z := Function.update y (arity n) (eval x p)
    have eqS : ev z (multilinearPoly ms) = ev x s := by
      rw [ev_reserve]
      apply ev_congr (multilinearPoly_varsLt ms)
      intro k hk
      exact Function.update_of_ne (Nat.ne_of_lt hk) _ _
    have eqA : ev z (.var (arity n)) = ev x p := by
      change Matrix.of (z (arity n)) = Matrix.of (eval x p)
      simp only [z, Function.update_self]
    change ev x (substLast 1 (arity n) p (numerator i)) = _
    rw [ev_substLast, (hnum i).2.2 z, eqA, eqS, hc]
    change trace (ev x p ^ 1) • (c x • (1 : M ℂ n)) = _
    rw [pow_one, smul_smul, mul_comm]
  · intro A
    have hd : 0 < arity n := by unfold arity; positivity
    obtain ⟨x, hx, e⟩ := ev_reserve_multilinearPoly_surj hd hs 1 (fun _ => A) 1
    have hcx : c x = 1 := by
      change ev x s j j = _
      simp [s, e]
    exact ⟨x, hcx, hx 0 (by decide)⟩

/-- A fresh central multiplier of zero constant term for a constant-free construction. -/
theorem exists_fresh_central (I : Inputs n) (hn : 2 ≤ n) (k : ℕ) :
    ∃ s : Poly ℂ, ev (0 : Subst ℂ 1) s = 0 ∧
      (∀ x : Subst ℂ n, ∃ b : ℂ, ev x s = b • (1 : M ℂ n)) ∧
      ∀ (front : Subst ℂ n) (a : ℂ), ∃ x : Subst ℂ n, (∀ j < k, x j = front j) ∧
        ev x s = a • (1 : M ℂ n) := by
  obtain ⟨ms, _, hs, _⟩ := I.prop2_1 hn
  have hd : 0 < arity n := by unfold arity; positivity
  refine ⟨reserve k (multilinearPoly ms), ?_, ?_, ?_⟩
  · rw [ev_reserve]
    exact ev_multilinearPoly_zero hd ms
  · intro x
    rw [ev_reserve]
    exact hs.1 _
  · exact fun front a => ev_reserve_multilinearPoly_surj hd hs k front a

theorem traceGraph (I : Inputs n) (hn : 3 ≤ n) :
    ∃ p : Poly ℂ, Span p (scalar (n := n) 1) ∧ ¬ Can p (scalar (n := n) 1) 2 :=
  Width.Moments.traceGraph (traceOps I hn) hn

#print axioms traceOps
#print axioms exists_fresh_central
#print axioms traceGraph

end Width.Moments.Spenko
