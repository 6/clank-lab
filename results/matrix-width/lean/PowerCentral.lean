import Challenge

namespace Challenge.PowerCentral
open Width

/-- A homogeneous expression of total degree d. A homogeneous free polynomial
has such a representative by adding its coefficient times word terms. -/
inductive Homogeneous : Poly ℂ → ℕ → Prop
  | const (a : ℂ) : Homogeneous (.const a) 0
  | var (i : ℕ) : Homogeneous (.var i) 1
  | add {p q d} : Homogeneous p d → Homogeneous q d → Homogeneous (.add p q) d
  | mul {p q d e} : Homogeneous p d → Homogeneous q e → Homogeneous (.mul p q) (d + e)

variable {n : ℕ} {p : Poly ℂ}

/-- KBMR Definition 1. A central polynomial is not a polynomial identity. -/
def Central (n : ℕ) (p : Poly ℂ) : Prop :=
  (∀ x : ℕ → Mat ℂ n, ∃ c : ℂ, Matrix.of (eval x p) = c • (1 : MatrixN n)) ∧
  ∃ x : ℕ → Mat ℂ n, Matrix.of (eval x p) ≠ 0

/-- KBMR Definition 2 at exponent two. Only exponent one is smaller. -/
def TwoCentral (n : ℕ) (p : Poly ℂ) : Prop :=
  Central n (.mul p p) ∧ ¬ Central n p

/-- Kanel-Belov, Malev and Rowen, arXiv:1310.1598v1, Proposition 1 (p. 4)
and Definitions 1–2 (p. 1). For each positive odd q (including 1), in each
size n = 2q or 4q there is a homogeneous polynomial p on Mₙ(F) whose least
positive central power is 2. Central means scalar at every evaluation and
nonzero at some evaluation. Here F = ℂ. The size-ten application uses q = 5. -/
def KBMR : Prop :=
  ∀ q n : ℕ, Odd q → n = 2 * q ∨ n = 4 * q →
    ∃ (p : Poly ℂ) (d : ℕ), Homogeneous p d ∧ TwoCentral n p

private theorem eval_square (x : ℕ → Mat ℂ n) :
    Matrix.of (eval x (.mul p p)) = Matrix.of (eval x p) * Matrix.of (eval x p) := by
  rw [eval, prod_eq_mul, Equiv.apply_symm_apply]

/-- Both directions check the nonidentity convention. In particular the
nonzero square comes from centrality of the square, without Generic. -/
theorem test_iff_twoCentral : test n ↔ ∃ p, TwoCentral n p := by
  constructor
  · rintro ⟨p, ⟨A, ⟨x, hx⟩, ha⟩, sq, B, ⟨y, hy⟩, hb⟩
    refine ⟨p, ⟨?_, y, ?_⟩, ?_⟩
    · intro z
      rw [eval_square]
      exact sq (Matrix.of (eval z p)) ⟨z, rfl⟩
    · rw [eval_square, hy]
      exact hb
    · intro cp
      apply ha
      rw [← show Matrix.of (eval x p) = A from hx]
      exact cp.1 x
  · rintro ⟨p, ⟨sq, y, hy⟩, minimal⟩
    rw [eval_square] at hy
    refine ⟨p, ?_, ?_, Matrix.of (eval y p), ⟨y, rfl⟩, hy⟩
    · by_contra h
      apply minimal
      refine ⟨?_, y, fun zero => hy (by rw [zero, zero_mul])⟩
      intro x
      by_contra hx
      exact h ⟨Matrix.of (eval x p), ⟨x, rfl⟩, hx⟩
    · rintro A ⟨x, hx⟩
      rw [← show Matrix.of (eval x p) = A from hx, ← eval_square]
      exact sq x

theorem odd_multiples (kbmr : KBMR) (q : ℕ) (hq : Odd q) :
    test (2 * q) ∧ test (4 * q) := by
  have instanceAt (n : ℕ) (h : n = 2 * q ∨ n = 4 * q) : test n := by
    obtain ⟨p, _, _, hp⟩ := kbmr q n hq h
    exact test_iff_twoCentral.mpr ⟨p, hp⟩
  exact ⟨instanceAt _ (.inl rfl), instanceAt _ (.inr rfl)⟩

theorem ten (kbmr : KBMR) : test 10 :=
  (odd_multiples kbmr 5 ⟨2, rfl⟩).1

/-- Sharp.lean discharges the Generic and Orbit hypotheses. -/
structure Inputs : Prop where
  kbmr : KBMR
  generic : ∀ n, 2 ≤ n → Generic ℂ n
  orbit : ∀ n, 2 ≤ n → Orbit ℂ n

theorem main_of_inputs (I : Inputs) :
    (∀ n, 2 ≤ n → bound n 4) ∧ ¬ (∀ n, 2 ≤ n → bound n 3) ∧ exactWidth 10 4 := by
  have t := ten I.kbmr
  obtain ⟨upper, lower⟩ := sharp I.generic I.orbit t
  refine ⟨upper, lower, upper 10 (by decide), ?_⟩
  obtain ⟨p, T, sp, _, bad⟩ :=
    obstruction 10 (by decide) (I.generic 10 (by decide)) (I.orbit 10 (by decide)) t
  exact fun short => bad (short p T (sp T))

/-- info: 'Challenge.PowerCentral.ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ten

/-- info: 'Challenge.PowerCentral.main_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms main_of_inputs
end Challenge.PowerCentral
