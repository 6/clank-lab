import Join

/- See Sharp.lean for Challenge.Published.sharp, which gives the uniform
bound and exactWidth 10 4 from the five published inputs. -/

namespace Challenge
open Width Width.Moments

abbrev MatrixN (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

-- Poly has scalar constants, variables indexed by ℕ, addition and ordered multiplication.
-- The assignments may differ from one summand to the next.
def represent {n : ℕ} (p : Poly ℂ) (T : MatrixN n) (r : ℕ) :=
  ∃ (A : Fin r → MatrixN n) (c : Fin r → ℂ),
    (∀ t, ∃ x : ℕ → MatrixN n, eval x p = A t) ∧
    ∀ i j, T i j = ∑ t, c t * A t i j

def bound (n h : ℕ) :=
  ∀ (p : Poly ℂ) (T : MatrixN n), (∃ r, represent p T r) → ∃ r, r ≤ h ∧ represent p T r

def exactWidth (n h : ℕ) := bound n h ∧ ¬ bound n (h-1)

private theorem bound_iff (n h : ℕ) : bound n h ↔ Upper ℂ n h := by
  simp only [bound, represent, Upper, Span, Can, Lin, InImage, sum_eq_finset]
  rfl

-- The square-central input, expressed on the image of one polynomial.
def test (n : ℕ) :=
  ∃ p : Poly ℂ,
    (∃ A : MatrixN n, InImage p A ∧ ¬ ∃ c : ℂ, A = c • (1 : MatrixN n)) ∧
    (∀ A : MatrixN n, InImage p A → ∃ c : ℂ, A * A = c • (1 : MatrixN n)) ∧
    (∃ A : MatrixN n, InImage p A ∧ A * A ≠ 0)

theorem test_iff (n : ℕ) : test n ↔ Binary ℂ n := by
  have sc (c : ℂ) : scalar (n:=n) c = Matrix.of.symm (c • (1 : MatrixN n)) := by
    funext i j
    by_cases h : i = j <;> simp [scalar, Width.diag, Matrix.smul_apply, h]
  simp only [test, Binary, Noncentral, prod_eq_mul, sc, zero_smul]
  rfl

theorem sharp (gen : ∀ n, 2 ≤ n → Generic ℂ n) (orb : ∀ n, 2 ≤ n → Orbit ℂ n)
    (ten : test 10) :
    (∀ n, 2 ≤ n → bound n 4) ∧ ¬ (∀ n, 2 ≤ n → bound n 3) := by
  simp only [bound_iff]
  exact uniform_direct gen orb ((test_iff 10).mp ten)

theorem sizes (n : ℕ) (hn : 2 ≤ n) (gen : Generic ℂ n) (orb : Orbit ℂ n)
    (sm : Small ℂ n) (ops : TraceOps ℂ n) :
    (n = 2 → exactWidth n 2) ∧
    (3 ≤ n → ¬ (8 ≤ n ∧ test n) → exactWidth n 3) ∧
    (8 ≤ n → test n → exactWidth n 4) := by
  simp only [exactWidth, bound_iff, test_iff]
  exact classification n hn gen orb sm ops

-- A single polynomial spans the full algebra but fails on a traceless target.
theorem obstruction (n : ℕ) (hn : 8 ≤ n) (gen : Generic ℂ n) (orb : Orbit ℂ n)
    (sq : test n) :
    ∃ (p : Poly ℂ) (T : MatrixN n), (∀ A : MatrixN n, ∃ r, represent p A r) ∧
      Matrix.trace T = 0 ∧ ¬ (∃ r, r ≤ 3 ∧ represent p T r) := by
  obtain ⟨p,T,sp,t,h⟩ := residual gen orb hn ((test_iff n).mp sq)
  refine ⟨p,Matrix.of T,?_,?_,?_⟩
  · simp only [represent]
    simp only [Span, Lin, InImage, sum_eq_finset] at sp
    exact sp
  · rw [tr, sum_eq_finset] at t
    exact t
  · intro bad
    simp only [Can, Lin, InImage, sum_eq_finset] at h
    obtain ⟨m,hm⟩ := h bad
    exact impossible_counts hn m hm

/-- info: 'Challenge.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms obstruction

/-- info: 'Challenge.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sharp

/-- info: 'Challenge.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sizes
end Challenge
