import IdentityExtension
import Challenge

namespace Width.Division

open Width

/-- `D` and `n × n` complex matrices satisfy the same complex polynomial identities. -/
def SamePI (D : Type) [DivisionRing D] [Algebra ℂ D] (n : ℕ) : Prop :=
  ∀ p, PI D p ↔ PI (Challenge.MatrixN n) p

/-- Shift every variable up by one, freeing variable 0. -/
def shift : Width.Poly ℂ → Width.Poly ℂ
  | .const a => .const a
  | .var i => .var (i + 1)
  | .add p q => .add (shift p) (shift q)
  | .mul p q => .mul (shift p) (shift q)

/-- The commutator `[p, x₀]` with a variable not occurring in `shift p`. -/
def comm (p : Width.Poly ℂ) : Width.Poly ℂ :=
  .add (.mul (shift p) (.var 0)) (.mul (.const (-1)) (.mul (.var 0) (shift p)))

/-- The square `p · p`. -/
def sq (p : Width.Poly ℂ) : Width.Poly ℂ := .mul p p

section Ring
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem ev_shift (x : ℕ → R) (p : Width.Poly ℂ) :
    ev x (shift p) = ev (fun i => x (i + 1)) p := by
  induction p with
  | const a => rfl
  | var i => rfl
  | add p q hp hq => simp only [shift, ev, hp, hq]
  | mul p q hp hq => simp only [shift, ev, hp, hq]

theorem ev_comm (x : ℕ → R) (p : Width.Poly ℂ) :
    ev x (comm p) = ev (fun i => x (i + 1)) p * x 0 - x 0 * ev (fun i => x (i + 1)) p := by
  simp only [comm, ev, ev_shift, map_neg, map_one, sub_eq_add_neg, neg_mul, one_mul]

omit [Algebra ℂ R] in
theorem center_iff (z : R) : z ∈ Set.center R ↔ ∀ y : R, y * z = z * y :=
  Semigroup.mem_center_iff

/-- `[p, x₀]` is an identity iff every value of `p` is central. -/
theorem PI_comm_iff (p : Width.Poly ℂ) :
    PI R (comm p) ↔ ∀ a : ℕ → R, ev a p ∈ Set.center R := by
  constructor
  · intro h a
    rw [center_iff]
    intro y
    have := h (fun i => Nat.casesOn i y a)
    rw [ev_comm] at this
    exact (sub_eq_zero.mp this).symm
  · intro h x
    rw [ev_comm, sub_eq_zero]
    exact ((center_iff _).mp (h _) (x 0)).symm

/-- The square-central condition on a ring, stated on the values of one polynomial. -/
def SqTest (R : Type) [Ring R] [Algebra ℂ R] : Prop :=
  ∃ p : Width.Poly ℂ, (∃ a : ℕ → R, ev a p ∉ Set.center R) ∧
    (∀ a : ℕ → R, ev a p ^ 2 ∈ Set.center R) ∧ (∃ a : ℕ → R, ev a p ^ 2 ≠ 0)

/-- `SqTest` is a statement about polynomial identities only. -/
theorem sqTest_iff_PI :
    SqTest R ↔ ∃ p : Width.Poly ℂ, ¬ PI R (comm p) ∧ PI R (comm (sq p)) ∧ ¬ PI R (sq p) := by
  have hsq : ∀ (a : ℕ → R) p, ev a (sq p) = ev a p ^ 2 := fun a p => by simp [sq, ev, pow_two]
  unfold SqTest
  apply exists_congr
  intro p
  rw [PI_comm_iff, PI_comm_iff]
  simp only [PI, hsq, not_forall]

end Ring

/-- Two rings with the same polynomial identities pass `SqTest` together. -/
theorem sqTest_congr {R S : Type} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (h : ∀ p, PI R p ↔ PI S p) : SqTest R ↔ SqTest S := by
  simp only [sqTest_iff_PI, h]

section Matrix
variable {n : ℕ}

theorem eval_eq_ev (x : ℕ → Challenge.MatrixN n) (p : Width.Poly ℂ) :
    (Width.eval x p : Challenge.MatrixN n) = @ev (Challenge.MatrixN n) _ _ x p := by
  induction p with
  | const a =>
    ext i j
    by_cases hij : i = j <;>
      simp [Width.eval, ev, Width.scalar, Width.diag, hij, Algebra.algebraMap_eq_smul_one,
        ]
  | var i => rfl
  | add p q hp hq =>
    change (fun i j => Width.eval x p i j + Width.eval x q i j : Challenge.MatrixN n) = _
    rw [ev, ← hp, ← hq]
    rfl
  | mul p q hp hq =>
    change Width.prod (Width.eval x p) (Width.eval x q) = _
    rw [Width.prod_eq_mul, ev, ← hp, ← hq]
    rfl

theorem scalar_iff (A : Challenge.MatrixN n) :
    (∃ c : ℂ, A = c • (1 : Challenge.MatrixN n)) ↔ A ∈ Set.center (Challenge.MatrixN n) := by
  rw [Matrix.center_eq_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by simp [Matrix.smul_one_eq_diagonal]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by simp [Matrix.smul_one_eq_diagonal]⟩

/-- `Challenge.test` is `SqTest` of the matrix algebra. -/
theorem test_iff_sqTest : Challenge.test n ↔ SqTest (Challenge.MatrixN n) := by
  simp only [Challenge.test, Width.InImage, SqTest]
  apply exists_congr
  intro p
  have im : ∀ P : Challenge.MatrixN n → Prop,
      (∃ A : Challenge.MatrixN n, (∃ x, Width.eval x p = A) ∧ P A) ↔ ∃ a, P (ev a p) := by
    intro P
    constructor
    · rintro ⟨A, ⟨x, rfl⟩, hA⟩; exact ⟨x, Eq.mp (congrArg P (eval_eq_ev x p)) hA⟩
    · rintro ⟨a, ha⟩; exact ⟨_, ⟨a, rfl⟩, Eq.mpr (congrArg P (eval_eq_ev a p)) ha⟩
  have im' : ∀ P : Challenge.MatrixN n → Prop,
      (∀ A : Challenge.MatrixN n, (∃ x, Width.eval x p = A) → P A) ↔ ∀ a, P (ev a p) := by
    intro P
    constructor
    · intro h a; exact Eq.mp (congrArg P (eval_eq_ev a p)) (h _ ⟨a, rfl⟩)
    · rintro h A ⟨x, rfl⟩; exact Eq.mpr (congrArg P (eval_eq_ev x p)) (h x)
  rw [im (fun A => ¬ ∃ c : ℂ, A = c • 1), im' (fun A => ∃ c : ℂ, A * A = c • 1),
    im (fun A => A * A ≠ 0)]
  simp only [scalar_iff, pow_two]

end Matrix

section Division
variable {D : Type} [DivisionRing D] [Algebra ℂ D]

/-- In a division ring the nonzero-square clause is automatic. -/
theorem sqTest_division_iff :
    SqTest D ↔ ∃ p : Width.Poly ℂ, (∃ a : ℕ → D, ev a p ∉ Set.center D) ∧
      ∀ a : ℕ → D, ev a p ^ 2 ∈ Set.center D := by
  constructor
  · rintro ⟨p, h1, h2, -⟩; exact ⟨p, h1, h2⟩
  · rintro ⟨p, ⟨a, ha⟩, h2⟩
    refine ⟨p, ⟨a, ha⟩, h2, a, pow_ne_zero 2 ?_⟩
    rintro h0
    exact ha (h0 ▸ Set.zero_mem_center)

/-- Main transfer: under equal identities, `Challenge.test n` is the existence of a
polynomial whose values in `D` are not all central but all square to central elements. -/
theorem test_iff_of_samePI {n : ℕ} (h : SamePI D n) :
    Challenge.test n ↔ ∃ p : Width.Poly ℂ, (∃ a : ℕ → D, ev a p ∉ Set.center D) ∧
      ∀ a : ℕ → D, ev a p ^ 2 ∈ Set.center D := by
  rw [test_iff_sqTest, ← sqTest_division_iff, sqTest_congr h]

/-- Consequence: under equal identities, `Challenge.test n` yields a noncentral element
of `D` with central square. -/
theorem element_of_test {n : ℕ} (h : SamePI D n) (t : Challenge.test n) :
    ∃ x : D, x ∉ Set.center D ∧ x ^ 2 ∈ Set.center D := by
  obtain ⟨p, ⟨a, ha⟩, h2⟩ := (test_iff_of_samePI h).mp t
  exact ⟨ev a p, ha, h2 a⟩

end Division

/-- info: 'Width.Division.test_iff_of_samePI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms test_iff_of_samePI

/-- info: 'Width.Division.element_of_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms element_of_test

end Width.Division
