import ReadingCd

/-!
# Challenge: the three statements used in the paper

This file restates the three propositions of the paper. The Coxeter group, its Coxeter system,
reflections, length and `wordProd` come from Mathlib. Everything else is written out below: the
universal Coxeter matrix, the Bruhat order, the interval levels, and the ab-expansion of a
cd-polynomial. Each statement is proved by the corresponding theorem of the `ReadingCd` library.

The ab- and cd-letters are the library's two-letter alphabets
`inductive ReadingCd.AB | a | b` and `inductive ReadingCd.CD | c | d`.
-/

namespace Challenge

open ReadingCd (AB CD)

/-- The universal Coxeter matrix on `n` generators: `m(i, i) = 1` and `m(i, j) = ∞` for `i ≠ j`,
which Mathlib writes as `0`. -/
def M (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := Matrix.IsSymm.ext fun i j => by simp [eq_comm]
  diagonal := fun i => by simp
  off_diagonal := fun i j h => by simp [h]

/-- The universal Coxeter group on `n` generators and its Coxeter system (Mathlib). -/
abbrev W (n : ℕ) : Type := (M n).Group
def cs (n : ℕ) : CoxeterSystem (M n) (W n) := (M n).toCoxeterSystem

/-- Bruhat order: `x ≤ y` when `y` is reached from `x` by finitely many steps `z ↦ z t`, each with
`t` a reflection and the length increasing. -/
def Bruhat (n : ℕ) : W n → W n → Prop :=
  Relation.ReflTransGen fun x y =>
    ∃ t : W n, (cs n).IsReflection t ∧ y = x * t ∧ (cs n).length x < (cs n).length y

/-- The elements of length `r` in the Bruhat interval `[x, y]`. -/
def level (n : ℕ) (x y : W n) (r : ℕ) : Set (W n) :=
  {z | Bruhat n x z ∧ Bruhat n z y ∧ (cs n).length z = r}

/-- On three generators, with `u = s₁s₂s₀s₁` and `v = s₁s₂s₀s₁s₂s₀s₁s₂s₀s₁`: `ℓ(u) = 4`,
`ℓ(v) = 10`, `u ≤ v`, and `[u, v]` has 1, 7, 28, 51, 38, 10, 1 elements of lengths 4, …, 10. -/
theorem interval3 :
    let u := (cs 3).wordProd [1, 2, 0, 1]
    let v := (cs 3).wordProd [1, 2, 0, 1, 2, 0, 1, 2, 0, 1]
    (cs 3).length u = 4 ∧ (cs 3).length v = 10 ∧ Bruhat 3 u v ∧
    (level 3 u v 4).encard = 1 ∧ (level 3 u v 5).encard = 7 ∧
    (level 3 u v 6).encard = 28 ∧ (level 3 u v 7).encard = 51 ∧
    (level 3 u v 8).encard = 38 ∧ (level 3 u v 9).encard = 10 ∧
    (level 3 u v 10).encard = 1 :=
  ReadingCd.claimInterval3

/-- On six generators, Reading's interval `[C₄, C₁₀]` with `C₄ = s₁s₂s₃s₄` and
`C₁₀ = s₁s₂s₃s₄s₅s₀s₁s₂s₃s₄`: `ℓ(C₄) = 4`, `ℓ(C₁₀) = 10`, `C₄ ≤ C₁₀`, and the interval has
1, 22, 55, 60, 35, 10, 1 elements of lengths 4, …, 10. -/
theorem interval6 :
    let u := (cs 6).wordProd [1, 2, 3, 4]
    let v := (cs 6).wordProd [1, 2, 3, 4, 5, 0, 1, 2, 3, 4]
    (cs 6).length u = 4 ∧ (cs 6).length v = 10 ∧ Bruhat 6 u v ∧
    (level 6 u v 4).encard = 1 ∧ (level 6 u v 5).encard = 22 ∧
    (level 6 u v 6).encard = 55 ∧ (level 6 u v 7).encard = 60 ∧
    (level 6 u v 8).encard = 35 ∧ (level 6 u v 9).encard = 10 ∧
    (level 6 u v 10).encard = 1 :=
  ReadingCd.claimInterval6

/-- The ab-words of a cd-word under `c = a + b`, `d = ab + ba`, one list entry per term. -/
def expand : List CD → List (List AB)
  | [] => [[]]
  | .c :: w => (expand w).flatMap fun x => [.a :: x, .b :: x]
  | .d :: w => (expand w).flatMap fun x => [.a :: .b :: x, .b :: .a :: x]

/-- The cd-words of degree `n` (`c` of degree 1, `d` of degree 2). -/
def cdWords : ℕ → List (List CD)
  | 0 => [[]]
  | 1 => [[.c]]
  | n + 2 => (cdWords (n + 1)).map (.c :: ·) ++ (cdWords n).map (.d :: ·)

/-- The coefficient of the ab-word `x` in the expansion of `∑ α(w) w` over cd-words `w` of
degree `n`. -/
def abCoeff (n : ℕ) (α : List CD → ℤ) (x : List AB) : ℤ :=
  ((cdWords n).map fun w => α w * ((expand w).count x : ℤ)).sum

/-- The eight cd-words of degree five. -/
example : cdWords 5 = [[.c, .c, .c, .c, .c], [.c, .c, .c, .d], [.c, .c, .d, .c], [.c, .d, .c, .c],
    [.c, .d, .d], [.d, .c, .c, .c], [.d, .c, .d], [.d, .d, .c]] := rfl

/-- Unit test, written out: `aaaba` arises from `ccccc`, `cccd` and `ccdc`, and `aaaab` from
`ccccc` and `cccd`. -/
example (α : List CD → ℤ) :
    abCoeff 5 α [.a, .a, .a, .b, .a] =
      α [.c, .c, .c, .c, .c] + α [.c, .c, .c, .d] + α [.c, .c, .d, .c] ∧
    abCoeff 5 α [.a, .a, .a, .a, .b] = α [.c, .c, .c, .c, .c] + α [.c, .c, .c, .d] := by
  constructor
  · simp [abCoeff, cdWords, expand]; ring
  · simp [abCoeff, cdWords, expand]

/-- In every degree-five cd-polynomial `∑ α(w) w`, the coefficient of `ccdc` equals the
coefficient of `aaaba` minus the coefficient of `aaaab` in its ab-expansion. -/
theorem bridge (α : List CD → ℤ) :
    α [.c, .c, .d, .c] = abCoeff 5 α [.a, .a, .a, .b, .a] - abCoeff 5 α [.a, .a, .a, .a, .b] :=
  ReadingCd.claimBridge α

end Challenge

/-- info: 'Challenge.interval3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.interval3

/-- info: 'Challenge.interval6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.interval6

/-- info: 'Challenge.bridge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Challenge.bridge

/-- info: 'ReadingCd.claimInterval3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReadingCd.claimInterval3

/-- info: 'ReadingCd.claimInterval6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReadingCd.claimInterval6

/-- info: 'ReadingCd.claimBridge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReadingCd.claimBridge
