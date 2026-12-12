import Mathlib

/-!
# Rank sizes of two Bruhat intervals in universal Coxeter groups: statements

N. Reading, *The cd-index of Bruhat intervals* (Electron. J. Combin. 11 (2004), R74;
arXiv:math/0310121), Conjecture 7.3, proposes that the cd-index of a Bruhat interval `[u, v]` with
`ℓ(u) = k` and `ℓ(v) = d + k + 1` is coefficientwise at most the cd-index of a dual stacked
polytope of dimension `d` with `d + k + 1` facets. By Proposition 7.2 of the paper, the interval
`[C_k, C_{d+k+1}]` in the universal Coxeter group on `d + 1` generators, where `C_j` is the cyclic
word `s₁ s₂ ⋯ s_j` (indices modulo `d + 1`), is such a polytope.

This file states, for `d = 5` and `k = 4`:

* `ClaimInterval3`: in the universal Coxeter group on three generators, the interval
  `[s₁s₂s₀s₁, s₁s₂s₀s₁s₂s₀s₁s₂s₀s₁]` has 1, 7, 28, 51, 38, 10, 1 elements of lengths 4, …, 10;
* `ClaimInterval6`: in the universal Coxeter group on six generators, Reading's interval
  `[C₄, C₁₀] = [s₁s₂s₃s₄, s₁s₂s₃s₄s₅s₀s₁s₂s₃s₄]` has 1, 22, 55, 60, 35, 10, 1 elements of lengths
  4, …, 10;
* `ClaimBridge`: for a cd-polynomial of degree 5, the coefficient of `ccdc` is the coefficient of
  the ab-word `aaaba` minus the coefficient of `aaaab` in its expansion under `c = a + b`,
  `d = ab + ba`.

For an Eulerian poset of rank 6 with `fᵢ` elements of rank `i`, the ab-index has coefficient
`f₄ - 1` at `aaaba` and `f₅ - 1` at `aaaab`, so the coefficient of `ccdc` in its cd-index is
`f₄ - f₅`: 38 - 10 = 28 for the first interval and 35 - 10 = 25 for the second.
-/

namespace ReadingCd

/-- The Coxeter matrix of the universal Coxeter system on `n` generators: `m(i, j) = ∞` for
`i ≠ j`, which Mathlib encodes as `0`. -/
def M (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := Matrix.IsSymm.ext fun i j => by simp [eq_comm]
  diagonal := fun i => by simp
  off_diagonal := fun i j h => by simp [h]

/-- The universal Coxeter group on `n` generators, as the group presented by the Coxeter
relations (here only `sᵢ² = 1`). -/
abbrev W (n : ℕ) : Type := (M n).Group

/-- Its Coxeter system. -/
def cs (n : ℕ) : CoxeterSystem (M n) (W n) := (M n).toCoxeterSystem

/-- One step up in Bruhat order: `y = x t` for a reflection `t`, with `ℓ(x) < ℓ(y)`. -/
def BruhatStep (n : ℕ) (x y : W n) : Prop :=
  ∃ t : W n, (cs n).IsReflection t ∧ y = x * t ∧ (cs n).length x < (cs n).length y

/-- Bruhat order: the reflexive and transitive closure of `BruhatStep`. -/
def Bruhat (n : ℕ) (x y : W n) : Prop := Relation.ReflTransGen (BruhatStep n) x y

/-- The elements of length `r` in the Bruhat interval `[x, y]`. -/
def level (n : ℕ) (x y : W n) (r : ℕ) : Set (W n) :=
  {z | Bruhat n x z ∧ Bruhat n z y ∧ (cs n).length z = r}

/-- `s₁ s₂ s₀ s₁` in the group on three generators. -/
def u3 : W 3 := (cs 3).wordProd [1, 2, 0, 1]

/-- `s₁ s₂ s₀ s₁ s₂ s₀ s₁ s₂ s₀ s₁` in the group on three generators. -/
def v3 : W 3 := (cs 3).wordProd [1, 2, 0, 1, 2, 0, 1, 2, 0, 1]

/-- Reading's `C₄ = s₁ s₂ s₃ s₄` in the group on six generators. -/
def u6 : W 6 := (cs 6).wordProd [1, 2, 3, 4]

/-- Reading's `C₁₀ = s₁ s₂ s₃ s₄ s₅ s₀ s₁ s₂ s₃ s₄` in the group on six generators. -/
def v6 : W 6 := (cs 6).wordProd [1, 2, 3, 4, 5, 0, 1, 2, 3, 4]

/-- The interval `[u3, v3]` in the universal Coxeter group on three generators: `ℓ(u3) = 4`,
`ℓ(v3) = 10`, `u3 ≤ v3`, and the numbers of elements of lengths 4, …, 10 are
1, 7, 28, 51, 38, 10, 1. -/
def ClaimInterval3 : Prop :=
  (cs 3).length u3 = 4 ∧ (cs 3).length v3 = 10 ∧ Bruhat 3 u3 v3 ∧
  (level 3 u3 v3 4).encard = 1 ∧ (level 3 u3 v3 5).encard = 7 ∧
  (level 3 u3 v3 6).encard = 28 ∧ (level 3 u3 v3 7).encard = 51 ∧
  (level 3 u3 v3 8).encard = 38 ∧ (level 3 u3 v3 9).encard = 10 ∧
  (level 3 u3 v3 10).encard = 1

/-- Reading's interval `[C₄, C₁₀]` in the universal Coxeter group on six generators:
`ℓ(u6) = 4`, `ℓ(v6) = 10`, `u6 ≤ v6`, and the numbers of elements of lengths 4, …, 10 are
1, 22, 55, 60, 35, 10, 1. -/
def ClaimInterval6 : Prop :=
  (cs 6).length u6 = 4 ∧ (cs 6).length v6 = 10 ∧ Bruhat 6 u6 v6 ∧
  (level 6 u6 v6 4).encard = 1 ∧ (level 6 u6 v6 5).encard = 22 ∧
  (level 6 u6 v6 6).encard = 55 ∧ (level 6 u6 v6 7).encard = 60 ∧
  (level 6 u6 v6 8).encard = 35 ∧ (level 6 u6 v6 9).encard = 10 ∧
  (level 6 u6 v6 10).encard = 1

/-- The letters of ab-words. -/
inductive AB
  | a
  | b
  deriving DecidableEq

/-- The letters of cd-words. -/
inductive CD
  | c
  | d
  deriving DecidableEq

/-- The ab-words in the expansion of a cd-word under `c = a + b`, `d = ab + ba`, one list entry
per term. -/
def expand : List CD → List (List AB)
  | [] => [[]]
  | CD.c :: w => (expand w).flatMap fun x => [AB.a :: x, AB.b :: x]
  | CD.d :: w => (expand w).flatMap fun x => [AB.a :: AB.b :: x, AB.b :: AB.a :: x]

/-- The cd-words of degree `n`, where `c` has degree 1 and `d` has degree 2. -/
def cdWords : ℕ → List (List CD)
  | 0 => [[]]
  | 1 => [[CD.c]]
  | n + 2 => (cdWords (n + 1)).map (CD.c :: ·) ++ (cdWords n).map (CD.d :: ·)

/-- The coefficient of the ab-word `x` in the expansion of the cd-polynomial of degree `n` whose
coefficient at the cd-word `w` is `α w`. -/
def abCoeff (n : ℕ) (α : List CD → ℤ) (x : List AB) : ℤ :=
  ((cdWords n).map fun w => α w * ((expand w).count x : ℤ)).sum

/-- In degree 5, the coefficient of `ccdc` is the coefficient of `aaaba` minus the coefficient of
`aaaab`. -/
def ClaimBridge : Prop :=
  ∀ α : List CD → ℤ,
    α [CD.c, CD.c, CD.d, CD.c] =
      abCoeff 5 α [AB.a, AB.a, AB.a, AB.b, AB.a] - abCoeff 5 α [AB.a, AB.a, AB.a, AB.a, AB.b]

end ReadingCd
