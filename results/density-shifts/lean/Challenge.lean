import DensityShiftD
import Steps

/-!
# Statement check

For `d ≥ 2` and real `a` with `d - 1 < a < d`, the density shift on `ℤ^d` is not sofic.
The two definitions of sofic and the counting rule are written out here with Mathlib's
notions only, so that they can be compared with the paper.
-/

namespace Challenge

/-- The cube with lowest cell `u` and side `n`. -/
def cube {d : ℕ} (u : Fin d → ℤ) (n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (u i) (u i + n)

/-- At most `n ^ a` marked cells in every cube of side `n ≥ 1`. -/
def S (d : ℕ) (a : ℝ) : Set ((Fin d → ℤ) → Bool) :=
  {x | ∀ n : ℕ, 1 ≤ n → ∀ u : Fin d → ℤ,
    (((cube u n).filter fun c => x c = true).card : ℝ) ≤ (n : ℝ) ^ a}

/-- The letter-to-letter image of a nearest-neighbor shift of finite type. -/
def Sofic {d : ℕ} (T : Set ((Fin d → ℤ) → Bool)) : Prop :=
  ∃ (B : Type) (_ : Finite B) (H : Fin d → B → B → Prop) (π : B → Bool),
    T = {x | ∃ y : (Fin d → ℤ) → B,
      (∀ (i : Fin d) (z : Fin d → ℤ), H i (y z) (y (z + Pi.single i 1))) ∧
      x = fun c => π (y c)}

/-- The image under a block code `Φ` with finite window `D` of the shift over a finite
alphabet `A` that forbids finitely many finite patterns. -/
def SoficGeneral {d : ℕ} (T : Set ((Fin d → ℤ) → Bool)) : Prop :=
  ∃ (A : Type) (_ : Finite A) (F : Set (Finset (Fin d → ℤ) × ((Fin d → ℤ) → A)))
    (_ : F.Finite) (D : Finset (Fin d → ℤ)) (Φ : (D → A) → Bool),
    T = {x | ∃ y : (Fin d → ℤ) → A,
      (∀ z : Fin d → ℤ, ∀ p ∈ F, ¬ ∀ e ∈ p.1, y (z + e) = p.2 e) ∧
      x = fun z => Φ (fun e => y (z + e.1))}

/-- The theorem of the paper. -/
theorem not_sofic (d : ℕ) (hd : 2 ≤ d) (a : ℝ) (h1 : (d : ℝ) - 1 < a) (h2 : a < d) :
    ¬ Sofic (S d a) :=
  DensityShiftD.densityShift_not_sofic d hd a h1 h2

/-- The same with arbitrary finite sets of forbidden patterns and arbitrary block codes. -/
theorem not_soficGeneral (d : ℕ) (hd : 2 ≤ d) (a : ℝ) (h1 : (d : ℝ) - 1 < a) (h2 : a < d) :
    ¬ SoficGeneral (S d a) :=
  DensityShiftD.densityShift_not_soficGeneral d hd a h1 h2

/-- `T` has `ι`-indexed disjointness tests across the cube `W` of side `w` with lowest cell
`(o, …, o)`: inside `W` the configuration `Z x y` does not depend on `y`, outside `W` it does not
depend on `x`, it lies in `T` when `y` is the complement of `x`, and it does not lie in `T` when
`x` and `y` have a common `1`. -/
def Tests {d : ℕ} (T : Set ((Fin d → ℤ) → Bool)) (w : ℕ) (ι : Type) : Prop :=
  ∃ (o : ℤ) (Z : (ι → Bool) → (ι → Bool) → (Fin d → ℤ) → Bool),
    (∀ x y y' c, (∀ i, o ≤ c i ∧ c i < o + w) → Z x y c = Z x y' c) ∧
    (∀ x x' y c, (¬ ∀ i, o ≤ c i ∧ c i < o + w) → Z x y c = Z x' y c) ∧
    (∀ x, Z x (fun i => !(x i)) ∈ T) ∧
    ∀ x y i, x i = true → y i = true → Z x y ∉ T

/-- The gluing lemma of the paper. -/
theorem gluing {d : ℕ} {T : Set ((Fin d → ℤ) → Bool)}
    (h : ∀ C : ℕ, ∃ (w : ℕ) (ι : Type) (_ : Fintype ι),
      C * w ^ (d - 1) < Fintype.card ι ∧ Tests T w ι) : ¬ SoficGeneral T := by
  refine Steps.gluing (T := T) fun C => ?_
  obtain ⟨w, ι, hι, hk, o, Z, h1, h2, h3, h4⟩ := h C
  exact ⟨w, ι, hι, hk, ⟨⟨o, Z, h1, h2, h3, h4⟩⟩⟩

/-- The construction lemma of the paper. -/
theorem tests (d : ℕ) (hd : 2 ≤ d) (a : ℝ) (h1 : (d : ℝ) - 1 < a) (h2 : a < d) (C : ℕ) :
    ∃ (w : ℕ) (ι : Type) (_ : Fintype ι),
      C * w ^ (d - 1) < Fintype.card ι ∧ Tests (S d a) w ι := by
  obtain ⟨w, ι, hι, hk, ⟨F⟩⟩ := Steps.tests d hd a h1 h2 C
  exact ⟨w, ι, hι, hk, F.o, F.Z, F.inside, F.outside, F.mem, F.not_mem⟩

/-- The planar case at the exponent `3 / 2`. -/
example : ¬ SoficGeneral (S 2 (3 / 2)) :=
  not_soficGeneral 2 le_rfl _ (by norm_num) (by norm_num)

/-! Small tests of the definitions. -/

-- A cube of side `0` is empty and a cube of side `1` is one cell.
example (u : Fin 2 → ℤ) : cube u 0 = ∅ := by
  ext z; simp [cube]
example (u : Fin 2 → ℤ) : (cube u 1).card = 1 := by
  simp [cube, Fintype.card_piFinset]
example (u : Fin 3 → ℤ) : (cube u 2).card = 8 := by
  simp [cube, Fintype.card_piFinset]

-- The unmarked configuration satisfies every bound.
example (d : ℕ) (a : ℝ) : (fun _ => false) ∈ S d a := by
  intro n _ u; simpa using Real.rpow_nonneg (Nat.cast_nonneg n) a

-- For `a ≥ d` the rule is vacuous and the shift is sofic.
example (d : ℕ) (a : ℝ) (h : (d : ℝ) ≤ a) : Sofic (S d a) :=
  DensityShiftD.densityShift_sofic_of_le d a h

/-- info: 'Challenge.not_sofic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_sofic
/-- info: 'Challenge.not_soficGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_soficGeneral
/-- info: 'Challenge.gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gluing
/-- info: 'Challenge.tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tests

end Challenge
