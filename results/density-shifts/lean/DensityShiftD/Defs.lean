import Mathlib

/-!
# Density shifts on `ℤ^d`: definitions
-/

namespace DensityShiftD

/-- A configuration on `ℤ^d` over the alphabet `Bool`. -/
abbrev Config (d : ℕ) := (Fin d → ℤ) → Bool

/-- The axis-parallel cube of side `n` with lowest cell `u`. -/
def cube {d : ℕ} (u : Fin d → ℤ) (n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (u i) (u i + n)

/-- The number of `true` cells of `x` in the cube of side `n` with lowest cell `u`. -/
def cubeCount {d : ℕ} (x : Config d) (u : Fin d → ℤ) (n : ℕ) : ℕ :=
  ((cube u n).filter (fun c => x c = true)).card

/-- The density shift `S_a` on `ℤ^d`: every cube of side `n ≥ 1` has at most `n ^ a` true
cells. -/
def densityShift (d : ℕ) (a : ℝ) : Set (Config d) :=
  {x | ∀ n : ℕ, 1 ≤ n → ∀ u : Fin d → ℤ, (cubeCount x u n : ℝ) ≤ (n : ℝ) ^ a}

/-- Sofic: the letter-to-letter image of a nearest-neighbour shift of finite type. The relation
`H i` constrains the pairs of cells that are neighbours in direction `i`. -/
def IsSofic {d : ℕ} (S : Set (Config d)) : Prop :=
  ∃ (B : Type) (_ : Finite B) (H : Fin d → B → B → Prop) (π : B → Bool),
    S = {x | ∃ y : (Fin d → ℤ) → B,
      (∀ (i : Fin d) (z : Fin d → ℤ), H i (y z) (y (z + Pi.single i 1))) ∧
      x = fun c => π (y c)}

/-- Sofic, general form: the image under a block code `Φ` with finite window `D` of the
subshift over a finite alphabet `A` that forbids a finite set of finite patterns. A pattern is
a finite shape with letters (the values off the shape are ignored). -/
def IsSoficGeneral {d : ℕ} (S : Set (Config d)) : Prop :=
  ∃ (A : Type) (_ : Finite A) (F : Set (Finset (Fin d → ℤ) × ((Fin d → ℤ) → A)))
    (_ : F.Finite) (D : Finset (Fin d → ℤ)) (Φ : (D → A) → Bool),
    S = {x | ∃ y : (Fin d → ℤ) → A,
      (∀ z : Fin d → ℤ, ∀ p ∈ F, ¬ ∀ e ∈ p.1, y (z + e) = p.2 e) ∧
      x = fun z => Φ (fun e => y (z + e.1))}

end DensityShiftD
