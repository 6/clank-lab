import Mathlib

/-!
# Density shifts on `ℤ²`: definitions and the final statement
-/

namespace DensityShift

/-- A configuration on `ℤ²` over the alphabet `Bool`. -/
abbrev Config := ℤ × ℤ → Bool

/-- The number of `true` cells of `x` in the `n × n` square with lower-left cell `(u,v)`. -/
def squareCount (x : Config) (u v : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Ico u (u + n) ×ˢ Finset.Ico v (v + n)).filter (fun c => x c = true)).card

/-- The density shift `S_a`: every `n × n` square, `n ≥ 1`, has at most `n ^ a` true cells. -/
def densityShift (a : ℝ) : Set Config :=
  {x | ∀ n : ℕ, 1 ≤ n → ∀ u v : ℤ, (squareCount x u v n : ℝ) ≤ (n : ℝ) ^ a}

/-- Sofic: the letter-to-letter image of a nearest-neighbour shift of finite type. -/
def IsSofic (S : Set Config) : Prop :=
  ∃ (B : Type) (_ : Finite B) (H V : B → B → Prop) (π : B → Bool),
    S = {x | ∃ y : ℤ × ℤ → B,
      (∀ i j : ℤ, H (y (i, j)) (y (i + 1, j))) ∧
      (∀ i j : ℤ, V (y (i, j)) (y (i, j + 1))) ∧ x = fun c => π (y c)}

/-- Sofic, general form: the image under a block code `Φ` with finite window `D` of the
subshift over a finite alphabet `A` that forbids a finite set of finite patterns. A pattern is
a finite shape with letters (the values off the shape are ignored). -/
def IsSoficGeneral (S : Set Config) : Prop :=
  ∃ (A : Type) (_ : Finite A) (F : Set (Finset (ℤ × ℤ) × (ℤ × ℤ → A))) (_ : F.Finite)
    (D : Finset (ℤ × ℤ)) (Φ : (D → A) → Bool),
    S = {x | ∃ y : ℤ × ℤ → A,
      (∀ z : ℤ × ℤ, ∀ p ∈ F, ¬ ∀ d ∈ p.1, y (z + d) = p.2 d) ∧
      x = fun z => Φ (fun d => y (z + d.1))}

end DensityShift
