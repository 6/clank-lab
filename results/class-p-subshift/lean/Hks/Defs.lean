import Mathlib
import Reduction

/-! Vocabulary for the proof. -/

namespace HKS.Proof
open HKS

instance : Fintype X := ⟨{.z, .o, .u, .v, .d}, by intro c; cases c <;> decide⟩
instance : Fintype Y := ⟨{.i, .j, .a, .b}, by intro c; cases c <;> decide⟩

/-! ## Vocabulary -/

/-- `HKS.legal` for any alphabet. -/
def Legal {α : Type} (f : α → List α) (w : List α) : Prop :=
  ∃ n l, ∃ r t : List α, it f n l = r ++ w ++ t

/-- The word of length `n` read from position `c`. -/
def seg {α : Type} (x : ℤ → α) (c : ℤ) (n : ℕ) : List α :=
  (List.range n).map fun k : ℕ => x (c + k)

/-- `x` is a point of the two-sided subshift of `f`. -/
def Pt {α : Type} (f : α → List α) (x : ℤ → α) : Prop := ∀ c n, Legal f (seg x c n)

/-- `x` is tiled by the words `φ (y c)`, the tile of index `c` starting at `κ c`. -/
structure Img {α β : Type} (φ : α → List β) (y : ℤ → α) (x : ℤ → β) (κ : ℤ → ℤ) : Prop where
  step : ∀ c, κ (c + 1) = κ c + (φ (y c)).length
  read : ∀ c, seg x (κ c) (φ (y c)).length = φ (y c)

/-- Reflection symmetry. `σ` is twice the axis: even at a letter, odd at a gap. -/
def Sym {α : Type} (x : ℤ → α) (σ : ℤ) : Prop := ∀ c, x (σ - c) = x c

def Nonerasing (f : Rule) : Prop := ∀ l, f l ≠ []
def Keeps (f : Rule) : Prop := ∀ w, legal s w → legal s (w.flatMap f)
def Expands (f : Rule) : Prop := ∃ l, 1 < (f l).length

/-- Class P with the common palindrome `p` in front. -/
def Pre (f : Rule) (p : W) : Prop := pal p ∧ ∃ q : Rule, (∀ l, pal (q l)) ∧ ∀ l, f l = p ++ q l

/-- The word called `p_m` in the comments below. -/
def corr (f : Rule) (p : W) : ℕ → W
  | 0 => []
  | m + 1 => (corr f p m).flatMap f ++ p

noncomputable def rho : ℝ := (7 + √209) / 2
noncomputable def left : Y → ℝ | .i => 1 | .j => 1 | .a => 4 / rho | .b => 5 / rho
noncomputable def right : Y → ℝ
  | .i => 2 + 16 / rho
  | .j => rho - 5 - 20 / rho
  | .a => 10 * (2 + 16 / rho) / rho
  | .b => 8 * (rho - 5 - 20 / rho) / rho

noncomputable def weight (w : List Y) : ℝ := (w.map left).sum

/-- Uniform letter frequencies in the language of `s`. -/
def Freq (ν : X → ℝ) : Prop :=
  (∀ l, 0 < ν l) ∧ ∑ l, ν l = 1 ∧
    ∀ ε > 0, ∃ C : ℝ, ∀ w, legal s w → ∀ l,
      |(w.count l : ℝ) - ν l * w.length| ≤ ε * w.length + C

def Eigen (f : Rule) (ν : X → ℝ) (lam : ℝ) : Prop :=
  1 < lam ∧ ∀ c, ∑ l, ν l * ((f l).count c : ℝ) = lam * ν c

/-- One symmetric point `x = e(y)` that returns to itself, axis included, under every
    power of `f` divisible by `ell`. -/
structure Return (f : Rule) (p : W) (y : ℤ → Y) (x : ℤ → X) (κe : ℤ → ℤ)
    (σ τ : ℤ) (ell : ℕ) : Prop where
  point : Pt h y
  enc : Img e y x κe
  symY : Sym y σ
  axis : ∀ c, κe c + κe (σ + 1 - c) = τ + 1
  pos : 0 < ell
  back : ∀ m, ell ∣ m → ∃ κ, Img (it f m) x x κ ∧
    ∀ c, κ c + κ (τ + 1 - c) + (corr f p m).length = τ + 1

end HKS.Proof
