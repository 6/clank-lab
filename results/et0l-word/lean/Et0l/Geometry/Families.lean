import Et0l.Defs

/-!
# Families of words: the statement

Proposition B.1 of the paper, as one step that adds a family to finitely many earlier ones.
The families are numbered in the order in which they were chosen.
-/

namespace Et0l.Families

open Pointwise

/-- Cited input. Hrushovski's theorem as stated by Breuillard, Green and Tao, *The structure of
approximate groups*, Publ. Math. IHÉS 116 (2012), Theorem 11.1. -/
def DoublingInput : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] (K : ℝ), 1 ≤ K → ∀ A : ℕ → Set G,
    (∀ n, (A n).Finite) → Monotone A → (∀ g, ∃ n, g ∈ A n) →
    (∀ n, ((A n * A n).ncard : ℝ) ≤ K * (A n).ncard) → Group.IsVirtuallyNilpotent G

/-- The one sequence of sizes at which all families are built. -/
def scale : ℕ → ℕ
  | 0 => 10
  | i + 1 => 10 * ((scale i + 9) / 10) * (scale i + 1) - 1

/-- A family: finitely many steps and, for each `n`, a list of `n ^ P` words. The first `n`
letters of `w n k` form the word number `k` of size `n`. -/
structure Fam (G : Type) (P : ℕ) where
  a : ℕ
  st : Fin a → G
  w : (n : ℕ) → Fin (n ^ P) → ℕ → Fin a

variable {G : Type} [Group G] {A : Type} {P m : ℕ}

/-- The value of the prefix of size `i`. -/
def Fam.U (f : Fam G P) (n : ℕ) (k : Fin (n ^ P)) (i : ℕ) : G :=
  ((List.range i).map fun r => f.st (f.w n k r)).prod

/-- `g` is a term of size `s`: the value of a factor of size `s` of a listed word, or its
inverse. -/
def Fam.Term (f : Fam G P) (N : Set ℕ) (s : ℕ) (g : G) : Prop :=
  ∃ n ∈ N, ∃ k, ∃ i j, i ≤ j ∧ j ≤ n ∧ s = j - i ∧
    (g = (f.U n k i)⁻¹ * f.U n k j ∨ g = (f.U n k j)⁻¹ * f.U n k i)

/-- `g` is a product of terms of the listed families, in this order, with elements of length at
most `ρ` before, between and after them. The largest size is `s`. -/
def IsProd (φ : A → G) (F : Fin m → Fam G P) (N : Set ℕ) (ρ : ℕ) : List (Fin m) → ℕ → G → Prop
  | [], s, g => s = 0 ∧ wlen φ g ≤ ρ
  | c :: l, s, g => ∃ b t g' s₁ s₂, wlen φ b ≤ ρ ∧ (F c).Term N s₁ t ∧
      IsProd φ F N ρ l s₂ g' ∧ s = max s₁ s₂ ∧ g = b * t * g'

/-- One or two families, or three of which the latest stands first or last. -/
def Admits3 : List (Fin m) → Prop
  | [_] => True
  | [a, b] => a ≠ b
  | [a, b, c] => a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (b < a ∨ b < c)
  | _ => False

/-- Four families of which the two latest are adjacent in the cyclic order. -/
def Admits4 : List (Fin m) → Prop
  | [a, b, c, d] => [a, b, c, d].Nodup ∧ ¬ (max b d < min a c) ∧ ¬ (max a c < min b d)
  | _ => False

/-- The comparison properties (i), (ii), (iii) of Appendix B, with the count of terms that the
choice of the next family needs. The exponent `e` does not depend on `ρ`. -/
structure Good (φ : A → G) (F : Fin m → Fam G P) (N : Set ℕ) : Prop where
  count : ∃ D : ℕ, ∀ c, ∀ t : ℕ,
    {g | ∃ s ≤ t, (F c).Term N s g}.encard ≤ (D * (t + 1) ^ D : ℕ)
  long : ∃ e : ℕ, ∀ ρ, ∃ C : ℕ, ∀ l, Admits3 l → ∀ s g, IsProd φ F N ρ l s g →
    s ≤ C * (wlen φ g + 1) ^ e
  cyclic : ∀ ρ, ∃ C : ℕ, ∀ l, Admits4 l → ∀ s, IsProd φ F N ρ l s 1 → s ≤ C

/-- The steps allowed for a new family. Case A: the generators and `1`, in a group that is not
virtually nilpotent. Case B: at least two steps such that different sequences of steps of one
length have different values. -/
def Allowed (φ : A → G) {a : ℕ} (st : Fin a → G) : Prop :=
  (Set.range st = insert 1 (Set.range φ) ∧ ¬ Group.IsVirtuallyNilpotent G) ∨
  (2 ≤ a ∧ ∀ l l' : List (Fin a), l.length = l'.length → (l.map st).prod = (l'.map st).prod →
    l = l')

/-- Adding a family. The earlier families keep their words, and the scales are thinned out. -/
def StepStatement : Prop :=
  ∀ (G : Type) [Group G] (q : ℕ) (φ : Fin q → G), IsSymmGen φ →
    ∀ (P m : ℕ) (F : Fin m → Fam G P) (N : Set ℕ), N.Infinite → N ⊆ Set.range scale →
      Good φ F N → ∀ (a : ℕ) (st : Fin a → G), Allowed φ st →
    ∃ (w : (n : ℕ) → Fin (n ^ P) → ℕ → Fin a) (N' : Set ℕ), N'.Infinite ∧ N' ⊆ N ∧
      Good φ (Fin.snoc (α := fun _ => Fam G P) F ⟨a, st, w⟩ : Fin (m + 1) → Fam G P) N' ∧
      (∀ n ∈ N', Function.Injective fun k => Fam.U ⟨a, st, w⟩ n k n) ∧
      ∃ ω : ℕ → Fin a, ∀ r, ∃ n₀, ∀ n ∈ N', n₀ ≤ n → ∀ k, ∀ i < r, w n k i = ω i

/-- If both sequences have two members, the later one stands at the same place in both. -/
def SameSide : List (Fin m) → List (Fin m) → Prop
  | [a, b], [c, d] => (a < b ↔ c < d)
  | [_], [_, _] => True
  | [_, _], [_] => True
  | [_], [_] => True
  | _, _ => False

/-- (F3): only finitely many elements are products over two disjoint sequences of families. -/
def FiniteStatement : Prop :=
  ∀ (G : Type) [Group G] (q : ℕ) (φ : Fin q → G), IsSymmGen φ →
    ∀ (P m : ℕ) (F : Fin m → Fam G P) (N : Set ℕ), Good φ F N → ∀ l l' : List (Fin m),
      (l ++ l').Nodup → SameSide l l' → ∀ ρ,
      {g | ∃ s s', IsProd φ F N ρ l s g ∧ IsProd φ F N ρ l' s' g}.Finite

/-- What this piece has to prove. -/
def Goal : Prop := DoublingInput → StepStatement ∧ FiniteStatement

/-! Two checks of the definitions. -/

theorem IsProd.mono {φ : A → G} {F : Fin m → Fam G P} {N N' : Set ℕ} (h : N' ⊆ N) {ρ : ℕ} :
    ∀ {l : List (Fin m)} {s : ℕ} {g : G}, IsProd φ F N' ρ l s g → IsProd φ F N ρ l s g
  | [], _, _, hp => hp
  | _ :: _, _, _, ⟨b, t, g', s₁, s₂, h1, ⟨n, hn, h2⟩, h3, h4⟩ =>
      ⟨b, t, g', s₁, s₂, h1, ⟨n, h hn, h2⟩, IsProd.mono h h3, h4⟩

/-- Removing scales keeps the constants. -/
theorem Good.mono {φ : A → G} {F : Fin m → Fam G P} {N N' : Set ℕ} (h : N' ⊆ N)
    (hF : Good φ F N) : Good φ F N' where
  count := by
    obtain ⟨D, hD⟩ := hF.count
    refine ⟨D, fun c t => (Set.encard_le_encard ?_).trans (hD c t)⟩
    rintro g ⟨s, hs, n, hn, h'⟩
    exact ⟨s, hs, n, h hn, h'⟩
  long := by
    obtain ⟨e, he⟩ := hF.long
    refine ⟨e, fun ρ => ?_⟩
    obtain ⟨C, hC⟩ := he ρ
    exact ⟨C, fun l hl s g hp => hC l hl s g (hp.mono h)⟩
  cyclic := fun ρ => by
    obtain ⟨C, hC⟩ := hF.cyclic ρ
    exact ⟨C, fun l hl s hp => hC l hl s (hp.mono h)⟩

/-- The start: no family at all. -/
theorem good_nil (φ : A → G) (F : Fin 0 → Fam G P) (N : Set ℕ) : Good φ F N where
  count := ⟨0, fun c => c.elim0⟩
  long := ⟨0, fun _ => ⟨0, fun l hl => by
    cases l with
    | nil => exact hl.elim
    | cons c _ => exact c.elim0⟩⟩
  cyclic := fun _ => ⟨0, fun l hl => by
    cases l with
    | nil => exact hl.elim
    | cons c _ => exact c.elim0⟩

end Et0l.Families
