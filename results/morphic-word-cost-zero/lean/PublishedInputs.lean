import Substitutions
import ZigzagCover

namespace MorphicWordCost

open Filter
universe u

/-- Applying a possibly erasing morphism to an infinite word gives an infinite word
when its finite prefix images are unbounded in length and agree with that word. -/
def InfiniteImage {A B : Type u} (φ : A → List B) (y : InfiniteWord A)
    (x : InfiniteWord B) : Prop :=
  (∀ n, (block y 0 n).flatMap φ <+: block x 0 ((block y 0 n).flatMap φ).length) ∧
    ∀ l, ∃ n, l ≤ ((block y 0 n).flatMap φ).length

/-- Durand, *Cobham's theorem for substitutions*, JEMS 13 (2011), Theorem 5
(1)–(2), https://doi.org/10.4171/JEMS/294. See also Allouche–Shallit,
*Automatic Sequences*, Theorem 7.5.1 and Corollary 7.7.5, and
Cassaigne–Nicolas, *Factor complexity*, Theorem 4.6.1(i)–(ii). -/
axiom durand_theorem5 {A C : Type u} [Finite A] [Finite C]
    (σ : Substitution A) (a : A) (y : InfiniteWord A) (φ : A → List C)
    (x : InfiniteWord C) (hy : Generates σ a y) (hx : InfiniteImage φ y x) :
    ∃ (B : Type u) (_ : Finite B) (τ : Substitution B) (b : B) (z : InfiniteWord B)
      (ψ : B → C), Nonerasing τ ∧ Generates τ b z ∧ x = ψ ∘ z

def ThetaPower (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ d ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ C * (n : ℝ) ^ d

def MorphicOfGrowth {A : Type u} (x : InfiniteWord A) (d : ℕ) : Prop :=
  ∃ (B : Type u) (_ : Finite B) (σ : Substitution B) (a : B)
    (y : InfiniteWord B) (coding : B → A),
    Generates σ a y ∧ x = coding ∘ y ∧ ThetaPower (fun n => (tile σ n a).length) d

/-- Smith, *A characterization of morphic words with polynomial growth*, DMTCS 22:1
(2020), Theorem 3, https://arxiv.org/abs/1903.09905v4. Growth is for the iterates of
the seed in some morphic presentation. -/
axiom smith_theorem3 {A : Type u} [Finite A] (x : InfiniteWord A) (d : ℕ) :
    ZigzagOfDepth x d ↔ MorphicOfGrowth x d

def EventuallyExponential (f : ℕ → ℕ) : Prop :=
  ∃ q c : ℝ, 1 < q ∧ 0 < c ∧ ∀ᶠ n in atTop, c * q ^ n ≤ (f n : ℝ)

/-- Deviatov, *On Subword Complexity of Morphic Sequences*, CSR 2008, Lemma 1,
first assertion, https://doi.org/10.1007/978-3-540-79709-8_17. Its context is a
nonerasing morphism that generates a pure morphic sequence. The growth
estimates follow from Salomaa–Soittola, *Automata-Theoretic Aspects of Formal
Power Series*, Chapter III, §7, cited by Durand's Proposition 3. -/
axiom deviatov_lemma1_growth {A : Type u} [Finite A] (σ : Substitution A)
    (a b : A) (x : InfiniteWord A) (hσ : Nonerasing σ) (hx : Generates σ a x) :
    (∃ k : ℕ, 0 < k ∧ ThetaPower (fun n => (tile σ n b).length) (k - 1)) ∨
      EventuallyExponential (fun n => (tile σ n b).length)

theorem normalize_morphic {A : Type u} [Finite A] (x : InfiniteWord A) (hx : IsMorphic x) :
    ∃ (B : Type u) (_ : Finite B) (σ : Substitution B) (a : B) (y : InfiniteWord B)
      (coding : B → A), Nonerasing σ ∧ Generates σ a y ∧ x = coding ∘ y := by
  obtain ⟨B, _, σ, a, y, f, hy, rfl⟩ := hx
  have hmap (w : List B) : w.flatMap (fun b => [f b]) = w.map f := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [ih]
  have himage : InfiniteImage (fun b => [f b]) y (f ∘ y) := by
    constructor
    · intro n
      have hb : (block y 0 n).length = n := List.length_ofFn
      rw [hmap, List.length_map, hb, block_coding]
    · intro l
      exact ⟨l, by simp [hmap, block]⟩
  obtain ⟨C, _, τ, c, z, ψ, hτ, hz, hψ⟩ :=
    durand_theorem5 σ a y (fun b => [f b]) (f ∘ y) hy himage
  exact ⟨C, inferInstance, τ, c, z, ψ, hτ, hz, hψ⟩

end MorphicWordCost
