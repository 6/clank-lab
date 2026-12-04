import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Data.List.OfFn

namespace MorphicWordCost

open scoped NNReal ENNReal

universe u

abbrev InfiniteWord (A : Type u) := ℕ → A
abbrev Substitution (A : Type u) := A → List A
abbrev Dictionary (A : Type u) := Set (List A)

def substitute {A : Type u} (σ : Substitution A) (w : List A) : List A :=
  w.flatMap σ

def tile {A : Type u} (σ : Substitution A) (n : ℕ) (a : A) : List A :=
  (substitute σ)^[n] [a]

def block {A : Type u} (x : InfiniteWord A) (start length : ℕ) : List A :=
  List.ofFn fun i : Fin length => x (start + i)

def Prolongable {A : Type u} (σ : Substitution A) (a : A) : Prop :=
  (∃ tail : List A, σ a = a :: tail) ∧
    ∀ length : ℕ, ∃ n, length ≤ (tile σ n a).length

def Generates {A : Type u} (σ : Substitution A) (a : A) (x : InfiniteWord A) : Prop :=
  Prolongable σ a ∧ ∀ n, block x 0 (tile σ n a).length = tile σ n a

def IsMorphic {A : Type u} (x : InfiniteWord A) : Prop :=
  ∃ (B : Type u) (_ : Finite B) (σ : Substitution B) (a : B)
    (y : InfiniteWord B) (coding : B → A), Generates σ a y ∧ x = coding ∘ y

def IsFactor {A : Type u} (x : InfiniteWord A) (w : List A) : Prop :=
  ∃ start, block x start w.length = w

noncomputable def lengthCount {A : Type u} (D : Dictionary A) (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → A // List.ofFn w ∈ D}

def HasGrowth {A : Type u} (D : Dictionary A) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (lengthCount D n : ℝ) ≤ C * (n : ℝ) ^ ε

def DictionaryCovers {A : Type u} (x : InfiniteWord A) (D : Dictionary A) (K : ℕ) : Prop :=
  ∀ w, IsFactor x w →
    ∃ pieces : List (List A), pieces.length = K ∧ (∀ p ∈ pieces, p ∈ D) ∧ pieces.flatten = w

/-- CFPZ Definition 3.1, with ∞ for the infimum of an empty set of admissible exponents. -/
noncomputable def cost {A : Type u} [Finite A] (x : InfiniteWord A) : ℝ≥0∞ :=
  sInf {r | ∃ ε : ℝ≥0, r = (ε : ℝ≥0∞) ∧
    ∃ (K : ℕ) (D : Dictionary A), 1 ≤ K ∧ DictionaryCovers x D K ∧ HasGrowth D (ε : ℝ)}

/-- The headline proposition. -/
def MorphicCostZero : Prop :=
  ∀ {A : Type u} [Finite A] (x : InfiniteWord A), IsMorphic x → cost x = 0

/-- The written proof supplies a common dictionary and piece bound for all exponents. -/
def HasSubpowerCover {A : Type u} (x : InfiniteWord A) : Prop :=
  ∃ (K : ℕ) (D : Dictionary A), 1 ≤ K ∧ [] ∈ D ∧ DictionaryCovers x D K ∧
    ∀ ε : ℝ, 0 < ε → HasGrowth D ε

def MorphicSubpowerCover : Prop :=
  ∀ {A : Type u} [Finite A] (x : InfiniteWord A), IsMorphic x → HasSubpowerCover x


theorem HasSubpowerCover.cost_eq_zero {A : Type u} [Finite A] {x : InfiniteWord A}
    (h : HasSubpowerCover x) : cost x = 0 := by
  obtain ⟨K, D, hK, _, hcover, hgrowth⟩ := h
  apply le_antisymm ?_ zero_le
  by_contra! hpos
  obtain ⟨ε, hε, hsmall⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hε)
  have hle : cost x ≤ (ε : ℝ≥0∞) := by
    apply sInf_le
    exact ⟨ε, rfl, K, D, hK, hcover, hgrowth ε hε'⟩
  exact (not_lt_of_ge hle) hsmall

theorem morphicCostZero_of_subpowerCover (h : MorphicSubpowerCover.{u}) :
    MorphicCostZero.{u} :=
  fun x hx => (h x hx).cost_eq_zero

theorem block_coding {A B : Type u} (f : B → A) (x : InfiniteWord B)
    (start n : ℕ) : block (f ∘ x) start n = (block x start n).map f := by
  simp [block, List.map_ofFn, Function.comp_def]

theorem lengthCount_map_le {A B : Type u} [Finite B] (f : B → A)
    (D : Dictionary B) (n : ℕ) :
    lengthCount (List.map f '' D) n ≤ lengthCount D n := by
  let encode (v : {v : Fin n → B // List.ofFn v ∈ D}) :
      {v : Fin n → A // List.ofFn v ∈ List.map f '' D} :=
    ⟨f ∘ v.val, List.ofFn v.val, v.property, List.map_ofFn⟩
  apply Nat.card_le_card_of_surjective encode
  intro y
  obtain ⟨w, hw, he⟩ := y.property
  have hlen : w.length = n := by simpa using congrArg List.length he
  let v : Fin n → B := fun i => w[i.val]'(by rw [hlen]; exact i.isLt)
  have hv : List.ofFn v = w := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi₁ hi₂
      simp [v]
  refine ⟨⟨v, hv ▸ hw⟩, Subtype.ext ?_⟩
  apply List.ofFn_injective
  change List.ofFn (f ∘ v) = List.ofFn y.val
  rw [← List.map_ofFn, hv, he]

theorem HasSubpowerCover.coding {A B : Type u} [Finite B] {x : InfiniteWord B}
    (h : HasSubpowerCover x) (f : B → A) : HasSubpowerCover (f ∘ x) := by
  obtain ⟨K, D, hK, hnil, hcover, hgrowth⟩ := h
  refine ⟨K, List.map f '' D, hK, ⟨[], hnil, rfl⟩, ?_, ?_⟩
  · rintro w ⟨start, hstart⟩
    let v := block x start w.length
    have hlen : v.length = w.length := List.length_ofFn
    have hv : IsFactor x v := ⟨start, by rw [hlen]⟩
    obtain ⟨pieces, hpieces, hall, hflat⟩ := hcover v hv
    refine ⟨pieces.map (List.map f), by simp [hpieces], ?_, ?_⟩
    · intro piece hp
      obtain ⟨p, hp', hmap⟩ := List.mem_map.mp hp
      exact ⟨p, hall p hp', hmap⟩
    · rw [← hstart, block_coding]
      change _ = v.map f
      rw [← hflat]
      exact List.map_flatten.symm
  · intro ε hε
    obtain ⟨C, hC, hbound⟩ := hgrowth ε hε
    refine ⟨C, hC, fun n hn => ?_⟩
    have hcard := lengthCount_map_le f D n
    exact le_trans (by exact_mod_cast hcard) (hbound n hn)


def Nonerasing {A : Type u} (σ : Substitution A) : Prop :=
  ∀ a, σ a ≠ []

def PolynomiallyBounded {A : Type u} (σ : Substitution A) (a : A) : Prop :=
  ∃ C d : ℕ, ∀ n, (tile σ n a).length ≤ C * (n + 1) ^ d

/-- Normalization and the two cover constructions, assembled in Morphic.lean. -/
structure Inputs : Prop where
  normalize : ∀ {A : Type u} [Finite A] (x : InfiniteWord A), IsMorphic x →
    ∃ (B : Type u) (_ : Finite B) (σ : Substitution B) (a : B) (y : InfiniteWord B)
      (coding : B → A), Nonerasing σ ∧ Generates σ a y ∧ x = coding ∘ y
  polynomialCover : ∀ {A : Type u} [Finite A] (σ : Substitution A) (a : A)
    (x : InfiniteWord A), Nonerasing σ → Generates σ a x →
      PolynomiallyBounded σ a → HasSubpowerCover x
  exponentialCover : ∀ {A : Type u} [Finite A] (σ : Substitution A) (a : A)
    (x : InfiniteWord A), Nonerasing σ → Generates σ a x →
      ¬ PolynomiallyBounded σ a → HasSubpowerCover x

theorem subpowerCover_of_inputs (inputs : Inputs.{u}) : MorphicSubpowerCover.{u} := by
  intro A _ x hx
  obtain ⟨B, _, σ, a, y, f, hnonerasing, hgen, rfl⟩ := inputs.normalize x hx
  by_cases hgrowth : PolynomiallyBounded σ a
  · exact (inputs.polynomialCover σ a y hnonerasing hgen hgrowth).coding f
  · exact (inputs.exponentialCover σ a y hnonerasing hgen hgrowth).coding f


theorem main_of_inputs (inputs : Inputs.{u}) : MorphicCostZero.{u} :=
  morphicCostZero_of_subpowerCover (subpowerCover_of_inputs inputs)

theorem block_infix_prefix {A : Type u} (x : InfiniteWord A) (s n m : ℕ)
    (h : s + n ≤ m) : block x s n <:+: block x 0 m := by
  let initial := block x 0 m
  have hl : initial.length = m := List.length_ofFn
  have he : block x s n = (initial.drop s).take n := by
    apply List.ext_getElem
    · simp [block, List.length_take, List.length_drop, hl, Nat.min_eq_left (by omega : n ≤ m - s)]
    · intro i hi₁ hi₂
      simp [initial, block, List.getElem_take, List.getElem_drop]
  rw [he]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem Generates.factor_in_tile {A : Type u} {σ : Substitution A} {a : A}
    {x : InfiniteWord A} (hgen : Generates σ a x) {w : List A} (hw : IsFactor x w) :
    ∃ n, w <:+: tile σ n a := by
  obtain ⟨s, hs⟩ := hw
  obtain ⟨n, hn⟩ := hgen.1.2 (s + w.length)
  exact ⟨n, by simpa only [hs, hgen.2 n] using block_infix_prefix x s w.length _ hn⟩

/-- A finite word is a concatenation of at most the given number of dictionary words. -/
def UsesPieces {A : Type u} (D : Dictionary A) (K : ℕ) (w : List A) : Prop :=
  ∃ pieces : List (List A), pieces.length ≤ K ∧ (∀ p ∈ pieces, p ∈ D) ∧ pieces.flatten = w

theorem UsesPieces.of_mem {A : Type u} {D : Dictionary A} {w : List A} (hw : w ∈ D) :
    UsesPieces D 1 w := ⟨[w], by simp, by simpa using hw, by simp⟩

theorem UsesPieces.mono {A : Type u} {D : Dictionary A} {i j : ℕ} {w : List A}
    (h : UsesPieces D i w) (hij : i ≤ j) : UsesPieces D j w := by
  obtain ⟨pieces, hpieces, hmem, hflat⟩ := h
  exact ⟨pieces, hpieces.trans hij, hmem, hflat⟩

theorem UsesPieces.append {A : Type u} {D : Dictionary A} {i j : ℕ} {v w : List A}
    (hv : UsesPieces D i v) (hw : UsesPieces D j w) : UsesPieces D (i + j) (v ++ w) := by
  obtain ⟨p, hp, hpm, hpf⟩ := hv
  obtain ⟨q, hq, hqm, hqf⟩ := hw
  refine ⟨p ++ q, by simpa using Nat.add_le_add hp hq, ?_, by simp [hpf, hqf]⟩
  intro d hd
  exact (List.mem_append.mp hd).elim (hpm d) (hqm d)

theorem UsesPieces.flatMap {A : Type u} {D : Dictionary A} {K : ℕ}
    {T : A → List A} {v : List A} (h : ∀ a ∈ v, UsesPieces D K (T a)) :
    UsesPieces D (v.length * K) (v.flatMap T) := by
  induction v with
  | nil => exact ⟨[], by simp, by simp, rfl⟩
  | cons a v ih =>
    simpa only [List.flatMap_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.add_comm (v.length * K) K] using
      (h a (by simp)).append (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem DictionaryCovers.of_usesPieces {A : Type u} {x : InfiniteWord A}
    {D : Dictionary A} {K : ℕ} (hnil : [] ∈ D)
    (h : ∀ w, IsFactor x w → UsesPieces D K w) : DictionaryCovers x D K := by
  intro w hw
  obtain ⟨pieces, hle, hmem, hflat⟩ := h w hw
  let padding : List (List A) := List.replicate (K - pieces.length) []
  refine ⟨pieces ++ padding, ?_, ?_, ?_⟩
  · simp only [padding, List.length_append, List.length_replicate]
    omega
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hmem p hp
    · have he : p = [] := List.eq_of_mem_replicate hp
      simpa [he] using hnil
  · have hp : padding.flatten = [] := by
      dsimp [padding]
      generalize K - pieces.length = k
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih]
    simp [hflat, hp]

end MorphicWordCost
