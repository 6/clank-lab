import Mathlib

/-! Definitions, and the proof that there is no linear bound from the steps in `Inputs`. -/

namespace IncPaths
open Finset

/-- `Inc A t lo v l`: the vertex sequence `v :: l` steps along `A`, and its successive
edge labels `t` are weakly increasing and all at least `lo`. -/
def Inc {V : Type} (A : V → V → Prop) (t : V → V → ℕ) : ℕ → V → List V → Prop
  | _, _, [] => True
  | lo, v, w :: l => A v w ∧ lo ≤ t v w ∧ Inc A t (t v w) w l

/-- Adjacency in the complete bipartite graph with sides `{false} × α`, `{true} × α`. -/
def Bip {α : Type} (v w : Bool × α) : Prop := v.1 ≠ w.1

/-- Adjacency for the complete graph (distinctness is supplied by `Nodup`). -/
def Any {V : Type} (_ _ : V) : Prop := True

/-- Simple weakly increasing paths of length `r` from `v` in the bipartite graph. -/
noncomputable def paths {α : Type} [Fintype α] (t : Bool × α → Bool × α → ℕ)
    (v : Bool × α) (r : ℕ) : Finset (List (Bool × α)) :=
  Set.Finite.toFinset (s := {l | l.length = r ∧ (v :: l).Nodup ∧ Inc Bip t 0 v l})
    ((List.finite_length_eq _ r).subset fun _ h => h.1)

/-- Exponent: the expected number of paths is at most `C(2^k,r) * exp (-psi k r)`. -/
noncomputable def psi (k r : ℕ) : ℝ :=
  (k + 1) * (r : ℝ) ^ 2 / (8 * 2 ^ k) - (5 / 8 - 1 / (2 * 2 ^ k)) * r

/-- A finite nonempty family of labellings of `K_{α,α}`, `|α| = 2^k`, satisfying the
first-moment bound from every start and for every length. -/
def Family (α : Type) [Fintype α] (k : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (t : Ω → Bool × α → Bool × α → ℕ),
    (∀ ω v w, t ω v w < 2 ^ k) ∧ (∀ ω v w, t ω v w = t ω w v) ∧
    ∀ v r, (∑ ω, ((paths (t ω) v r).card : ℝ)) ≤
      Fintype.card Ω * ((2 ^ k).choose r * Real.exp (-psi k r))

/-- Some labelling of `K_{α,α}` by `[0,2^k)` has no simple weakly increasing path longer
than `L`. -/
def BipBound (α : Type) (k L : ℕ) : Prop :=
  ∃ t : Bool × α → Bool × α → ℕ, (∀ v w, t v w < 2 ^ k) ∧ (∀ v w, t v w = t w v) ∧
    ∀ v l, (v :: l).Nodup → Inc Bip t 0 v l → l.length ≤ L

/-- The same for the complete graph on `α`. -/
def KBound (α : Type) (k L : ℕ) : Prop :=
  ∃ t : α → α → ℕ, (∀ v w, t v w < 2 ^ k) ∧ (∀ v w, t v w = t w v) ∧
    ∀ v l, (v :: l).Nodup → Inc Any t 0 v l → l.length ≤ L

/-- Vertex sets of size `2^k`. -/
@[reducible] def X : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool × X k

instance instFintypeX : ∀ k, Fintype (X k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => letI := instFintypeX k; inferInstanceAs (Fintype (Bool × X k))

theorem card_X : ∀ k, Fintype.card (X k) = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    have : Fintype.card (X (k + 1)) = Fintype.card (Bool × X k) := by congr
    rw [this, Fintype.card_prod, card_X k, Fintype.card_bool, pow_succ, mul_comm]

/-- The headline claim. -/
def Claim : Prop :=
  ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ f : Sym2 (Fin n) → ℕ, Function.Injective f →
    ∃ (u v : Fin n) (p : (SimpleGraph.completeGraph (Fin n)).Walk u v),
      p.IsPath ∧ (p.edges.map f).Pairwise (· < ·) ∧ c * n ≤ p.length

/-- The steps of the proof as named statements. `inputs` in `Main.lean` proves all of them. The main one is
`familyStep`. -/
structure Inputs : Prop where
  /-- Level 0: a single edge. -/
  familyBase : Family (X 0) 0
  /-- The main step, the induction on `k` in Lemma 2 of the paper. -/
  familyStep : ∀ (α : Type) [Fintype α] (k : ℕ), Fintype.card α = 2 ^ k →
    Family α k → Family (Bool × α) (k + 1)
  /-- First moment: expectation below 1 gives a labelling without long paths. -/
  firstMoment : ∀ (α : Type) [Fintype α] (k r : ℕ), Fintype.card α = 2 ^ k → Family α k →
    2 * 2 ^ k * ((2 ^ k).choose (r + 1) * Real.exp (-psi k (r + 1 : ℕ))) < 1 → BipBound α k r
  /-- `F(2m) ≤ F(m) + G(m)`. -/
  glue : ∀ (α : Type) (k L g : ℕ), KBound α k L → BipBound α k g →
    KBound (Bool × α) (k + 1) (L + g)
  /-- For fixed `δ` the expectation is below 1 for large `k`. -/
  numeric : ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k r : ℕ, k₀ ≤ k → δ * 2 ^ k ≤ r → r ≤ 2 ^ k →
    2 * 2 ^ k * (((2 ^ k).choose r : ℝ) * Real.exp (-psi k r)) < 1
  /-- From labels with ties to injective labels, and to `SimpleGraph.Walk`. -/
  transfer : ∀ (α : Type) [Fintype α] (k L n : ℕ), n ≤ Fintype.card α → KBound α k L →
    ∃ f : Sym2 (Fin n) → ℕ, Function.Injective f ∧
      ∀ (u v : Fin n) (p : (SimpleGraph.completeGraph (Fin n)).Walk u v),
        p.IsPath → (p.edges.map f).Pairwise (· < ·) → p.length ≤ L

theorem Inputs.family (I : Inputs) : ∀ k, Family (X k) k
  | 0 => I.familyBase
  | k + 1 => I.familyStep (X k) k (card_X k) (I.family k)

theorem Inputs.kbase : KBound (X 0) 0 0 :=
  ⟨fun _ _ => 0, by simp, by simp, fun v l h _ => by
    have := h.length_le_card
    simp at this; simp [this]⟩

/-- If the first moment is small at length `r+1`, or `r ≥ 2^k`, we get a bipartite bound. -/
theorem Inputs.bip (I : Inputs) (k r : ℕ)
    (h : r + 1 ≤ 2 ^ k → 2 * 2 ^ k * (((2 ^ k).choose (r + 1) : ℝ) *
      Real.exp (-psi k (r + 1 : ℕ))) < 1) : BipBound (X k) k r := by
  refine I.firstMoment (X k) k r (card_X k) (I.family k) ?_
  by_cases hr : r + 1 ≤ 2 ^ k
  · exact h hr
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem Inputs.ksum (I : Inputs) (g : ℕ → ℕ) (hg : ∀ k, BipBound (X k) k (g k)) :
    ∀ K, KBound (X K) K (∑ k ∈ range K, g k)
  | 0 => Inputs.kbase
  | K + 1 => by
    rw [sum_range_succ]; exact I.glue (X K) K _ _ (I.ksum g hg K) (hg K)

theorem main_of_inputs (I : Inputs) : Claim := by
  rintro ⟨c, hc, H⟩
  obtain ⟨k₀, hk₀⟩ := I.numeric (c / 4) (by positivity)
  let g : ℕ → ℕ := fun k => if k₀ ≤ k then ⌊c / 4 * 2 ^ k⌋₊ else 2 ^ k
  have hg : ∀ k, BipBound (X k) k (g k) := by
    intro k
    apply I.bip
    intro hr
    by_cases hk : k₀ ≤ k
    · refine hk₀ k _ hk ?_ hr
      simp only [g, hk, ite_true]
      push_cast
      exact (Nat.lt_floor_add_one _).le
    · simp [g, hk] at hr
  have hsum : ∀ K, ((∑ k ∈ range K, g k : ℕ) : ℝ) ≤ 2 ^ k₀ + c / 4 * 2 ^ K := by
    intro K
    have h1 : ∀ k, (g k : ℝ) ≤ (if k < k₀ then 2 ^ k else 0) + c / 4 * 2 ^ k := by
      intro k
      have : (0:ℝ) ≤ c / 4 * 2 ^ k := by positivity
      by_cases hk : k₀ ≤ k
      · simp only [g, hk, ite_true, not_lt.2 hk, ite_false, zero_add]
        exact Nat.floor_le this
      · simp only [g, hk, ite_false, not_le.1 hk, ite_true]
        push_cast; linarith
    have geo : ∀ N : ℕ, ∑ k ∈ range N, (2:ℝ) ^ k ≤ 2 ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, pow_succ]; linarith
    push_cast
    calc ∑ k ∈ range K, (g k : ℝ)
        ≤ ∑ k ∈ range K, ((if k < k₀ then (2:ℝ) ^ k else 0) + c / 4 * 2 ^ k) :=
          sum_le_sum fun k _ => h1 k
      _ = ∑ k ∈ (range K).filter (· < k₀), (2:ℝ) ^ k + c / 4 * ∑ k ∈ range K, (2:ℝ) ^ k := by
          rw [sum_add_distrib, sum_filter, mul_sum]
      _ ≤ ∑ k ∈ range k₀, (2:ℝ) ^ k + c / 4 * 2 ^ K := by
          gcongr
          · intro k hk; simp at hk ⊢; exact hk.2
          · exact geo K
      _ ≤ _ := by gcongr; exact geo k₀
  obtain ⟨K₁, hK₁⟩ := pow_unbounded_of_one_lt (2 ^ k₀ / (c / 4)) (one_lt_two (α := ℝ))
  let K := K₁ + 1
  have hK : (2:ℝ) ^ k₀ < c / 4 * 2 ^ K := by
    rw [div_lt_iff₀ (by positivity)] at hK₁
    have : (0:ℝ) < 2 ^ K₁ := by positivity
    simp only [K, pow_succ]; nlinarith
  obtain ⟨f, hf, hp⟩ := I.transfer (X K) K _ (2 ^ K) (card_X K).ge (I.ksum g hg K)
  obtain ⟨u, v, p, h1, h2, h3⟩ := H (2 ^ K) (by simp only [K, pow_succ]; have := Nat.one_le_two_pow (n := K₁); omega) f hf
  have h4 : (p.length : ℝ) ≤ _ := (Nat.cast_le.2 (hp u v p h1 h2)).trans (hsum K)
  push_cast at h3
  have : (0:ℝ) < 2 ^ K := by positivity
  nlinarith

end IncPaths
