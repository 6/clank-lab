import StarInput

/-!
# No dangerous star: assembling the bounds

What is owed by section 4 and the regular partition enters as hypotheses: `Classes`, few bad joins, and that
openness is symmetric for most `w`.
-/

namespace StarGame

open Finset
open SmallHeavy (Pos threats numThreats deg mem_threats Ends)
open StarTwins (rect starAt nbr mem_nbr)
open TestRule
open scoped Classical

set_option linter.unusedSectionVars false

variable {V S κ : Type} [Fintype V] [Fintype S] [Fintype κ] {p : Params V S} {N : ℕ} {St : ℕ → State V S}
  {u v : ℕ → V} {B : κ → Finset V} {inC : κ → Bool} {W F : Finset V} {w : V}

variable {η ε₁ B₀ c₀ a κ₁ κ₂ ν β σ θ' r₀ e₄ e₅ τ : ℝ}

/-- How many `w` can break one of the bounds (L2), (L2'), or have too many bad joins (`e₄`), or a large `asym` (`e₅`).
`m` classes. -/
noncomputable def exceptions (m B₀ c₀ κ₁ κ₂ e₄ e₅ q : ℝ) : ℝ :=
  m * (B₀ / (κ₂ * q ^ 2)) + 4 * B₀ / (c₀ * κ₁ * q ^ 2) + (e₄ + e₅)

/-- Some `w ∈ W` is good. -/
theorem exists_good (h : Run p N St u v) (Fm : Frame p.q η ε₁ B₀ c₀ a N St u v) (C : Classes B inC W F) (q0 : 0 < p.q)
    (hc : 0 < c₀) (κ0 : 0 < κ₁) (κ₂0 : 0 < κ₂) (hη : η ≤ 1) {stop Sq : ℝ}
    (inner : ∀ w ∈ W, (Sq - stop) * p.q ≤ ((nbr (St N).maker w ∩ F).card : ℝ))
    (few : ((W.filter fun w => β * p.q < ((badJoins St u v N B p.q ν w).card : ℝ)).card : ℝ) ≤ e₄)
    (few' : ((W.filter fun w => σ * (p.q : ℝ) ^ 2 < asym St u v N B w).card : ℝ) ≤ e₅)
    (many : exceptions (Fintype.card κ) B₀ c₀ κ₁ κ₂ e₄ e₅ p.q < W.card) :
    ∃ w ∈ W, Good p.q η c₀ κ₁ κ₂ ν β σ stop N St u v B F Sq w := by
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  by_contra hno
  push Not at hno
  set X₁ := univ.biUnion fun k => W.filter (Breaks p.q η (κ₂ * (p.q : ℝ) ^ 2) N St u v (B k)) with hX₁
  set X₂ := W.filter (Crowds p.q c₀ (κ₁ * p.q) N St (outside B)) with hX₂
  set X₃ := W.filter fun w => β * p.q < ((badJoins St u v N B p.q ν w).card : ℝ) with hX₃
  set X₄ := W.filter fun w => σ * (p.q : ℝ) ^ 2 < asym St u v N B w with hX₄
  have cover : W ⊆ X₁ ∪ (X₂ ∪ (X₃ ∪ X₄)) := by
    intro w hw
    by_contra hcon
    simp only [mem_union, not_or, hX₁, hX₂, hX₃, hX₄, mem_biUnion, mem_univ, true_and, mem_filter, hw,
      not_exists, not_lt] at hcon
    obtain ⟨a1, a2, a3, a4⟩ := hcon
    exact hno w hw ⟨a1, a2, a3, a4, inner w hw⟩
  set y := 4 * B₀ / (c₀ * κ₁ * (p.q : ℝ) ^ 2) with hy
  have b1 : ∀ k, ((W.filter (Breaks p.q η (κ₂ * (p.q : ℝ) ^ 2) N St u v (B k))).card : ℝ) ≤
      B₀ / (κ₂ * (p.q : ℝ) ^ 2) := fun k => by
    rw [le_div_iff₀ (by positivity)]; exact few_break h Fm hη _ W (B k) (C.outW k)
  have b2 : (X₂.card : ℝ) ≤ y := by
    have := few_crowd Fm (κ₁ * p.q) W (outside B)
    rw [← le_div_iff₀ (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    rw [hy]; field_simp
  have c1 : (X₁.card : ℝ) ≤ Fintype.card κ * (B₀ / (κ₂ * (p.q : ℝ) ^ 2)) := by
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_sum fun k _ => b1 k).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have tot : (W.card : ℝ) ≤ X₁.card + (X₂.card + (X₃.card + X₄.card)) := by
    have t1 := card_le_card cover
    have t2 := card_union_le X₁ (X₂ ∪ (X₃ ∪ X₄))
    have t3 := card_union_le X₂ (X₃ ∪ X₄)
    have t4 := card_union_le X₃ X₄
    exact_mod_cast (by omega)
  unfold exceptions at many
  rw [← hy] at many
  linarith

/-- **No dangerous star.** In a run with the frame of section 2 let `W` be a set of free partners `w` of `x` with
`T(x,w) ≥ (1 - θ')q`. Suppose that there are classes, that at most `e₄` vertices `w ∈ W` have more than `β q` bad joins, and
that openness is symmetric up to `σ` for all but `e₅` of them. If all errors are small against `τ ≤ a/200` and `W` is larger than the
number of exceptions, this is impossible. -/
theorem no_star (h : Run p N St u v) (Fm : Frame p.q η ε₁ B₀ c₀ a N St u v) (q0 : 0 < p.q) (hc : 0 < c₀)
    (κ0 : 0 < κ₁) (κ₂0 : 0 < κ₂) (ν0 : 0 ≤ ν) (η0 : 0 ≤ η)
    (hη : η ≤ 1) (r0 : 0 ≤ r₀) (hr : 2 * ε₁ ≤ r₀ ^ 2) (a0 : 0 < a)
    (ha : a * (p.q : ℝ) ^ 2 = (p.q : ℝ) ^ 2 - 2 * Fintype.card V) (τ0 : 0 ≤ τ) (hτ : 200 * τ ≤ a)
    {x : V} (star : ∀ w ∈ W, (1 - θ') * p.q ≤ numThreats (St N).toPos x w)
    (C : Classes B inC W (nbr (St N).free x))
    (few : ((W.filter fun w => β * p.q < ((badJoins St u v N B p.q ν w).card : ℝ)).card : ℝ) ≤ e₄)
    (few' : ((W.filter fun w => σ * (p.q : ℝ) ^ 2 < asym St u v N B w).card : ℝ) ≤ e₅)
    (many : exceptions (Fintype.card κ) B₀ c₀ κ₁ κ₂ e₄ e₅ p.q < W.card)
    {E : Assembly.Errors} (hE : E = errors (Fintype.card κ) η ε₁ c₀ κ₁ κ₂ ν β σ (θ' + r₀)
      ((outside B).card / (p.q : ℝ) ^ 2)) (s1 : E.stop ≤ τ) (s2 : η + E.row + (E.sym + E.rest + E.bad) ≤ τ)
    (s3 : ε₁ ≤ τ) (s4 : 2 * ν ≤ τ) (s5 : ∀ k, (p.q : ℝ) ≤ τ * (B k).card) : False := by
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  set F := nbr (St N).free x with hF
  set Sq := √(2 * F.card / (p.q : ℝ) ^ 2 + a) with hSq
  have hS : Sq ^ 2 * (p.q : ℝ) ^ 2 = 2 * F.card + a * (p.q : ℝ) ^ 2 := by
    rw [hSq, Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨w, hw, G⟩ := exists_good (stop := θ' + r₀) (Sq := Sq) h Fm C q0 hc κ0 κ₂0 hη
    (fun w hw => by have := inner_ge h Fm r0 hr hS (star w hw); rwa [sub_sub] at this) few few' many
  have a1 : a ≤ 1 := by
    have h1 : a * (p.q : ℝ) ^ 2 ≤ 1 * (p.q : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have key := facts h Fm C q0 hc κ0.le κ₂0.le ν0 hη ha (Real.sqrt_nonneg _) hS G
  rw [← hE] at key
  refine key.false a0 a1 τ0 hτ ⟨?_, s1, ?_, ?_, ?_, ?_, fun k => ?_⟩
  · rw [hE]; exact η0
  · rw [show E.η = η by rw [hE]; rfl]; exact s2
  · rw [show E.η = η by rw [hE]; rfl, show E.leaf = E.row by rw [hE]; rfl]; exact s2
  · rw [hE]; exact s3
  · rw [hE]; exact s4
  · change 1 / (p.q : ℝ) ≤ τ * ((B k).card / (p.q : ℝ) ^ 2)
    have h1 := div_le_div_of_nonneg_right (s5 k) (sq_nonneg (p.q : ℝ))
    calc 1 / (p.q : ℝ) = p.q / (p.q : ℝ) ^ 2 := by field_simp
      _ ≤ _ := h1
      _ = _ := by ring

end StarGame
