import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Section 5: openness is symmetric, the count for one `w`

`Fr t v` are the free partners of `v` at time `t`; they only shrink. The leaves of `w` are `z i`, joined at times
`τ i`, in classes `cl i`. `σ t v k` is the share of the class `B k` that is free to `v` at time `t`. No game.
-/

namespace Symmetry

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V J R : Type*} [Fintype J] [Fintype R]

/-- The share of `B k` that is free to `v` at time `t`. -/
noncomputable def share (Fr : ℕ → V → Finset V) (B : J → Finset V) (t : ℕ) (v : V) (k : J) : ℝ :=
  (Fr t v ∩ B k).card / (B k).card

/-- What `v` loses in `B k` between the times `s` and `t`, as a share of `B k`. -/
noncomputable def loss (Fr : ℕ → V → Finset V) (B : J → Finset V) (s t : ℕ) (v : V) (k : J) : ℝ :=
  (((Fr s v \ Fr t v) ∩ B k).card : ℝ) / (B k).card

variable {Fr : ℕ → V → Finset V} {B : J → Finset V}

lemma share_anti (anti : ∀ v s t, s ≤ t → Fr t v ⊆ Fr s v) {s t : ℕ} (h : s ≤ t) (v : V) (k : J) :
    share Fr B t v k ≤ share Fr B s v k := by
  unfold share
  gcongr
  exact anti v s t h

lemma share_le_one (t : ℕ) (v : V) (k : J) : share Fr B t v k ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_right) (Nat.cast_nonneg _)

lemma share_nonneg (t : ℕ) (v : V) (k : J) : 0 ≤ share Fr B t v k := by unfold share; positivity

lemma loss_nonneg (s t : ℕ) (v : V) (k : J) : 0 ≤ loss Fr B s t v k := by unfold loss; positivity

lemma share_loss (s t : ℕ) (v : V) (k : J) : share Fr B s v k ≤ share Fr B t v k + loss Fr B s t v k := by
  unfold share loss
  rw [← add_div]
  gcongr
  have : Fr s v ∩ B k ⊆ (Fr t v ∩ B k) ∪ ((Fr s v \ Fr t v) ∩ B k) := fun x hx => by
    simp only [mem_inter, mem_union, mem_sdiff] at hx ⊢; tauto
  exact_mod_cast (card_le_card this).trans (card_union_le _ _)

/-- Fixed times `T ρ` and the densities `h ρ k l` of the pairs of classes then. A vertex of class `l` outside
`Bad ρ k` sees about its share `h ρ l k` of `B k` at time `T ρ`. -/
structure Grid (Fr : ℕ → V → Finset V) (B : J → Finset V) (T : R → ℕ) (h : R → J → J → ℝ) (Bad : R → J → Finset V)
    (γ : ℝ) : Prop where
  symm : ∀ ρ k l, h ρ k l = h ρ l k
  near : ∀ ρ k l, ∀ v ∈ B l, v ∉ Bad ρ k → |share Fr B (T ρ) v k - h ρ l k| ≤ γ

variable {T : R → ℕ} {h : R → J → J → ℝ} {Bad : R → J → Finset V} {γ : ℝ}

/-- One pair of leaves `y` (class `l`, joined at `t`) and `x` (class `k`, joined at `t' ≥ t`), and a time `T ρ`
before `t'`. The loss counts only if `T ρ < t`. -/
lemma pair (g : Grid Fr B T h Bad γ) (anti : ∀ v s t, s ≤ t → Fr t v ⊆ Fr s v) (ρ : R) {x y : V} {k l : J}
    {t t' : ℕ} (hx : x ∈ B k) (hy : y ∈ B l) (x1 : x ∉ Bad ρ l) (y1 : y ∉ Bad ρ k) (le : T ρ ≤ t') :
    share Fr B t' x l ≤ share Fr B t y k + 2 * γ + if T ρ < t then loss Fr B (T ρ) t y k else 0 := by
  have a := (abs_le.1 (g.near ρ l k x hx x1)).2
  have b := (abs_le.1 (g.near ρ k l y hy y1)).1
  have c := share_anti (B := B) anti le x l
  rw [g.symm ρ k l] at a
  split_ifs with lt
  · have := share_loss (Fr := Fr) (B := B) (T ρ) t y k
    linarith
  · have := share_anti (B := B) anti (not_lt.1 lt) y k
    linarith

/-- **(L5), the count.** `m` leaves of one `w`. `next j` is a grid time after the join of `j`, `prev j` one before it;
a later leaf `i` joined before `next j` has the same `prev`. `u` bounds the leaves in each bad set, `u'` those in
the set `Lose ρ` of vertices that lose much in the interval after `T ρ`; all others lose shares of total weight at
most `ν`, counted with the leaves. Then the later leaf sees at most what the earlier one sees, up to a small sum. -/
theorem symmetric (g : Grid Fr B T h Bad γ) (anti : ∀ v s t, s ≤ t → Fr t v ⊆ Fr s v) (γ0 : 0 ≤ γ) {m : ℕ}
    (z : Fin m → V) (cl : Fin m → J) (τ : Fin m → ℕ) (hz : ∀ i, z i ∈ B (cl i)) (mono : ∀ i j, j ≤ i → τ j ≤ τ i)
    (prev next : Fin m → R) (hprev : ∀ j, T (prev j) ≤ τ j) (hnext : ∀ j, τ j ≤ T (next j))
    (same : ∀ i j, j ≤ i → τ i < T (next j) → prev i = prev j)
    (u : R → J → ℝ) (hu : ∀ ρ k, ((univ.filter fun i => z i ∈ Bad ρ k).card : ℝ) ≤ u ρ k)
    (Lose : R → Finset V) {u' ν : ℝ} (hu' : ∀ ρ, ((univ.filter fun i => z i ∈ Lose ρ).card : ℝ) ≤ u')
    (hν : ∀ j, z j ∉ Lose (prev j) → ∑ i, loss Fr B (T (prev j)) (τ j) (z j) (cl i) ≤ ν) (ν0 : 0 ≤ ν) :
    ∑ j, ∑ i ∈ univ.filter (fun i => j ≤ i),
        max 0 (share Fr B (τ i) (z i) (cl j) - share Fr B (τ j) (z j) (cl i)) ≤
      2 * γ * m ^ 2 + m * ν + m * u' + 2 * ∑ ρ, ∑ k, ((univ.filter fun i => cl i = k).card : ℝ) * u ρ k := by
  -- the exceptions of a pair, over all grid times
  set b : Fin m → Fin m → ℝ := fun i j => ∑ ρ, if z i ∈ Bad ρ (cl j) then (1 : ℝ) else 0 with hb
  have b0 : ∀ i j, 0 ≤ b i j := fun i j => sum_nonneg fun ρ _ => by split_ifs <;> norm_num
  have b1 : ∀ i j ρ, z i ∈ Bad ρ (cl j) → 1 ≤ b i j := fun i j ρ hi => by
    have := single_le_sum (f := fun ρ => if z i ∈ Bad ρ (cl j) then (1 : ℝ) else 0)
      (fun ρ _ => by split_ifs <;> norm_num) (mem_univ ρ)
    beta_reduce at this
    rwa [ite_eq_left hi] at this
  set a : Fin m → Fin m → ℝ := fun i j => if prev i = prev j ∧ z j ∈ Lose (prev j) then 1 else 0 with ha
  have a0 : ∀ i j, 0 ≤ a i j := fun i j => by rw [ha]; dsimp only; split_ifs <;> norm_num
  set l : Fin m → Fin m → ℝ := fun i j =>
    if z j ∈ Lose (prev j) then 0 else loss Fr B (T (prev j)) (τ j) (z j) (cl i) with hl
  have l0 : ∀ i j, 0 ≤ l i j := fun i j => by
    rw [hl]; dsimp only; split_ifs; exacts [le_rfl, loss_nonneg _ _ _ _]
  have one : ∀ j i, j ≤ i → max 0 (share Fr B (τ i) (z i) (cl j) - share Fr B (τ j) (z j) (cl i)) ≤
      2 * γ + l i j + a i j + (b i j + b j i) := by
    intro j i ji
    have s1 := share_le_one (Fr := Fr) (B := B) (τ i) (z i) (cl j)
    have s0 := share_nonneg (Fr := Fr) (B := B) (τ j) (z j) (cl i)
    have p1 := b0 i j; have p2 := b0 j i; have p3 := a0 i j; have p4 := l0 i j
    refine max_le (by linarith) ?_
    by_cases le : T (next j) ≤ τ i
    · by_cases h1 : z i ∈ Bad (next j) (cl j)
      · have := b1 i j _ h1; linarith
      by_cases h2 : z j ∈ Bad (next j) (cl i)
      · have := b1 j i _ h2; linarith
      have := pair g anti (next j) (t := τ j) (hz i) (hz j) h1 h2 le
      rw [ite_eq_right (not_lt.2 (hnext j))] at this
      linarith
    · have eq := same i j ji (not_le.1 le)
      by_cases h1 : z i ∈ Bad (prev j) (cl j)
      · have := b1 i j _ h1; linarith
      by_cases h2 : z j ∈ Bad (prev j) (cl i)
      · have := b1 j i _ h2; linarith
      by_cases h3 : z j ∈ Lose (prev j)
      · have : a i j = 1 := by rw [ha]; exact ite_eq_left ⟨eq, h3⟩
        linarith
      have q := pair g anti (prev j) (t := τ j) (hz i) (hz j) h1 h2 ((hprev j).trans (mono i j ji))
      have e : l i j = loss Fr B (T (prev j)) (τ j) (z j) (cl i) := by rw [hl]; exact ite_eq_right h3
      have := loss_nonneg (Fr := Fr) (B := B) (T (prev j)) (τ j) (z j) (cl i)
      split_ifs at q <;> linarith
  have all : ∀ j i, 0 ≤ 2 * γ + l i j + a i j + (b i j + b j i) := fun j i => by
    have p1 := b0 i j; have p2 := b0 j i; have p3 := a0 i j; have p4 := l0 i j
    linarith
  have S1 : ∑ j, ∑ i ∈ univ.filter (fun i => j ≤ i),
      max 0 (share Fr B (τ i) (z i) (cl j) - share Fr B (τ j) (z j) (cl i)) ≤
      ∑ j, ∑ i, (2 * γ + l i j + a i j + (b i j + b j i)) :=
    sum_le_sum fun j _ => (sum_le_sum fun i hi => one j i (mem_filter.1 hi).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => all j i)
  refine S1.trans ?_
  -- the sums one by one
  have hbs : ∑ j, ∑ i, b i j ≤ ∑ ρ, ∑ k, ((univ.filter fun i => cl i = k).card : ℝ) * u ρ k := by
    have e : ∑ j, ∑ i, b i j = ∑ ρ, ∑ j, ((univ.filter fun i => z i ∈ Bad ρ (cl j)).card : ℝ) := by
      rw [hb]
      simp_rw [sum_comm (s := (univ : Finset (Fin m))) (t := (univ : Finset R))]
      refine sum_congr rfl fun ρ _ => sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [e]
    refine sum_le_sum fun ρ _ => ?_
    calc _ ≤ ∑ j, u ρ (cl j) := sum_le_sum fun j _ => hu ρ (cl j)
      _ = ∑ k, ∑ j ∈ univ.filter (fun j => cl j = k), u ρ (cl j) :=
          (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
      _ = _ := by
          refine sum_congr rfl fun k _ => ?_
          rw [sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
  have hbs' : ∑ j, ∑ i, b j i = ∑ j, ∑ i, b i j := sum_comm
  have hls : ∑ j, ∑ i, l i j ≤ m * ν := by
    refine (sum_le_sum fun j _ => (?_ : _ ≤ ν)).trans (by simp)
    by_cases h3 : z j ∈ Lose (prev j)
    · rw [hl]; simpa [h3] using ν0
    · rw [hl]; simpa [h3] using hν j h3
  have has : ∑ j, ∑ i, a i j ≤ m * u' := by
    rw [sum_comm]
    refine (sum_le_sum fun i _ => (?_ : _ ≤ u')).trans (by simp)
    refine le_trans ?_ (hu' (prev i))
    rw [ha, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card fun j hj => by
      obtain ⟨-, e, hL⟩ := mem_filter.1 hj
      exact mem_filter.2 ⟨mem_univ _, e ▸ hL⟩
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hbs']
  nlinarith

end Symmetry
