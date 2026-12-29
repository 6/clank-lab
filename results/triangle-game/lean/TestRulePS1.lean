import TestRuleGame

/-!
# Lemma PS1 for the rule of `TestRuleDefs.lean`

The proof is that of `StarHot.lean`, for any play (`Plays`) in which Breaker closes all threats and makes at least `D`
direct claims at each end of Maker's pair that keeps a free partner with a high `T`.
-/

namespace TestRule

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open RuleR (Answer freeAfter freeAfter_adj oth ends_oth)
open StarTwins (Board Direct numThreats_mono numThreats_step vis vis_add vis_succ vis_mono vis_cut)
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V]

/-- `N` turns from the empty board, with the positions `S`. All threats are closed. If the end `x` of Maker's pair
keeps a free partner with `T ≥ l`, then at least `D` pairs of `x` with `T ≥ l - 1` before the turn are closed. -/
structure Plays (D N : ℕ) (S : ℕ → Pos V) (u v : ℕ → V) : Prop where
  start : S 0 = ⟨⊥, ⊤⟩
  turn : ∀ t < N, Answer (S t) (S (t + 1)) (u t) (v t)
  direct : ∀ t < N, ∀ {x w : V}, (x = u t ∨ x = v t) → (S (t + 1)).free.Adj x w → ∀ {l : ℕ},
    l ≤ numThreats (S (t + 1)) x w → ∃ X : Finset V, D ≤ X.card ∧
      ∀ y ∈ X, (S t).free.Adj x y ∧ ¬ (S (t + 1)).free.Adj x y ∧ l ≤ numThreats (S t) x y + 1

namespace Plays

variable {D N : ℕ} {S : ℕ → Pos V} {u v : ℕ → V}

lemma free_le (h : Plays D N S u v) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) : (S t).free ≤ (S s).free := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih => exact (h.turn t ht).free_le.trans (ih (by omega))

/-- `T_t(a, b)`. -/
noncomputable def T (S : ℕ → Pos V) (t : ℕ) (a b : V) : ℕ := numThreats (S t) a b

lemma T_succ (h : Plays D N S u v) {t : ℕ} (ht : t < N) (a b : V) : T S (t + 1) a b ≤ T S t a b +
    ((if a = u t ∨ a = v t then 1 else 0) + if b = u t ∨ b = v t then 1 else 0) := by
  have h1 := numThreats_step (P := S t) (u := u t) (v := v t) (a := a) (b := b)
    (h.free_le (Nat.le_succ t) ht)
  rwa [← (h.turn t ht).maker_eq] at h1

lemma T_le (h : Plays D N S u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (x y : V) :
    T S b x y ≤ T S a x y + (vis u v x a b + vis u v y a b) := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    have := ih (by omega)
    have := h.T_succ hb x y
    rw [vis_succ u v x hab, vis_succ u v y hab]
    omega

/-- From the last time with `T(x, y) < l` on, `x` and `y` have as many turns as `T` has risen. -/
lemma rise (h : Plays D N S u v) {a b l m : ℕ} (hab : a ≤ b) (hb : b ≤ N) {x y : V} (hf : (S b).free.Adj x y) (h1 : T S a x y < l)
    (h2 : l + m ≤ T S b x y) : ∃ c, a ≤ c ∧ c ≤ b ∧ (∀ t, c ≤ t → t ≤ b → l ≤ T S t x y) ∧
      m ≤ vis u v x c b + vis u v y c b := by
  set r := Nat.findGreatest (fun t => T S t x y < l) b with hr
  have h3 : T S r x y < l := Nat.findGreatest_spec (P := fun t => T S t x y < l) hab h1
  have h4 : a ≤ r := Nat.le_findGreatest hab h1
  have h5 : r ≤ b := Nat.findGreatest_le b
  have h6 : r ≠ b := fun a => by rw [a] at h3; omega
  have h7 : ∀ t, r + 1 ≤ t → t ≤ b → l ≤ T S t x y := fun t h8 h9 => by
    by_contra hc
    exact Nat.findGreatest_is_greatest (P := fun t => T S t x y < l) (n := b) (by omega) h9 (not_le.1 hc)
  refine ⟨r + 1, by omega, by omega, h7, ?_⟩
  have h8 := h.T_succ (show r < N by omega) x y
  have h9 := h.T_le (show r + 1 ≤ b by omega) hb x y
  have h10 : ((if x = u r ∨ x = v r then 1 else 0) + if y = u r ∨ y = v r then 1 else 0) ≤ 1 := by
    have hxy : ¬ ((x = u r ∨ x = v r) ∧ (y = u r ∨ y = v r)) := by
      have e1 := h.free_le (show r + 1 ≤ b by omega) hb hf
      have e2 := (h.turn r (by omega)).free_le e1
      have e3 := (freeAfter_adj ((h.turn r (by omega)).le e1)).2.1
      rintro ⟨hx | hx, hy | hy⟩
      · exact e1.ne (hx.trans hy.symm)
      · exact e3 (.inl ⟨hx, hy⟩)
      · exact e3 (.inr ⟨hx, hy⟩)
      · exact e1.ne (hx.trans hy.symm)
    split_ifs <;> first | omega | tauto
  omega

/-- `x` is hot on `[a, b]`: it has at least `2 g` turns there, and a partner with `T ≥ l` all the time. -/
def Hot (S : ℕ → Pos V) (u v : ℕ → V) (g : ℕ) (x : V) (l a b : ℕ) : Prop :=
  2 * g ≤ vis u v x a b ∧ ∃ w, (S b).free.Adj x w ∧ ∀ t, a ≤ t → t ≤ b → l ≤ T S t x w

/-- A star: a time `t ≤ N` and a vertex `x` with at least `m` free partners with `T ≥ l`. -/
def Star (S : ℕ → Pos V) (N m l : ℕ) : Prop :=
  ∃ t ≤ N, ∃ x, m ≤ ((univ : Finset V).filter fun w => (S t).free.Adj x w ∧ l ≤ T S t x w).card

/-- The sum over all vertices of their turns is twice the number of turns. -/
lemma sum_vis (u v : ℕ → V) (X : Finset V) (a b : ℕ) : ∑ x ∈ X, vis u v x a b ≤ 2 * (b - a) := by
  have h1 : ∑ x ∈ X, vis u v x a b = ∑ t ∈ Ico a b, (X.filter fun x => x = u t ∨ x = v t).card := by
    unfold vis
    simp only [card_filter]
    exact sum_comm
  rw [h1]
  refine (sum_le_card_nsmul _ _ 2 fun t _ => ?_).trans_eq (by rw [Nat.card_Ico, smul_eq_mul, Nat.mul_comm])
  refine (card_le_card (t := {u t, v t}) fun x hx => ?_).trans card_le_two
  simpa using (mem_filter.1 hx).2

/-- **One halving.** -/
lemma descend (h : Plays D N S u v) {g : ℕ}
    {x : V} {l a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (hx : Hot S u v g x (l + (3 * g + 1)) a b) :
    Star S N ((g * D + 1) / 2) l ∨ ∃ y a' b', a' ≤ b' ∧ b' ≤ N ∧ 2 * (b' - a') ≤ b - a ∧
      g * (g * D) ≤ b - a ∧ Hot S u v g y l a' b' := by
  obtain ⟨h1, w, hw, h2⟩ := hx
  -- a short part with exactly `g` turns
  obtain ⟨a₁, b₁, h3, h4, h5, h6, h7⟩ : ∃ a₁ b₁, a ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ ≤ b ∧ 2 * (b₁ - a₁) ≤ b - a ∧
      vis u v x a₁ b₁ = g := by
    obtain ⟨c, c1, c2, c3⟩ := vis_cut u v x hab (show g ≤ vis u v x a b by omega)
    by_cases hc : 2 * (c - a) ≤ b - a
    · exact ⟨a, c, le_rfl, c1, c2, hc, c3⟩
    · have := vis_add u v x c1 c2
      obtain ⟨d, d1, d2, d3⟩ := vis_cut u v x c2 (show g ≤ vis u v x c b by omega)
      exact ⟨c, d, c1, d1, d2, by omega, d3⟩
  -- the direct claims in it
  have h8 : ∀ t ∈ (Ico a₁ b₁).filter (fun t => x = u t ∨ x = v t), ∃ X : Finset V, D ≤ X.card ∧
      ∀ y ∈ X, (S t).free.Adj x y ∧ ¬ (S (t + 1)).free.Adj x y ∧ l + 3 * g ≤ T S t x y := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    rw [mem_Ico] at ht1
    obtain ⟨X, e1, e2⟩ := h.direct t (show t < N by omega) ht2
      (h.free_le (show t + 1 ≤ b by omega) hb hw) (h2 (t + 1) (by omega) (by omega))
    exact ⟨X, e1, fun y hy => ⟨(e2 y hy).1, (e2 y hy).2.1, by have := (e2 y hy).2.2; unfold T; omega⟩⟩
  choose! X hX1 hX2 using h8
  set J := (Ico a₁ b₁).filter (fun t => x = u t ∨ x = v t) with hJ
  have hJN : ∀ t ∈ J, a₁ ≤ t ∧ t < b₁ := fun t ht => mem_Ico.1 (mem_filter.1 ht).1
  have h9 : (J.biUnion X).card = ∑ t ∈ J, (X t).card := by
    have key : ∀ t ∈ J, ∀ r ∈ J, t < r → Disjoint (X t) (X r) := by
      intro t ht r hr htr
      refine disjoint_left.2 fun y hy hy' => (hX2 t ht y hy).2.1 ?_
      exact h.free_le (show t + 1 ≤ r by omega) (by have := hJN r hr; omega) (hX2 r hr y hy').1
    refine card_biUnion fun t ht r hr htr => ?_
    rcases Nat.lt_or_gt_of_ne htr with a | a
    · exact key t ht r hr a
    · exact (key r hr t ht a).symm
  have h10 : g * D ≤ (J.biUnion X).card := by
    rw [h9, ← h7]
    exact card_nsmul_le_sum J _ D hX1
  set X₁ := (J.biUnion X).filter fun y => l ≤ T S a₁ x y
  set X₂ := (J.biUnion X).filter fun y => ¬ l ≤ T S a₁ x y with hX₂
  have h11 : X₁.card + X₂.card = _ := card_filter_add_card_filter_not _
  by_cases h12 : (g * D + 1) / 2 ≤ X₁.card
  · left
    refine ⟨a₁, by omega, x, h12.trans (card_le_card fun y hy => ?_)⟩
    obtain ⟨e1, e2⟩ := mem_filter.1 hy
    obtain ⟨t, ht, hy⟩ := mem_biUnion.1 e1
    have := hJN t ht
    exact mem_filter.2 ⟨mem_univ _, h.free_le this.1 (by omega) (hX2 t ht y hy).1, e2⟩
  · right
    have h13 : ∀ y ∈ X₂, ∃ a' b', a₁ ≤ a' ∧ a' ≤ b' ∧ b' ≤ b₁ ∧ Hot S u v g y l a' b' := by
      intro y hy
      obtain ⟨e1, e2⟩ := mem_filter.1 hy
      obtain ⟨t, ht, hy⟩ := mem_biUnion.1 e1
      have e3 := hJN t ht
      obtain ⟨c, c1, c2, c3, c4⟩ := h.rise e3.1 (by omega) (hX2 t ht y hy).1 (not_le.1 e2) (hX2 t ht y hy).2.2
      have e4 := vis_mono u v x c1 e3.2.le
      refine ⟨c, t, c1, c2, e3.2.le, by omega, x, (hX2 t ht y hy).1.symm, fun r r1 r2 => ?_⟩
      have := c3 r r1 r2
      unfold T at this ⊢
      rwa [numThreats_comm]
    have h14 : 2 * g * X₂.card ≤ 2 * (b₁ - a₁) := by
      refine le_trans ?_ (sum_vis u v X₂ a₁ b₁)
      rw [Nat.mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun y hy => ?_
      obtain ⟨a', b', e1, e2, e3, e4⟩ := h13 y hy
      exact e4.1.trans (vis_mono u v y e1 e3)
    have h15 : g * D ≤ 2 * X₂.card := by omega
    have h16 : X₂.Nonempty := card_pos.1 (by omega)
    obtain ⟨y, hy⟩ := h16
    obtain ⟨a', b', e1, e2, e3, e4⟩ := h13 y hy
    refine ⟨y, a', b', e2, by omega, by omega, ?_, e4⟩
    have := Nat.mul_le_mul_left g h15
    nlinarith

lemma hot_star (h : Plays D N S u v) {g : ℕ} (k : ℕ) : ∀ {x : V} {l a b : ℕ}, a ≤ b → b ≤ N → b - a < 2 ^ k * (g * (g * D)) →
      Hot S u v g x (l + (k + 1) * (3 * g + 1)) a b → Star S N ((g * D + 1) / 2) l := by
  induction k with
  | zero =>
    intro x l a b hab hb hlen hx
    rcases h.descend hab hb (l := l) (by simpa using hx) with h1 | ⟨_, _, _, _, _, _, h2, _⟩
    · exact h1
    · omega
  | succ k ih =>
    intro x l a b hab hb hlen hx
    rcases h.descend hab hb (l := l + (k + 1) * (3 * g + 1))
      (by convert hx using 1; ring) with ⟨t, ht, y, h1⟩ | ⟨y, a', b', h1, h2, h3, _, h4⟩
    · refine ⟨t, ht, y, h1.trans (card_le_card fun w hw => ?_)⟩
      obtain ⟨_, e1, e2⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨mem_univ _, e1, by omega⟩
    · refine ih h1 h2 ?_ h4
      rw [pow_succ] at hlen
      have : 2 ^ k * 2 * (g * (g * D)) = 2 * (2 ^ k * (g * (g * D))) := by ring
      omega

/-- **Lemma PS1, finite form.** `D` bounds the direct claims at each end from below. If a free pair has
`T ≥ l + (k + 1) (3 g + 1) + 4 g` at time `N` and `N < 2^k g² D`, then some vertex has at some time at least
`g D / 2` free partners with `T ≥ l`. -/
theorem ps1 (h : Plays D N S u v) {g k l : ℕ}
    (hN : N < 2 ^ k * (g * (g * D))) {x y : V} (hxy : (S N).free.Adj x y)
    (hT : l + (k + 1) * (3 * g + 1) + 4 * g ≤ T S N x y) : Star S N ((g * D + 1) / 2) l := by
  have h0 : T S 0 x y < l + (k + 1) * (3 * g + 1) := by
    have : T S 0 x y = 0 := by
      unfold T
      rw [h.start]
      simp [numThreats, threats]
    rw [this]; positivity
  obtain ⟨c, c1, c2, c3, c4⟩ := h.rise (Nat.zero_le N) le_rfl hxy h0 hT
  by_cases h1 : 2 * g ≤ vis u v x c N
  · exact h.hot_star k c2 le_rfl (by omega) ⟨h1, y, hxy, c3⟩
  · refine h.hot_star k c2 le_rfl (by omega) (x := y) ⟨by omega, x, hxy.symm, fun t t1 t2 => ?_⟩
    have := c3 t t1 t2
    unfold T at this ⊢
    rwa [numThreats_comm]

end Plays

/-- **A run of the rule is such a play,** if `⌊θ c / 2⌋ ≥ D` in every turn. -/
theorem Run.plays {T : Type*} [Fintype T] {p : Params V T} {N D : ℕ} {St : ℕ → State V T} {u v : ℕ → V}
    (h : Run p N St u v) (hD : ∀ t < N, D ≤ ⌊p.θ * cl p.q St u v t / 2⌋₊) :
    Plays D N (fun t => (St t).toPos) u v := by
  refine ⟨by simp only [h.start]; rfl, fun t ht => (h.turn t ht).answer, fun t ht x w hx hw l hl => ?_⟩
  have hT := h.turn t ht
  obtain ⟨k₁, k₂, B₁, B₂, Pb, h1, h2, h3, -⟩ := hT.claims
  have hA : freeAfter (St t).toPos (u t) (v t) ≤ (St t).free := fun a b hab => (freeAfter_adj hab).1
  have key : ∀ {k : ℕ} {B B' : Board V}, B.free ≤ freeAfter (St t).toPos (u t) (v t) →
      (St (t + 1)).free ≤ B'.free → Direct (St (t + 1)).maker x ⌊p.θ * cl p.q St u v t / 2⌋₊ k B B' →
      ∃ X : Finset V, D ≤ X.card ∧
        ∀ y ∈ X, (St t).free.Adj x y ∧ ¬ (St (t + 1)).free.Adj x y ∧ l ≤ numThreats (St t).toPos x y + 1 := by
    intro k B B' h4 h5 h6
    obtain ⟨X, h7, h8⟩ := h6.claims (h5 hw) (hl.trans (numThreats_mono h5 x w))
    refine ⟨X, h7 ▸ hD t ht, fun y hy => ?_⟩
    obtain ⟨a, b, c⟩ := h8 y hy
    refine ⟨hA (h4 a), fun d => b (h5 d), c.trans ?_⟩
    have h9 := numThreats_step (P := (St t).toPos) (u := u t) (v := v t) (a := x) (b := y) (h4.trans hA)
    rw [← hT.maker_eq] at h9
    have h10 : ¬ (y = u t ∨ y = v t) := fun hy => by
      have h11 := (freeAfter_adj (h4 a)).2.1
      have h12 := (h4.trans hA a).ne
      apply h11
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl h12
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact absurd rfl h12
    rw [ite_eq_left hx, ite_eq_right h10] at h9
    exact h9
  rcases hx with rfl | rfl
  · exact key le_rfl (h3.free_le.trans h2.free_le) h1
  · exact key h1.free_le h3.free_le h2

end TestRule
