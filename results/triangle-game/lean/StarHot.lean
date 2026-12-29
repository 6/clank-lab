import StarCount

/-!
# Lemma PS1: a high `T` gives a star

`T(a, b)` is `numThreats`. If a free pair has `T ≥ ℓ₁` at some time, then at some earlier time a vertex `v` has
many free partners `w` with `T(v, w)` nearly as large.
-/

namespace StarTwins

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open RuleR (Answer freeAfter freeAfter_adj oth ends_oth)
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {p : Params} {κ : ℝ}

lemma threats_mono {M F G : SimpleGraph V} (h : F ≤ G) (a b : V) : threats ⟨M, F⟩ a b ⊆ threats ⟨M, G⟩ a b :=
  fun w hw => by rw [mem_threats] at hw ⊢; exact ⟨hw.1, h hw.2⟩

lemma numThreats_mono {M F G : SimpleGraph V} (h : F ≤ G) (a b : V) :
    numThreats ⟨M, F⟩ a b ≤ numThreats ⟨M, G⟩ a b :=
  Nat.add_le_add (card_le_card (threats_mono h a b)) (card_le_card (threats_mono h b a))

lemma numThreats_comm (P : Pos V) (a b : V) : numThreats P a b = numThreats P b a := Nat.add_comm _ _

/-- The direct claims at `x` go to partners with `T` at least that of any partner that stays free. -/
lemma Direct.claims {M : SimpleGraph V} {x : V} {m k : ℕ} {B B' : Board V} (h : Direct M x m k B B') {w : V}
    (hw : B'.free.Adj x w) {l : ℕ} (hl : l ≤ numThreats ⟨M, B'.free⟩ x w) :
    ∃ X : Finset V, X.card = m ∧ ∀ y ∈ X, B.free.Adj x y ∧ ¬ B'.free.Adj x y ∧ l ≤ numThreats ⟨M, B.free⟩ x y := by
  induction h with
  | done B => exact ⟨∅, rfl, by simp⟩
  | stop m B h => exact absurd hw (h w)
  | @step m k B B' y hy hmax hr ih =>
    obtain ⟨X, hX, h1⟩ := ih hw hl
    have h2 := claim_free_le B x y
    have h3 : ¬ (claim B x y).free.Adj x y := by simp [claim]
    refine ⟨insert y X, ?_, ?_⟩
    · rw [card_insert_of_notMem fun a => h3 (h1 y a).1, hX]
    · intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact ⟨hy, fun a => h3 (hr.free_le a),
          (hl.trans (numThreats_mono (hr.free_le.trans h2) x w)).trans (hmax w (h2 (hr.free_le hw)))⟩
      · obtain ⟨a, b, c⟩ := h1 z hz
        exact ⟨h2 a, b, c.trans (numThreats_mono h2 x z)⟩

/-- Maker's new pair raises `T(a, b)` by at most one for each of `a`, `b` that lies on it. -/
lemma numThreats_step {P : Pos V} {F : SimpleGraph V} {u v a b : V} (hF : F ≤ P.free) :
    numThreats ⟨P.maker ⊔ SimpleGraph.edge u v, F⟩ a b ≤ numThreats P a b +
      ((if a = u ∨ a = v then 1 else 0) + if b = u ∨ b = v then 1 else 0) := by
  have key : ∀ a b, (threats ⟨P.maker ⊔ SimpleGraph.edge u v, F⟩ a b).card ≤ (threats P a b).card +
      if b = u ∨ b = v then 1 else 0 := by
    intro a b
    by_cases h : b = u ∨ b = v
    · rw [ite_eq_left h]
      refine (card_le_card (t := insert (oth u v b) (threats P a b)) fun w hw => ?_).trans (card_insert_le _ _)
      obtain ⟨h1, h2⟩ := mem_threats.1 hw
      rw [mem_insert]
      rcases h1 with h1 | h1
      · exact .inr (mem_threats.2 ⟨h1, hF h2⟩)
      · left
        rw [SimpleGraph.edge_adj] at h1
        obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h3⟩ := h1
        · simp [oth]
        · simp [oth, h3]
    · rw [ite_eq_right h, add_zero]
      refine card_le_card fun w hw => ?_
      obtain ⟨h1, h2⟩ := mem_threats.1 hw
      rcases h1 with h1 | h1
      · exact mem_threats.2 ⟨h1, hF h2⟩
      · rw [SimpleGraph.edge_adj] at h1
        exact absurd (h1.1.imp And.left And.left) h
  have h1 := key a b
  have h2 := key b a
  unfold numThreats
  omega

/-- The number of turns `t` with `a ≤ t < b` at `w`. -/
noncomputable def vis (u v : ℕ → V) (w : V) (a b : ℕ) : ℕ := ((Ico a b).filter fun t => w = u t ∨ w = v t).card

lemma vis_add (u v : ℕ → V) (w : V) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    vis u v w a c = vis u v w a b + vis u v w b c := by
  unfold vis
  rw [← Ico_union_Ico_eq_Ico h1 h2, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive a b c)

lemma vis_succ (u v : ℕ → V) (w : V) {a b : ℕ} (h : a ≤ b) :
    vis u v w a (b + 1) = vis u v w a b + if w = u b ∨ w = v b then 1 else 0 := by
  rw [vis_add u v w h (Nat.le_succ b)]
  congr 1
  unfold vis
  rw [Nat.Ico_succ_singleton, filter_singleton]
  split_ifs <;> rfl

lemma vis_mono (u v : ℕ → V) (w : V) {a b c d : ℕ} (h1 : c ≤ a) (h2 : b ≤ d) : vis u v w a b ≤ vis u v w c d :=
  card_le_card (filter_subset_filter _ (Ico_subset_Ico h1 h2))

/-- Any number of turns up to the full one is reached. -/
lemma vis_cut (u v : ℕ → V) (w : V) {a b h : ℕ} (hab : a ≤ b) (hh : h ≤ vis u v w a b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ vis u v w a c = h := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, by simp [vis] at hh ⊢; omega⟩
  | succ b hab ih =>
    by_cases h1 : h ≤ vis u v w a b
    · obtain ⟨c, h2, h3, h4⟩ := ih h1
      exact ⟨c, h2, by omega, h4⟩
    · have := vis_succ u v w hab
      refine ⟨b + 1, by omega, le_rfl, ?_⟩
      split_ifs at this <;> omega

namespace Run

variable {N : ℕ} {S : ℕ → State V} {u v : ℕ → V}

/-- `T_t(a, b)`. -/
noncomputable def T (S : ℕ → State V) (t : ℕ) (a b : V) : ℕ := numThreats (S t).toPos a b

lemma T_succ (h : Run p N S u v) {t : ℕ} (ht : t < N) (a b : V) : T S (t + 1) a b ≤ T S t a b +
    ((if a = u t ∨ a = v t then 1 else 0) + if b = u t ∨ b = v t then 1 else 0) := by
  have h1 := numThreats_step (P := (S t).toPos) (u := u t) (v := v t) (a := a) (b := b)
    (h.free_le (Nat.le_succ t) ht)
  rwa [← (h.turn t ht).maker_eq] at h1

lemma T_le (h : Run p N S u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (x y : V) :
    T S b x y ≤ T S a x y + (vis u v x a b + vis u v y a b) := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hab ih =>
    have := ih (by omega)
    have := h.T_succ hb x y
    rw [vis_succ u v x hab, vis_succ u v y hab]
    omega

/-- From the last time with `T(x, y) < l` on, `x` and `y` have as many turns as `T` has risen. -/
lemma rise (h : Run p N S u v) {a b l m : ℕ} (hab : a ≤ b) (hb : b ≤ N) {x y : V} (hf : (S b).free.Adj x y) (h1 : T S a x y < l)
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
      have e2 := (h.turn r (by omega)).answer.free_le e1
      have e3 := (freeAfter_adj ((h.turn r (by omega)).answer.le e1)).2.1
      rintro ⟨hx | hx, hy | hy⟩
      · exact e1.ne (hx.trans hy.symm)
      · exact e3 (.inl ⟨hx, hy⟩)
      · exact e3 (.inr ⟨hx, hy⟩)
      · exact e1.ne (hx.trans hy.symm)
    split_ifs <;> first | omega | tauto
  omega

/-- The direct claims at an end `x` of turn `t`, if `x` keeps a free partner `w` with `T(x, w) ≥ l`. -/
lemma direct_claims (h : Run p N S u v) {t : ℕ} (ht : t < N) {x w : V} (hx : x = u t ∨ x = v t)
    (hw : (S (t + 1)).free.Adj x w) {l : ℕ} (hl : l ≤ T S (t + 1) x w) :
    ∃ X : Finset V, X.card = direct p (cl p S u v t) ∧
      ∀ y ∈ X, (S t).free.Adj x y ∧ ¬ (S (t + 1)).free.Adj x y ∧ l ≤ T S t x y + 1 := by
  have hT := h.turn t ht
  obtain ⟨k₁, k₂, B₁, B₂, h1, h2, h3⟩ := hT.claims
  have hA : freeAfter (S t).toPos (u t) (v t) ≤ (S t).free := fun a b hab => (freeAfter_adj hab).1
  have key : ∀ {k : ℕ} {B B' : Board V}, B.free ≤ freeAfter (S t).toPos (u t) (v t) →
      (S (t + 1)).free ≤ B'.free → Direct (S (t + 1)).maker x (direct p (cl p S u v t)) k B B' →
      ∃ X : Finset V, X.card = direct p (cl p S u v t) ∧
        ∀ y ∈ X, (S t).free.Adj x y ∧ ¬ (S (t + 1)).free.Adj x y ∧ l ≤ T S t x y + 1 := by
    intro k B B' h4 h5 h6
    obtain ⟨X, h7, h8⟩ := h6.claims (h5 hw) (hl.trans (numThreats_mono h5 x w))
    refine ⟨X, h7, fun y hy => ?_⟩
    obtain ⟨a, b, c⟩ := h8 y hy
    refine ⟨hA (h4 a), fun d => b (h5 d), c.trans ?_⟩
    have h9 := numThreats_step (P := (S t).toPos) (u := u t) (v := v t) (a := x) (b := y) (h4.trans hA)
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

/-- `x` is hot on `[a, b]`: it has at least `2 g` turns there, and a partner with `T ≥ l` all the time. -/
def Hot (S : ℕ → State V) (u v : ℕ → V) (g : ℕ) (x : V) (l a b : ℕ) : Prop :=
  2 * g ≤ vis u v x a b ∧ ∃ w, (S b).free.Adj x w ∧ ∀ t, a ≤ t → t ≤ b → l ≤ T S t x w

/-- A star: a time `t ≤ N` and a vertex `x` with at least `m` free partners with `T ≥ l`. -/
def Star (S : ℕ → State V) (N m l : ℕ) : Prop :=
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
lemma descend (h : Run p N S u v) {D g : ℕ} (hD : ∀ t < N, D ≤ direct p (cl p S u v t))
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
    obtain ⟨X, e1, e2⟩ := h.direct_claims (show t < N by omega) ht2
      (h.free_le (show t + 1 ≤ b by omega) hb hw) (h2 (t + 1) (by omega) (by omega))
    exact ⟨X, e1 ▸ hD t (by omega), fun y hy => ⟨(e2 y hy).1, (e2 y hy).2.1, by have := (e2 y hy).2.2; omega⟩⟩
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

lemma hot_star (h : Run p N S u v) {D g : ℕ} (hD : ∀ t < N, D ≤ direct p (cl p S u v t)) (k : ℕ) : ∀ {x : V} {l a b : ℕ}, a ≤ b → b ≤ N → b - a < 2 ^ k * (g * (g * D)) →
      Hot S u v g x (l + (k + 1) * (3 * g + 1)) a b → Star S N ((g * D + 1) / 2) l := by
  induction k with
  | zero =>
    intro x l a b hab hb hlen hx
    rcases h.descend hD hab hb (l := l) (by simpa using hx) with h1 | ⟨_, _, _, _, _, _, h2, _⟩
    · exact h1
    · omega
  | succ k ih =>
    intro x l a b hab hb hlen hx
    rcases h.descend hD hab hb (l := l + (k + 1) * (3 * g + 1))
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
theorem ps1 (h : Run p N S u v) {D g k l : ℕ} (hD : ∀ t < N, D ≤ direct p (cl p S u v t))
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
  · exact h.hot_star hD k c2 le_rfl (by omega) ⟨h1, y, hxy, c3⟩
  · refine h.hot_star hD k c2 le_rfl (by omega) (x := y) ⟨by omega, x, hxy.symm, fun t t1 t2 => ?_⟩
    have := c3 t t1 t2
    unfold T at this ⊢
    rwa [numThreats_comm]

end Run

end StarTwins
