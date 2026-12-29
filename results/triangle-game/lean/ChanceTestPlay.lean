import ChanceTest

/-!
# The chance tests along a play: rise, lag, and the count of joins that are better than chance

`P t` is the position before turn `t`, `e t` Maker's pair in turn `t`. The play is any sequence of plain turns with
bias `q` (`SmallHeavy.PlainTurn`). Nothing is asked of the strategies.
-/

namespace ChanceTest

open Finset Chance SmallHeavy
open scoped Classical

variable {V : Type*} [Fintype V] {P : ℕ → Pos V} {e : ℕ → V × V} {q N : ℕ}

/-- `N` turns of the plain game. -/
def Plays (q N : ℕ) (P : ℕ → Pos V) (e : ℕ → V × V) : Prop :=
  ∀ t < N, PlainTurn q (P t) (P (t + 1)) (e t).1 (e t).2

/-- Maker's pair of turn `t`. -/
def pair (e : ℕ → V × V) (t : ℕ) : Sym2 V := s((e t).1, (e t).2)

lemma lost_trans (F F' F'' : SimpleGraph V) : (lost F F'').card ≤ (lost F F').card + (lost F' F'').card :=
  (card_le_card fun f hf => by simp only [lost, mem_union, mem_filter, mem_univ, true_and] at hf ⊢; tauto).trans
    (card_union_le _ _)

lemma lost_self (F : SimpleGraph V) : (lost F F).card = 0 := by
  rw [card_eq_zero]; ext f; simp [lost]

omit [Fintype V] in
lemma mem_mid {t : ℕ} {f : Sym2 V} : f ∈ (mid P e t).edgeSet ↔ f ∈ (P t).free.edgeSet ∧ f ≠ pair e t := by
  simp [mid, PlainGame.take, pair]

omit [Fintype V] in
lemma mid_le (t : ℕ) : mid P e t ≤ (P t).free := SimpleGraph.deleteEdges_le _

lemma lost_edge (t : ℕ) : (lost (P t).free (mid P e t)).card ≤ 1 := by
  refine (card_le_card (t := {pair e t}) fun f hf => ?_).trans (card_singleton _).le
  simp only [lost, mem_filter, mem_univ, true_and, mem_mid, mem_singleton] at hf ⊢
  tauto

/-- Breaker's answer. -/
lemma lost_answer (pl : Plays q N P e) {t : ℕ} (ht : t < N) : (lost (mid P e t) (P (t + 1)).free).card ≤ q := by
  refine (card_le_card fun f hf => ?_).trans (pl t ht).budget
  simp only [lost, breakerClaims, mem_filter, mem_univ, true_and, mem_mid] at hf ⊢
  exact ⟨hf.1.1, hf.2, hf.1.2⟩

lemma after_le (pl : Plays q N P e) {t : ℕ} (ht : t < N) : (P (t + 1)).free ≤ mid P e t := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  intro f hf
  refine mem_mid.2 ⟨SimpleGraph.edgeSet_subset_edgeSet.2 (pl t ht).free_le hf, ?_⟩
  rintro rfl
  exact (pl t ht).taken hf

/-- The history knows Maker's graph. -/
theorem nbrs_hist (pl : Plays q N P e) (start : (P 0).maker = ⊥) {t : ℕ} (ht : t ≤ N) (z : V) :
    nbrs (hist e t) z = univ.filter fun v => (P t).maker.Adj z v := by
  induction t with
  | zero => ext v; simp [nbrs, hist, start]
  | succ t ih =>
    have tn := pl t ht
    have ne := tn.free_uv.ne
    have i := ih (by omega)
    ext v
    have iv := Finset.ext_iff.1 i v
    simp only [mem_nbrs, mem_filter, mem_univ, true_and] at iv
    simp only [hist, mem_nbrs, List.mem_cons, mem_filter, mem_univ, true_and, tn.maker_eq, SimpleGraph.sup_adj,
      SimpleGraph.edge_adj, ← iv]
    generalize e t = m at ne ⊢
    obtain ⟨x, y⟩ := m
    simp only [Prod.mk.injEq] at ne ⊢
    grind

/-- **No cut-off up to degree `q`:** the tests then see all neighbours. -/
theorem first_hist (pl : Plays q N P e) (start : (P 0).maker = ⊥) {t : ℕ} (ht : t ≤ N) {z : V}
    (small : deg (P t) z ≤ q) : first q (hist e t) z = univ.filter fun v => (P t).maker.Adj z v := by
  rw [← nbrs_hist pl start ht]
  exact first_eq (by rw [nbrs_hist pl start ht]; exact small)

section
variable {m : ℕ} {b₁ b₂ ν : ℝ}

/-- **The hypothesis of Counting lemma:** in each turn the used weights rise by at most `L / q`. -/
theorem used_slow (pl : Plays q N P e) (hb : 0 < b₁) (ν0 : 0 < ν) (q1 : 1 ≤ q)
    (high : (q : ℝ) ^ 2 ≤ b₂ * Fintype.card V) {t : ℕ} (ht : t < N) (τ : Name V m b₁ × Bool) (f : Sym2 V) :
    used q ν P e (t + 1) τ f ≤ used q ν P e t τ f + slope b₁ b₂ ν / q := by
  cases t with
  | zero =>
    exact wt_slow hb ν0 q1 high τ (.inr ⟨e 0, rfl⟩) (mid_le 0) ((lost_edge 0).trans (by omega)) f
  | succ t =>
    refine wt_slow hb ν0 q1 high τ (.inr ⟨e (t + 1), rfl⟩) ((mid_le _).trans (after_le pl (by omega))) ?_ f
    exact (lost_trans _ (P (t + 1)).free _).trans (add_le_add (lost_answer pl (by omega)) (lost_edge _))

/-- **The lag.** The true weight just before Maker's edge is at most `L / q` above the used one. -/
theorem lag (pl : Plays q N P e) (hb : 0 < b₁) (ν0 : 0 < ν) (q1 : 1 ≤ q)
    (high : (q : ℝ) ^ 2 ≤ b₂ * Fintype.card V) {t : ℕ} (ht : t ≤ N) (τ : Name V m b₁ × Bool) (f : Sym2 V) :
    now q ν P e t τ f ≤ used q ν P e t τ f + slope b₁ b₂ ν / q := by
  cases t with
  | zero => exact wt_slow hb ν0 q1 high τ (.inl rfl) le_rfl (by rw [lost_self]; omega) f
  | succ t =>
    exact wt_slow hb ν0 q1 high τ (.inl rfl) (after_le pl (by omega))
      ((lost_answer pl (by omega)).trans (by omega)) f

/-- **The lag in all turns:** it costs at most `L` for each turn. -/
theorem lag_sum (pl : Plays q N P e) (hb : 0 < b₁) (ν0 : 0 < ν) (q1 : 1 ≤ q)
    (high : (q : ℝ) ^ 2 ≤ b₂ * Fintype.card V) (I : Finset ℕ) (hI : ∀ t ∈ I, t < N) (c : ℕ → ℕ)
    (cq : ∀ t ∈ I, c t ≤ q) (τ : Name V m b₁ × Bool) :
    ∑ t ∈ I, (c t : ℝ) * now q ν P e t τ (pair e t) ≤
      ∑ t ∈ I, (c t : ℝ) * used q ν P e t τ (pair e t) + slope b₁ b₂ ν * I.card := by
  have one : ∀ t ∈ I, (c t : ℝ) * now q ν P e t τ (pair e t) ≤
      (c t : ℝ) * used q ν P e t τ (pair e t) + slope b₁ b₂ ν := fun t ht => by
    have q0 : (0 : ℝ) < q := by exact_mod_cast q1
    have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨(e t).1⟩
    have b20 : 0 ≤ b₂ := by
      by_contra c
      nlinarith [sq_nonneg (q : ℝ), mul_neg_of_neg_of_pos (not_le.1 c) n0]
    have L0 : 0 ≤ slope b₁ b₂ ν := by unfold slope; positivity
    have a := mul_le_mul_of_nonneg_left (lag pl hb ν0 q1 high (hI t ht).le τ (pair e t)) (Nat.cast_nonneg (c t))
    have cq' : (c t : ℝ) ≤ q := by exact_mod_cast cq t ht
    have b : (c t : ℝ) * (slope b₁ b₂ ν / q) ≤ slope b₁ b₂ ν := by
      rw [← mul_div_assoc, div_le_iff₀ q0]; nlinarith
    linarith
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (I.card : ℝ)]

/-! ### The count of (L4) -/

/-- The pairs `(w, z)`, `w ∈ W'`, `z ∉ W'`, that are free and have `X > ν` (or `X* > ν`) at one of the moments right
after Maker's edges in the first `N` turns. -/
noncomputable def off (q : ℕ) (ν : ℝ) (P : ℕ → Pos V) (e : ℕ → V × V) (N : ℕ) (τ : Name V m b₁ × Bool) :
    Finset (V × V) :=
  univ.filter fun p => p.1 ∈ τ.1.1.1 ∧ p.2 ∉ τ.1.1.1 ∧
    ∃ t < N, (mid P e t).Adj p.1 p.2 ∧ ν < XX q τ.1.1.2 τ.2 (hist e (t + 1)) (mid P e t) p.1 p.2

/-- The turns `t < N` in which Maker joins some `w ∈ W'` to some `z ∉ W'` with `X ≥ 2ν` (or `X* ≥ 2ν`) just
before. -/
noncomputable def joins (q : ℕ) (ν : ℝ) (P : ℕ → Pos V) (e : ℕ → V × V) (N : ℕ) (τ : Name V m b₁ × Bool) :
    Finset ℕ :=
  (range N).filter fun t => ∃ w z, pair e t = s(w, z) ∧ w ∈ τ.1.1.1 ∧ z ∉ τ.1.1.1 ∧
    2 * ν ≤ XX q τ.1.1.2 τ.2 (hist e t) (P t).free w z

lemma now_join (pl : Plays q N P e) (ν0 : 0 < ν) {τ : Name V m b₁ × Bool} {t : ℕ} (ht : t ∈ joins q ν P e N τ) :
    now q ν P e t τ (pair e t) = 1 := by
  obtain ⟨tN, w, z, eq, hw, hz, big⟩ := mem_filter.1 ht
  have adj : (P t).free.Adj w z := by
    have := (pl t (mem_range.1 tN)).free_uv
    rw [← SimpleGraph.mem_edgeSet] at this ⊢
    rwa [← eq]
  rw [now, eq, wt_in τ hw hz, ite_eq_left adj, ramp_one ν0 big]

/-- The claims weigh at most the number of pairs that are ever off. `D t`: some of Breaker's closings in turn `t`. -/
lemma claims_le (pl : Plays q N P e) (ν0 : 0 < ν) (τ : Name V m b₁ × Bool) (D : ℕ → Finset (Sym2 V))
    (hD : ∀ t < N, D t ⊆ lost (mid P e t) (P (t + 1)).free) :
    ∑ t ∈ range N, ∑ f ∈ D t, used q ν P e (t + 1) τ f ≤ (off q ν P e N τ).card := by
  set S : ℕ → Finset (Sym2 V) := fun t => (D t).filter fun f => 0 < used q ν P e (t + 1) τ f with hS
  have free_anti : ∀ s t, s ≤ t → t ≤ N → (P t).free ≤ (P s).free := by
    intro s t st
    induction t, st using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t _ ih => exact fun h => (pl t h).free_le.trans (ih (by omega))
  have later : ∀ s t, s < t → t < N → Disjoint (S s) (S t) := fun s t st tN => by
    refine disjoint_left.2 fun f h1 h2 => ?_
    have a := hD s (st.trans tN) (mem_filter.1 h1).1
    have b := hD t tN (mem_filter.1 h2).1
    simp only [lost, mem_filter, mem_univ, true_and, mem_mid] at a b
    exact a.2 (SimpleGraph.edgeSet_subset_edgeSet.2 (free_anti (s + 1) t st tN.le) b.1.1)
  have dis : ∀ s ∈ range N, ∀ t ∈ range N, s ≠ t → Disjoint (S s) (S t) := fun s hs t ht ne => by
    rcases lt_or_gt_of_ne ne with h | h
    · exact later s t h (mem_range.1 ht)
    · exact (later t s h (mem_range.1 hs)).symm
  have step : ∀ t ∈ range N, ∑ f ∈ D t, used q ν P e (t + 1) τ f ≤ (S t).card := fun t _ => by
    rw [hS, card_filter, Nat.cast_sum]
    refine sum_le_sum fun f _ => ?_
    split_ifs with h
    · rw [Nat.cast_one]; exact wt_le_one τ f
    · simpa using not_lt.1 h
  refine (sum_le_sum step).trans ?_
  rw [← Nat.cast_sum, ← card_biUnion dis]
  have : (range N).biUnion S ⊆ (off q ν P e N τ).image fun p => s(p.1, p.2) := fun f hf => by
    obtain ⟨t, ht, h⟩ := mem_biUnion.1 hf
    obtain ⟨w, z, rfl, hw, hz, adj, big⟩ := wt_pos ν0 τ (mem_filter.1 h).2
    exact mem_image.2 ⟨(w, z), mem_filter.2 ⟨mem_univ _, hw, hz, t, mem_range.1 ht, adj, big⟩, rfl⟩
  exact_mod_cast (card_le_card this).trans card_image_le

/-- **(L4), one test.** Suppose that Theorem 1 holds for the test `τ` in the first `N` turns, with error `E`
(`rule`), and that each turn has at least `c₀ q` and at most `q` claims. Then the joins with `X ≥ 2ν` (or `X* ≥ 2ν`)
just before satisfy `(1 - η) (c₀ q |joins| - L N) ≤ |off| + E`. -/
theorem joins_le (pl : Plays q N P e) (hb : 0 < b₁) (ν0 : 0 < ν) (q1 : 1 ≤ q)
    (high : (q : ℝ) ^ 2 ≤ b₂ * Fintype.card V) (τ : Name V m b₁ × Bool) {η c₀ E : ℝ} (hη : η ≤ 1)
    {c : ℕ → ℕ} (cq : ∀ t < N, c t ≤ q) (many : ∀ t < N, c₀ * q ≤ c t) {D : ℕ → Finset (Sym2 V)}
    (hD : ∀ t < N, D t ⊆ lost (mid P e t) (P (t + 1)).free)
    (rule : (1 - η) * ∑ t ∈ range N, (c t : ℝ) * used q ν P e t τ (pair e t) - E ≤
      ∑ t ∈ range N, ∑ f ∈ D t, used q ν P e (t + 1) τ f) :
    (1 - η) * (c₀ * q * (joins q ν P e N τ).card - slope b₁ b₂ ν * N) ≤ (off q ν P e N τ).card + E := by
  have a := lag_sum pl hb ν0 q1 high (range N) (fun t ht => mem_range.1 ht) c (fun t ht => cq t (mem_range.1 ht)) τ
  rw [card_range] at a
  have b : c₀ * q * (joins q ν P e N τ).card ≤ ∑ t ∈ range N, (c t : ℝ) * now q ν P e t τ (pair e t) := by
    calc c₀ * q * (joins q ν P e N τ).card = ∑ t ∈ joins q ν P e N τ, c₀ * q := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ joins q ν P e N τ, (c t : ℝ) * now q ν P e t τ (pair e t) := sum_le_sum fun t ht => by
          rw [now_join pl ν0 ht, mul_one]; exact many t (mem_range.1 (mem_filter.1 ht).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (wt_nonneg τ _)
  have d := claims_le pl ν0 τ D hD
  have g := mul_le_mul_of_nonneg_left (b.trans a) (sub_nonneg.2 hη)
  linarith

/-- **(L4), both tests of a name,** `η ≤ 1/2`: `c₀ q |joins ∪ joins*| ≤ 2 (|off| + |off*|) + 4 E + 2 L N`. -/
theorem joins_both (pl : Plays q N P e) (hb : 0 < b₁) (ν0 : 0 < ν) (q1 : 1 ≤ q)
    (high : (q : ℝ) ^ 2 ≤ b₂ * Fintype.card V) (name : Name V m b₁) {η c₀ E : ℝ} (hη : η ≤ 1 / 2) (E0 : 0 ≤ E)
    (hc : 0 ≤ c₀) {c : ℕ → ℕ} (cq : ∀ t < N, c t ≤ q) (many : ∀ t < N, c₀ * q ≤ c t) {D : ℕ → Finset (Sym2 V)}
    (hD : ∀ t < N, D t ⊆ lost (mid P e t) (P (t + 1)).free)
    (rule : ∀ star, (1 - η) * ∑ t ∈ range N, (c t : ℝ) * used q ν P e t (name, star) (pair e t) - E ≤
      ∑ t ∈ range N, ∑ f ∈ D t, used q ν P e (t + 1) (name, star) f) :
    c₀ * q * (joins q ν P e N (name, false) ∪ joins q ν P e N (name, true)).card ≤
      2 * ((off q ν P e N (name, false)).card + (off q ν P e N (name, true)).card) + 4 * E +
        2 * (slope b₁ b₂ ν * N) := by
  have one : ∀ star, c₀ * q * (joins q ν P e N (name, star)).card ≤
      2 * (off q ν P e N (name, star)).card + 2 * E + slope b₁ b₂ ν * N := fun star => by
    have a := joins_le pl hb ν0 q1 high (name, star) (by linarith) cq many hD (rule star)
    set y := c₀ * q * ((joins q ν P e N (name, star)).card : ℝ) - slope b₁ b₂ ν * N
    have o : (0 : ℝ) ≤ (off q ν P e N (name, star)).card := Nat.cast_nonneg _
    rcases le_total y 0 with neg | pos
    · linarith
    · nlinarith
  have u : ((joins q ν P e N (name, false) ∪ joins q ν P e N (name, true)).card : ℝ) ≤
      (joins q ν P e N (name, false)).card + (joins q ν P e N (name, true)).card := by
    exact_mod_cast card_union_le _ _
  have v := mul_le_mul_of_nonneg_left u (mul_nonneg hc (Nat.cast_nonneg q))
  have f := one false
  have t := one true
  linarith

/-- **The two halves fit.** Let a play of the rule of the counting lemma (`SlowTests.Play`, any family `S` of at most
`exp (A n)` tests) contain the two tests of a name, with the weights `used`. Then (L4) holds for this name with
`E = ε n²`. -/
theorem joins_of_rule {S : Type*} [Fintype S] (pl : Plays q N P e) (hb : 0 < b₁) (ν0 : 0 < ν)
    (name : Name V m b₁) (ι : Bool → S) {b₀ c₀ η ε A L : ℝ} (hc : 0 < c₀) (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hε : 0 < ε) (hA : 0 < A) (hL : 0 ≤ L) (big : SlowTests.Large b₀ b₂ c₀ η ε A L (Fintype.card V) q)
    (card : (Fintype.card S : ℝ) ≤ Real.exp (A * Fintype.card V)) (turns : N * q ≤ Fintype.card V ^ 2)
    {W : ℕ → Fin (Fintype.card V) ⊕ S → ℝ} {G : ℕ → Fin (Fintype.card V) ⊕ S → Sym2 V → ℝ}
    {R Ra Rb : ℕ → Fin (Fintype.card V) ⊕ S → ℝ} {F : ℕ → Set (Sym2 V)} {c : ℕ → ℕ} {D : ℕ → Finset (Sym2 V)}
    (p : SlowTests.Play (SlowTests.ex ε A (Fintype.card V) q) (SlowTests.sl L (Fintype.card V) q) q η (η / 2) N
      W G R Ra Rb F (pair e) fun t => (c t : ℝ))
    (W0 : W 0 = SlowTests.w₀ A (Fintype.card V)) (g0 : ∀ t τ f, 0 ≤ G t τ f) (g1 : ∀ t τ f, G t τ f ≤ 1)
    (cq : ∀ t < N, c t ≤ q) (many : ∀ t < N, c₀ * q ≤ c t)
    (took : ∀ t < N, ∀ τ, Ra t τ - Rb t τ = ∑ f ∈ D t, G (t + 1) τ f)
    (hD : ∀ t < N, D t ⊆ lost (mid P e t) (P (t + 1)).free)
    (hG : ∀ t star f, G t (.inr (ι star)) f = used q ν P e t (name, star) f) :
    c₀ * q * (joins q ν P e N (name, false) ∪ joins q ν P e N (name, true)).card ≤
      2 * ((off q ν P e N (name, false)).card + (off q ν P e N (name, true)).card) +
        4 * (ε * (Fintype.card V : ℝ) ^ 2) + 2 * (slope b₁ b₂ ν * N) := by
  refine joins_both pl hb ν0 big.q1 big.high name hη1 (by positivity) hc.le cq many hD fun star => ?_
  have a := SlowTests.theorem_one hc hη (by linarith) hε hA hL big card turns p W0 g0 g1 many took
    (.inr (ι star)) (Nat.zero_le N) le_rfl
  simpa only [hG, SlowTests.er, Sum.elim_inr, Nat.Ico_zero_eq_range] using a

/-- `X > ν` in the form that `Chance.few_off` bounds. -/
theorem X_iff (q1 : 1 ≤ q) {cut : V → Fin (m + 1)} {h : List (V × V)} {F : SimpleGraph V} {w z : V} :
    ν < X q cut h F w z ↔ ν * q < exc (first q h) (cls cut) (univ.erase 0) (fr F w) z :=
  lt_div_iff₀ (by exact_mod_cast q1)

/-- If each `w ∈ W'` is ever off with at most `K` vertices, then `|off| ≤ K |W'|`. -/
theorem off_le (τ : Name V m b₁ × Bool) (K : ℕ)
    (few : ∀ w ∈ τ.1.1.1, ((off q ν P e N τ).filter fun p => p.1 = w).card ≤ K) :
    (off q ν P e N τ).card ≤ K * (τ.1.1.1).card :=
  card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ hp => (mem_filter.1 hp).2.1) K few

/-- **(L4) by Markov.** The bad joins at the `w ∈ W'`: at most `|joins| / g` vertices `w` have `g` of them. -/
theorem bad_partners (τ : Name V m b₁ × Bool) (g : ℕ) :
    ((τ.1.1.1).filter fun w => g ≤ ((joins q ν P e N τ).filter fun t => w ∈ pair e t).card).card * g ≤
      (joins q ν P e N τ).card := by
  set J := joins q ν P e N τ
  set B := (τ.1.1.1).filter fun w => g ≤ (J.filter fun t => w ∈ pair e t).card
  have dis : ∀ w ∈ B, ∀ w' ∈ B, w ≠ w' →
      Disjoint (J.filter fun t => w ∈ pair e t) (J.filter fun t => w' ∈ pair e t) := fun w hw w' hw' ne => by
    refine disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨tJ, m1⟩ := mem_filter.1 h1
    have m2 := (mem_filter.1 h2).2
    obtain ⟨_, x, z, eq, _, hz, _⟩ := mem_filter.1 tJ
    have i1 := (mem_filter.1 hw).1
    have i2 := (mem_filter.1 hw').1
    rw [eq, Sym2.mem_iff] at m1 m2
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> tauto
  calc B.card * g = ∑ w ∈ B, g := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ B, (J.filter fun t => w ∈ pair e t).card := sum_le_sum fun w hw => (mem_filter.1 hw).2
    _ = (B.biUnion fun w => J.filter fun t => w ∈ pair e t).card := (card_biUnion dis).symm
    _ ≤ J.card := card_le_card (biUnion_subset.2 fun w _ => filter_subset _ _)

end

end ChanceTest
