import StarGameDefs

/-!
# Section 3: (L1), (L2), (L2'), (L3), and the inner leaves
-/

namespace StarGame

open Finset
open SmallHeavy (Pos threats numThreats deg mem_threats Ends)
open StarTwins (pairs pairs_mono rect starAt nbr mem_nbr)
open RuleR (oth ends_oth freeAfter_adj)
open TestRule
open scoped Classical

set_option linter.unusedSectionVars false

variable {V S : Type*} [Fintype V] [Fintype S] {p : Params V S} {N : ℕ} {St : ℕ → State V S} {u v : ℕ → V}

lemma mem_joins {t j : ℕ} {w : V} : j ∈ joins u v t w ↔ j < t ∧ (w = u j ∨ w = v j) := by simp [joins]

lemma joins_succ (t : ℕ) (w : V) :
    joins u v (t + 1) w = if w = u t ∨ w = v t then insert t (joins u v t w) else joins u v t w := by
  unfold joins; rw [range_add_one, filter_insert]

lemma notMem_joins (t : ℕ) (w : V) : t ∉ joins u v t w := fun h => lt_irrefl t (mem_joins.1 h).1

lemma ends_leaf {t : ℕ} {w : V} (h : w = u t ∨ w = v t) : Ends (u t) (v t) w (leaf u v w t) := ends_oth h

section run
variable (h : Run p N St u v)
include h

lemma answer {t : ℕ} (ht : t < N) : RuleR.Answer (St t).toPos (St (t + 1)).toPos (u t) (v t) := (h.turn t ht).answer

/-- **(L1).** The claims of a join, `x` and its new vertices add up to `q`. -/
theorem claims_eq {t : ℕ} {w : V} (ht : t ∈ joins u v N w) :
    cl p.q St u v t + (seen St u v w t).card + (news St u v w t).card = p.q := by
  obtain ⟨tN, e⟩ := mem_joins.1 ht
  have h1 := (h.turn t tN).enough
  have h2 := (answer h tN).numThreats_end (ends_leaf e)
  unfold cl TestRule.left seen news
  omega

/-- The neighbours of `w` are its leaves. -/
lemma count_leaves (w : V) (X : Finset V) {t : ℕ} (tN : t ≤ N) : (nbr (St t).maker w ∩ X).card =
    ((joins u v t w).filter fun j => leaf u v w j ∈ X).card := by
  induction t with
  | zero =>
    rw [h.start]
    have : nbr (begin p).maker w = ∅ := by ext y; simp [mem_nbr, begin]
    simp [this, joins]
  | succ t ih =>
    have ih := ih (by omega)
    have A := answer h (show t < N by omega)
    rw [joins_succ]
    by_cases e : w = u t ∨ w = v t
    · rw [ite_eq_left e, filter_insert]
      have e' := ends_leaf e
      have hn : nbr (St (t + 1)).maker w = insert (leaf u v w t) (nbr (St t).maker w) := by
        ext y; rw [mem_insert, mem_nbr, mem_nbr]; exact A.nbr_end e' y
      have hz : leaf u v w t ∉ nbr (St t).maker w := fun a =>
        h.maker_not_free (by omega) _ _ (mem_nbr.1 a) (A.free_end e')
      by_cases hX : leaf u v w t ∈ X
      · rw [ite_eq_left hX, card_insert_of_notMem fun a => notMem_joins t w (mem_filter.1 a).1, ← ih, hn,
          insert_inter_of_mem hX, card_insert_of_notMem fun a => hz (mem_inter.1 a).1]
      · rw [ite_eq_right hX, ← ih, hn, insert_inter_of_notMem hX]
    · rw [ite_eq_right e, ← ih]
      congr 2
      ext y
      rw [mem_nbr, mem_nbr, A.maker_adj]
      unfold Ends
      push Not at e
      tauto

/-- New vertices of `w` are different ones, and they are no longer free: with those still free to `w` at time `t` they
fit into `B`. -/
theorem news_le (w : V) (B : Finset V) {t : ℕ} (tN : t ≤ N) :
    (nbr (St t).free w ∩ B).card + ∑ j ∈ joins u v t w, (news St u v w j ∩ B).card ≤ B.card := by
  induction t with
  | zero => simpa [joins] using card_le_card (inter_subset_right (s₁ := nbr (St 0).free w) (s₂ := B))
  | succ t ih =>
    refine le_trans ?_ (ih (by omega))
    have A := answer h (show t < N by omega)
    have sub : nbr (St (t + 1)).free w ⊆ nbr (St t).free w := fun y hy => mem_nbr.2 (A.free_le (mem_nbr.1 hy))
    rw [joins_succ]
    split_ifs with e
    · rw [sum_insert (notMem_joins t w), ← add_assoc]
      refine Nat.add_le_add_right ?_ _
      rw [← card_union_of_disjoint]
      · refine card_le_card (union_subset (inter_subset_inter_right sub) fun y hy => ?_)
        rw [mem_inter] at hy ⊢
        exact ⟨mem_nbr.2 (mem_threats.1 hy.1).2, hy.2⟩
      · refine disjoint_left.2 fun y h1 h2 => ?_
        have h1 := mem_nbr.1 (mem_inter.1 h1).1
        exact (freeAfter_adj (A.le h1)).2.2 _ (ends_leaf e) (mem_inter.1 h2).1
    · exact Nat.add_le_add_right (card_le_card (inter_subset_inter_right sub)) _

omit h in
/-- A sum over some vertices and their joins, turn by turn. -/
lemma sum_joins (W : Finset V) (g : V → ℕ → ℝ) (ne : ∀ t < N, u t ≠ v t) : ∑ w ∈ W, ∑ t ∈ joins u v N w, g w t =
    ∑ t ∈ range N, ((if u t ∈ W then g (u t) t else 0) + if v t ∈ W then g (v t) t else 0) := by
  unfold joins
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have := ne t (mem_range.1 ht)
  have e : ∀ w, (if w = u t ∨ w = v t then g w t else 0) =
      (if w = u t then g w t else 0) + if w = v t then g w t else 0 := fun w => by
    by_cases h1 : w = u t <;> by_cases h2 : w = v t <;> simp [h1, h2]
    · exact absurd (h1.symm.trans h2) this
    · intro h3; exact absurd h3 this
    · intro h3; exact absurd h3.symm this
  simp_rw [e, sum_add_distrib, sum_ite_eq']

variable {η ε₁ B₀ c₀ a : ℝ}

/-- **(L2).** For a set `B` outside `W` few `w ∈ W` break the bound. -/
theorem few_break (F : Frame p.q η ε₁ B₀ c₀ a N St u v) (hη : η ≤ 1) (k : ℝ) (W B : Finset V) (dis : Disjoint W B) :
    ((W.filter (Breaks p.q η k N St u v B)).card : ℝ) * k ≤ B₀ := by
  set W₁ := W.filter (Breaks p.q η k N St u v B)
  have dis' : ∀ x ∈ W₁, x ∉ B := fun x hx => disjoint_left.1 dis (mem_filter.1 hx).1
  have h1 : (W₁.card : ℝ) * (B.card + k) ≤ ∑ w ∈ W₁, ((1 - η) *
      ∑ t ∈ (joins u v N w).filter (fun t => leaf u v w t ∈ B), (cl p.q St u v t : ℝ) +
        ∑ t ∈ joins u v N w, ((news St u v w t ∩ B).card : ℝ)) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw => (mem_filter.1 hw).2.le
  have ne : ∀ t < N, u t ≠ v t := fun t ht => (h.turn t ht).free_uv.ne
  rw [sum_add_distrib, ← mul_sum] at h1
  simp_rw [sum_filter] at h1
  rw [sum_joins W₁ _ ne, sum_joins W₁ _ ne] at h1
  have h2 := h.rect_all (Nat.zero_le N) le_rfl (F.rect W₁ B)
  have h3 : (pairs ((St 0).free ⊓ rect W₁ B) : ℝ) ≤ W₁.card * B.card := by
    exact_mod_cast (pairs_mono inf_le_right).trans ((Nat.le_add_right _ _).trans (pairs_rect_two W₁ B))
  have h4 : ∑ t ∈ range N, ((if u t ∈ W₁ then (if leaf u v (u t) t ∈ B then (cl p.q St u v t : ℝ) else 0) else 0) +
      if v t ∈ W₁ then (if leaf u v (v t) t ∈ B then (cl p.q St u v t : ℝ) else 0) else 0) ≤
        duesIn p.q St u v (rect W₁ B) 0 N := by
    unfold duesIn
    rw [← range_eq_Ico]
    refine sum_le_sum fun t ht => ?_
    have n := ne t (mem_range.1 ht)
    have l1 : leaf u v (u t) t = v t := by simp [leaf, oth]
    have l2 : leaf u v (v t) t = u t := by simp [leaf, oth, n.symm]
    have c0 : (0 : ℝ) ≤ cl p.q St u v t := Nat.cast_nonneg _
    rw [l1, l2]
    simp only [rect]
    by_cases a1 : u t ∈ W₁ <;> by_cases a2 : v t ∈ W₁ <;> by_cases a3 : u t ∈ B <;> by_cases a4 : v t ∈ B <;>
      first
      | exact absurd a3 (dis' _ a1)
      | exact absurd a4 (dis' _ a2)
      | simp [a1, a2, a3, a4, n]
  have h5 : ∑ t ∈ range N, ((if u t ∈ W₁ then ((news St u v (u t) t ∩ B).card : ℝ) else 0) +
      if v t ∈ W₁ then ((news St u v (v t) t ∩ B).card : ℝ) else 0) ≤
        ∑ j ∈ Ico 0 N, ((thrIn St (rect W₁ B) j (u j) (v j) : ℝ) + thrIn St (rect W₁ B) j (v j) (u j)) := by
    rw [← range_eq_Ico]
    refine sum_le_sum fun t ht => ?_
    have n := ne t (mem_range.1 ht)
    have l1 : leaf u v (u t) t = v t := by simp [leaf, oth]
    have l2 : leaf u v (v t) t = u t := by simp [leaf, oth, n.symm]
    unfold news thrIn
    rw [l1, l2]
    refine add_le_add ?_ ?_
    all_goals
      split_ifs with a1
      · refine Nat.cast_le.2 (card_le_card fun y hy => ?_)
        obtain ⟨y1, y2⟩ := mem_inter.1 hy
        exact mem_filter.2 ⟨y1, (mem_threats.1 y1).2.ne, .inl ⟨a1, y2⟩⟩
      · exact Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hη)
  have h7 : (0 : ℝ) ≤ playedIn u v (rect W₁ B) 0 N := Nat.cast_nonneg _
  have h8 : (0 : ℝ) ≤ pairs ((St N).free ⊓ rect W₁ B) := Nat.cast_nonneg _
  linarith

omit h in
/-- **(L2').** For a set `X` few `w ∈ W` have many neighbours in it. `X` may meet `W`. -/
theorem few_crowd (F : Frame p.q η ε₁ B₀ c₀ a N St u v) (k : ℝ) (W X : Finset V) :
    ((W.filter (Crowds p.q c₀ k N St X)).card : ℝ) * k ≤ 4 * B₀ / (c₀ * p.q) := by
  set W₁ := W.filter (Crowds p.q c₀ k N St X)
  have h1 : (W₁.card : ℝ) * (2 * X.card / (c₀ * p.q) + k) ≤ ∑ w ∈ W₁, ((nbr (St N).maker w ∩ X).card : ℝ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw => (mem_filter.1 hw).2.le
  have h2 : ∑ w ∈ W₁, ((nbr (St N).maker w ∩ X).card : ℝ) =
      (((W₁ ×ˢ X).filter fun e => (St N).maker.Adj e.1 e.2).card : ℝ) := by
    rw [card_filter, sum_product]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext y; rw [mem_inter, mem_nbr, mem_filter]; tauto
  have h3 := F.sparse W₁ X
  rw [← h2] at h3
  have h4 : 2 * ((W₁.card : ℝ) * X.card + 2 * B₀) / (c₀ * p.q) =
      W₁.card * (2 * X.card / (c₀ * p.q)) + 4 * B₀ / (c₀ * p.q) := by ring
  linarith

/-- **The inner leaves.** `x` is the centre, `S²q² = 2|F(x)| + a q²`. A free partner `w` with `T(x,w) ≥ (1 - θ')q` has
at least `(S - θ' - r) q` neighbours in `F(x)`, if `r² ≥ 2ε₁`. -/
theorem inner_ge (F : Frame p.q η ε₁ B₀ c₀ a N St u v) {θ' r Sq : ℝ} (r0 : 0 ≤ r) (hr : 2 * ε₁ ≤ r ^ 2) {x w : V}
    (hS : Sq ^ 2 * (p.q : ℝ) ^ 2 = 2 * (nbr (St N).free x).card + a * (p.q : ℝ) ^ 2)
    (big : (1 - θ') * p.q ≤ numThreats (St N).toPos x w) :
    (Sq - θ' - r) * p.q ≤ ((nbr (St N).maker w ∩ nbr (St N).free x).card : ℝ) := by
  have _ := h
  have h1 := F.free_le N le_rfl x
  have h2 : (deg (St N).toPos x : ℝ) ≤ p.q := by exact_mod_cast F.deg_le N le_rfl x
  have q0 : (0 : ℝ) ≤ p.q := Nat.cast_nonneg _
  have h3 : (threats (St N).toPos x w).card = (nbr (St N).maker w ∩ nbr (St N).free x).card := by
    congr 1; ext y; rw [mem_threats, mem_inter, mem_nbr, mem_nbr]
  have h4 : (threats (St N).toPos w x).card ≤ deg (St N).toPos x := card_le_card fun y hy => by
    simp only [mem_filter, mem_univ, true_and]; exact (mem_threats.1 hy).1
  unfold numThreats at big
  push_cast at big
  rw [h3] at big
  have h4 := (Nat.cast_le (α := ℝ)).2 h4
  have h5 : Sq * p.q ≤ (p.q - deg (St N).toPos x) + r * p.q := by
    have k1 : 0 ≤ (p.q : ℝ) - deg (St N).toPos x := by linarith
    have k2 : 0 ≤ r * p.q := mul_nonneg r0 q0
    refine le_of_sq_le_sq ?_ (add_nonneg k1 k2)
    have k3 := mul_le_mul_of_nonneg_right hr (sq_nonneg (p.q : ℝ))
    have k4 := mul_nonneg k1 k2
    rw [mul_pow, hS]
    nlinarith
  linarith

end run

/-- The frame from `game_link` and `consequences`. -/
theorem frame {n q : ℕ} {η ε c₀ a a' : ℝ} {T : Type} [Fintype T]
    {p : Params (Fin n) ((Finset (Fin n) × Finset (Fin n)) ⊕ T)} (pq : p.q = q) {N : ℕ}
    {St : ℕ → State (Fin n) ((Finset (Fin n) × Finset (Fin n)) ⊕ T)} {u v : ℕ → Fin n} (h : Run p N St u v)
    (C : Counted (q := q) η ε p N St u v) (many : ∀ j < N, c₀ * q ≤ cl q St u v j) (hc : 0 < c₀) (q0 : 0 < q)
    (η0 : 0 ≤ η) (hη : η ≤ 1 / 2) (ha : a * (q : ℝ) ^ 2 = (q : ℝ) ^ 2 - 2 * n) (ha' : a' = a - 2 * ε - 4 * η)
    (pos : 0 < a') (a1 : a' ≤ 1) (step : 1 < 2 * √a' * q) :
    Frame q η (ε + η) (ε * (n : ℝ) ^ 2) c₀ a N St u v := by
  have key := fun t (tN : t ≤ N) => consequences pq h C many hc q0 η0 hη ha ha' pos a1 step tN
  have q0' : (0 : ℝ) < q := by exact_mod_cast q0
  refine ⟨many, fun t tN x => ?_, fun t tN x => ((key t tN).1 x).2, fun A B => C.rect A B 0 N (Nat.zero_le _) le_rfl,
    (key N le_rfl).2⟩
  have h1 := ((key t tN).1 x).1
  have h2 := mul_nonneg (Real.sqrt_nonneg a') q0'.le
  exact (Nat.cast_le (α := ℝ)).1 (by linarith)

end StarGame
