import StarRule

/-!
# Theorem SW1, finite form

All counts are in edges. `s` is the time of the star, `x` its centre, `F = F_s(x)`.
-/

namespace StarTwins

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open RuleR (Answer freeAfter freeAfter_adj oth ends_oth)
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {p : Params} {κ : ℝ}

/-! ### Rectangles and stars as graphs -/

/-- The pairs with one end in `A` and the other in `B`. -/
def rect (A B : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((a ∈ A ∧ b ∈ B) ∨ (b ∈ A ∧ a ∈ B))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma fixed_rect (A B : Finset V) : Fixed (.inr (A, B)) (rect A B) := fun _ _ _ hxy =>
  ⟨fun h => ⟨hxy, h⟩, fun h => h.2⟩

/-- The pairs at `x`. -/
def starAt (x : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (a = x ∨ b = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma fixed_star (x : V) : Fixed (.inl (x, none)) (starAt x) := fun F a b hab => by
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact ⟨hab, .inl h.symm⟩
    · exact ⟨hab, .inr h.symm⟩
  · rintro ⟨-, h | h⟩
    · exact .inl ⟨h.symm, trivial⟩
    · exact .inr ⟨h.symm, trivial⟩

lemma two_pairs (G : SimpleGraph V) :
    2 * pairs G = (univ.filter fun e : V × V => G.Adj e.1 e.2).card := by
  have h1 : pairs G = G.edgeFinset.card := by
    unfold pairs; congr 1; ext e; simp
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges, ← univ_product_univ, card_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext b; simp

lemma pairs_rect_le (A B : Finset V) : pairs (rect A B) ≤ A.card * B.card := by
  have h1 := two_pairs (rect A B)
  have h2 : (univ.filter fun e : V × V => (rect A B).Adj e.1 e.2) ⊆ A ×ˢ B ∪ B ×ˢ A := by
    intro e he
    have he := (mem_filter.1 he).2
    simp only [rect] at he
    simp only [mem_union, mem_product]
    tauto
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [card_product, card_product, Nat.mul_comm B.card] at h3
  omega

/-- Pairs inside `U ⊆ F` count twice here. -/
lemma pairs_rect_add {U F : Finset V} (hU : U ⊆ F) :
    pairs (rect U F) + pairs (rect U U) ≤ U.card * F.card := by
  have h1 := two_pairs (rect U F)
  have h1' := two_pairs (rect U U)
  have h2 : (univ.filter fun e : V × V => (rect U F).Adj e.1 e.2) ⊆ U ×ˢ F ∪ F ×ˢ U := by
    intro e he
    have he := (mem_filter.1 he).2
    simp only [rect] at he
    simp only [mem_union, mem_product]
    tauto
  have h3 : (univ.filter fun e : V × V => (rect U U).Adj e.1 e.2) ⊆ U ×ˢ F ∩ F ×ˢ U := by
    intro e he
    have he := (mem_filter.1 he).2
    simp only [rect] at he
    simp only [mem_inter, mem_product]
    have := @hU e.1; have := @hU e.2; tauto
  have h4 := card_le_card h2
  have h5 := card_le_card h3
  have h6 := card_union_add_card_inter (U ×ˢ F) (F ×ˢ U)
  rw [card_product, card_product, Nat.mul_comm F.card] at h6
  omega

lemma pairs_star_le (x : V) : pairs (starAt x) ≤ Fintype.card V := by
  have : (univ.filter fun e : Sym2 V => e ∈ (starAt x).edgeSet) ⊆ univ.image fun y => s(x, y) := by
    intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he.2 with rfl | rfl
      · exact mem_image_of_mem _ (mem_univ b)
      · rw [Sym2.eq_swap]; exact mem_image_of_mem _ (mem_univ a)
  exact (card_le_card this).trans (card_image_le.trans_eq rfl)

/-- The free partners of `x`. -/
noncomputable def nbr (F : SimpleGraph V) (x : V) : Finset V := univ.filter fun y => F.Adj x y

lemma mem_nbr {F : SimpleGraph V} {x y : V} : y ∈ nbr F x ↔ F.Adj x y := by simp [nbr]

lemma nbr_le_pairs (F : SimpleGraph V) (x : V) : (nbr F x).card ≤ pairs (F ⊓ starAt x) := by
  rw [← card_image_of_injective _ (fun a b h => Sym2.congr_right.1 h : Function.Injective fun y => s(x, y))]
  refine card_le_card fun e he => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.1 he
  rw [mem_nbr] at hy
  simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet]
  exact ⟨hy, hy.ne, .inl rfl⟩

/-! ### Sums over the turns at a vertex -/

/-- The sum of `f t y` over the turns `t < s` at `w`, `y` the other end. -/
noncomputable def atTurns (u v : ℕ → V) (s : ℕ) (w : V) (f : ℕ → V → ℝ) : ℝ :=
  ∑ t ∈ range s, if w = u t ∨ w = v t then f t (oth (u t) (v t) w) else 0

lemma atTurns_succ (u v : ℕ → V) (s : ℕ) (w : V) (f : ℕ → V → ℝ) : atTurns u v (s + 1) w f =
    atTurns u v s w f + if w = u s ∨ w = v s then f s (oth (u s) (v s) w) else 0 := sum_range_succ _ _

lemma atTurns_add (u v : ℕ → V) (s : ℕ) (w : V) (f g : ℕ → V → ℝ) :
    atTurns u v s w (fun t y => f t y + g t y) = atTurns u v s w f + atTurns u v s w g := by
  unfold atTurns
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => by split_ifs <;> simp

lemma atTurns_mul (u v : ℕ → V) (s : ℕ) (w : V) (c : ℝ) (f : ℕ → V → ℝ) :
    atTurns u v s w (fun t y => c * f t y) = c * atTurns u v s w f := by
  unfold atTurns
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by split_ifs <;> simp

lemma atTurns_mono {u v : ℕ → V} {s : ℕ} {w : V} {f g : ℕ → V → ℝ}
    (h : ∀ t < s, (w = u t ∨ w = v t) → f t (oth (u t) (v t) w) ≤ g t (oth (u t) (v t) w)) :
    atTurns u v s w f ≤ atTurns u v s w g :=
  sum_le_sum fun t ht => by
    split_ifs with h1
    · exact h t (mem_range.1 ht) h1
    · exact le_rfl

/-- Summed over `w ∈ U`, a turn counts once for each of its ends in `U`. -/
lemma sum_atTurns {u v : ℕ → V} {s : ℕ} (hne : ∀ t < s, u t ≠ v t) (U : Finset V) (f : V → ℕ → V → ℝ) :
    ∑ w ∈ U, atTurns u v s w (f w) =
      ∑ t ∈ range s, ((if u t ∈ U then f (u t) t (v t) else 0) + if v t ∈ U then f (v t) t (u t) else 0) := by
  unfold atTurns
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have h := hne t (mem_range.1 ht)
  have h1 : ∀ w, (if w = u t ∨ w = v t then f w t (oth (u t) (v t) w) else 0) =
      (if w = u t then f (u t) t (v t) else 0) + if w = v t then f (v t) t (u t) else 0 := by
    intro w
    by_cases h2 : w = u t
    · subst h2; simp [oth, h]
    · by_cases h3 : w = v t
      · subst h3; simp [oth, h2]
      · simp [h2, h3]
  simp only [h1, sum_add_distrib, sum_ite_eq']

namespace Run

variable {N : ℕ} {S : ℕ → State V} {u v : ℕ → V}

lemma ne (h : Run p N S u v) {t : ℕ} (ht : t < N) : u t ≠ v t := (h.turn t ht).free_uv.ne

lemma deg_mono (h : Run p N S u v) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) (w : V) :
    deg (S s).toPos w ≤ deg (S t).toPos w := card_le_card fun y hy => by
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  exact h.maker_le hst ht hy

/-- The turns at `w` run through the leaves of `w`. -/
lemma atTurns_leaves (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (w : V) (g : V → ℝ) :
    atTurns u v s w (fun _ y => g y) = ∑ y ∈ univ.filter (fun y => (S s).maker.Adj w y), g y := by
  induction s with
  | zero => rw [h.start]; simp [atTurns]
  | succ s ih =>
    have hT := (h.turn s hs).answer
    rw [atTurns_succ, ih (by omega)]
    by_cases hw : w = u s ∨ w = v s
    · have e := ends_oth hw
      have h1 : (univ.filter fun y => (S (s + 1)).maker.Adj w y) =
          insert (oth (u s) (v s) w) (univ.filter fun y => (S s).maker.Adj w y) := by
        ext y; simp only [mem_filter, mem_univ, true_and, mem_insert]; exact hT.nbr_end e y
      rw [ite_eq_left hw, h1, sum_insert (by
        simpa using fun h' => h.maker_not_free (by omega) _ _ h' (hT.free_end e)), add_comm]
    · rw [ite_eq_right hw, add_zero]
      refine sum_congr ?_ fun _ _ => rfl
      ext y; simp only [mem_filter, mem_univ, true_and]
      rw [hT.maker_adj]
      refine ⟨.inl, fun a => a.resolve_right fun e => hw ?_⟩
      rcases e with ⟨a, -⟩ | ⟨a, -⟩
      · exact .inl a
      · exact .inr a

/-- The leaves of `w` in `F`. -/
noncomputable def leaves (P : Pos V) (w : V) (F : Finset V) : ℕ := (F.filter fun y => P.maker.Adj w y).card

lemma leaves_univ (P : Pos V) (w : V) : leaves P w univ = deg P w := rfl

lemma atTurns_count (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (w : V) (F : Finset V) :
    atTurns u v s w (fun _ y => if y ∈ F then 1 else 0) = leaves (S s).toPos w F := by
  rw [h.atTurns_leaves hs w (fun y => if y ∈ F then 1 else 0), ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold leaves; congr 2; ext y; simp [and_comm]

/-- The turns of `w` with a partner in `F`, in the order of time. -/
lemma atTurns_order (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (w : V) (F : Finset V) (g : ℕ → ℝ) :
    atTurns u v s w (fun t y => if y ∈ F then g (leaves (S t).toPos w F) else 0) =
      ∑ k ∈ range (leaves (S s).toPos w F), g k := by
  induction s with
  | zero => rw [h.start]; simp [atTurns, leaves]
  | succ s ih =>
    have hT := (h.turn s hs).answer
    rw [atTurns_succ, ih (by omega)]
    by_cases hw : w = u s ∨ w = v s
    · have e := ends_oth hw
      rw [ite_eq_left hw]
      by_cases hF : oth (u s) (v s) w ∈ F
      · have h1 : (F.filter fun y => (S (s + 1)).maker.Adj w y) =
            insert (oth (u s) (v s) w) (F.filter fun y => (S s).maker.Adj w y) := by
          ext y; simp only [mem_filter, mem_insert, hT.nbr_end e y]
          constructor
          · rintro ⟨a, b | b⟩
            · exact .inl b
            · exact .inr ⟨a, b⟩
          · rintro (rfl | ⟨a, b⟩)
            · exact ⟨hF, .inl rfl⟩
            · exact ⟨a, .inr b⟩
        have h2 : leaves (S (s + 1)).toPos w F = leaves (S s).toPos w F + 1 := by
          unfold leaves
          rw [h1, card_insert_of_notMem]
          simpa using fun _ h' => h.maker_not_free (by omega) _ _ h' (hT.free_end e)
        rw [ite_eq_left hF, h2, sum_range_succ]
      · have h2 : leaves (S (s + 1)).toPos w F = leaves (S s).toPos w F := by
          unfold leaves
          congr 1; ext y; simp only [mem_filter, hT.nbr_end e y]
          refine ⟨fun a => ⟨a.1, a.2.resolve_left fun b => hF (b ▸ a.1)⟩, fun a => ⟨a.1, .inr a.2⟩⟩
        rw [ite_eq_right hF, h2, add_zero]
    · have h2 : leaves (S (s + 1)).toPos w F = leaves (S s).toPos w F := by
        unfold leaves
        congr 1; ext y; simp only [mem_filter]
        rw [hT.maker_adj]
        refine ⟨fun a => ⟨a.1, a.2.resolve_right fun e => hw ?_⟩, fun a => ⟨a.1, .inl a.2⟩⟩
        rcases e with ⟨a, -⟩ | ⟨a, -⟩
        · exact .inl a
        · exact .inr a
      rw [ite_eq_right hw, h2, add_zero]

/-- The claims after the threats in turn `t`. -/
noncomputable def cl (p : Params) (S : ℕ → State V) (u v : ℕ → V) (t : ℕ) : ℕ := left p (S t).toPos (u t) (v t)

/-- The threats at `a` inside `K`, when Maker plays `ab` in turn `t`. -/
noncomputable def thr (S : ℕ → State V) (t : ℕ) (a b : V) (K : V → Prop) : ℕ :=
  ((threats (S t).toPos a b).filter K).card

lemma thr_mono {t : ℕ} {a b : V} {K K' : V → Prop} (h : ∀ w ∈ threats (S t).toPos a b, K w → K' w) :
    thr S t a b K ≤ thr S t a b K' := card_le_card fun w hw =>
  mem_filter.2 ⟨(mem_filter.1 hw).1, h w (mem_filter.1 hw).1 (mem_filter.1 hw).2⟩

/-- **The room of a fixed test.** The sum of `c - e + (threats in the test)` over the turns whose pair lies in
the test is at most the number of its pairs plus the queue at the end. -/
theorem room (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) {τ : Test V} {K : SimpleGraph V} (hK : Fixed τ K) :
    ∑ t ∈ range s, (if K.Adj (u t) (v t) then ((cl p S u v t : ℝ) - p.e + thr S t (u t) (v t) (K.Adj (u t)) +
      thr S t (v t) (u t) (K.Adj (v t))) else 0) + pairs ((S s).free ⊓ K) ≤ pairs K + (S s).queue τ := by
  induction s with
  | zero => rw [h.start]; simp
  | succ s ih =>
    have ih := ih (by omega)
    have hT := h.turn s hs
    have h1 := chain_room hT.chain hK
    have h2 := pairs_after (S s).toPos hT.free_uv K
    simp only [raised, hK _ _ _ hT.free_uv.ne] at h1
    rw [sum_range_succ]
    have h3 : (if K.Adj (u s) (v s) then ((cl p S u v s : ℝ) - p.e + thr S s (u s) (v s) (K.Adj (u s)) +
        thr S s (v s) (u s) (K.Adj (v s))) else 0) + pairs ((S (s + 1)).free ⊓ K) + (S s).queue τ ≤
          pairs ((S s).free ⊓ K) + (S (s + 1)).queue τ := by
      unfold thr cl
      by_cases h4 : K.Adj (u s) (v s)
      · rw [ite_eq_left h4] at h1 h2 ⊢
        have h5 : (left p (S s).toPos (u s) (v s) : ℝ) ≤
          (left p (S s).toPos (u s) (v s) - p.e : ℕ) + p.e := by exact_mod_cast (by omega)
        have h1' := (Nat.cast_le (α := ℝ)).2 h1
        have h2' := congrArg (Nat.cast (R := ℝ)) h2
        push_cast at h1' h2'
        linarith
      · rw [ite_eq_right h4] at h1 h2 ⊢
        have h1' := (Nat.cast_le (α := ℝ)).2 h1
        have h2' := congrArg (Nat.cast (R := ℝ)) h2
        push_cast at h1' h2'
        have := Nat.cast_nonneg (α := ℝ)
          ((threats (S s).toPos (u s) (v s)).filter fun w => K.Adj (u s) w).card
        have := Nat.cast_nonneg (α := ℝ)
          ((threats (S s).toPos (v s) (u s)).filter fun w => K.Adj (v s) w).card
        linarith
    linarith

/-- In a turn at `w` with other end `y`: `q = c + (threats at w) + (threats at y)`, and the latter are at most
`d(w)`. -/
lemma split (h : Run p N S u v) {t : ℕ} (ht : t < N) {w : V} (hw : w = u t ∨ w = v t) (K : V → Prop) :
    (p.q : ℝ) ≤ cl p S u v t + thr S t w (oth (u t) (v t) w) K + thr S t w (oth (u t) (v t) w) (fun y => ¬ K y) +
      deg (S t).toPos w := by
  have hT := h.turn t ht
  have h1 := hT.answer.numThreats_end (ends_oth hw)
  have h2 : (threats (S t).toPos (oth (u t) (v t) w) w).card ≤ deg (S t).toPos w := card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and]
    exact (mem_threats.1 hz).1
  have h3 := hT.enough
  have h4 : ((threats (S t).toPos w (oth (u t) (v t) w)).filter K).card +
      ((threats (S t).toPos w (oth (u t) (v t) w)).filter fun y => ¬ K y).card = _ :=
    card_filter_add_card_filter_not _
  have h5 : p.q ≤ cl p S u v t + thr S t w (oth (u t) (v t) w) K +
      thr S t w (oth (u t) (v t) w) (fun y => ¬ K y) + deg (S t).toPos w := by
    have e1 : ((threats (S t).toPos w (oth (u t) (v t) w)).filter fun y => ¬ K y).card =
      thr S t w (oth (u t) (v t) w) (fun y => ¬ K y) := by unfold thr; congr!
    rw [e1] at h4
    unfold cl left
    unfold thr at h4 ⊢
    omega
  exact_mod_cast h5

lemma sum_deg (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (w : V) (g : ℕ → ℝ) :
    atTurns u v s w (fun t _ => g (deg (S t).toPos w)) = ∑ k ∈ range (deg (S s).toPos w), g k := by
  have := h.atTurns_order hs w univ g
  simpa only [mem_univ, ite_true, leaves_univ] using this

lemma sum_q (q : ℝ) (d : ℕ) : ∑ k ∈ range d, (q - k) = q * d - (d : ℝ) ^ 2 / 2 + d / 2 := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **The row of a vertex:** `|F(w)| + q d - d² / 2 ≤ n + Q(w, ∗) + d e`. -/
theorem deficit_le (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (w : V) :
    ((nbr (S s).free w).card : ℝ) + p.q * deg (S s).toPos w - (deg (S s).toPos w : ℝ) ^ 2 / 2 ≤
      Fintype.card V + (S s).queue (.inl (w, none)) + deg (S s).toPos w * p.e := by
  have h1 := h.room hs (fixed_star w)
  have h2 : atTurns u v s w (fun t _ => ((p.q : ℝ) - p.e) - deg (S t).toPos w) ≤
      ∑ t ∈ range s, (if (starAt w).Adj (u t) (v t) then ((cl p S u v t : ℝ) - p.e +
        thr S t (u t) (v t) ((starAt w).Adj (u t)) + thr S t (v t) (u t) ((starAt w).Adj (v t))) else 0) := by
    refine sum_le_sum fun t ht => ?_
    have ht' : t < N := (mem_range.1 ht).trans_le hs
    have hne := h.ne ht'
    by_cases hw : w = u t ∨ w = v t
    · have h3 := h.split ht' hw (fun y => (starAt w).Adj w y)
      have h4 : thr S t w (oth (u t) (v t) w) (fun y => ¬ (starAt w).Adj w y) = 0 := by
        refine Nat.le_zero.1 ((thr_mono (K' := fun _ => False) fun y hy a =>
          a ⟨(mem_threats.1 hy).2.ne, .inl rfl⟩).trans_eq ?_)
        simp [thr]
      have h5 : (starAt w).Adj (u t) (v t) := ⟨hne, hw.imp Eq.symm Eq.symm⟩
      rw [ite_eq_left hw, ite_eq_left h5]
      rw [h4, Nat.cast_zero, add_zero] at h3
      rcases hw with rfl | rfl
      · have : oth (u t) (v t) (u t) = v t := by simp [oth]
        rw [this] at h3
        have := Nat.cast_nonneg (α := ℝ) (thr S t (v t) (u t) ((starAt (u t)).Adj (v t)))
        linarith
      · have : oth (u t) (v t) (v t) = u t := by simp [oth, hne.symm]
        rw [this] at h3
        have := Nat.cast_nonneg (α := ℝ) (thr S t (u t) (v t) ((starAt (v t)).Adj (u t)))
        linarith
    · have h5 : ¬ (starAt w).Adj (u t) (v t) := fun a => hw (a.2.imp Eq.symm Eq.symm)
      rw [ite_eq_right hw, ite_eq_right h5]
  rw [h.sum_deg hs w (fun k => ((p.q : ℝ) - p.e) - k), sum_q] at h2
  have h3 : ((nbr (S s).free w).card : ℝ) ≤ pairs ((S s).free ⊓ starAt w) := by
    exact_mod_cast nbr_le_pairs _ _
  have h4 : (pairs (starAt w) : ℝ) ≤ Fintype.card V := by exact_mod_cast pairs_star_le w
  have : (0 : ℝ) ≤ deg (S s).toPos w := Nat.cast_nonneg _
  linarith

/-- A vertex with a free partner has degree at most `q`. -/
lemma deg_le (h : Run p N S u v) {Y : ℝ} (hY : ∀ t ≤ N, ∀ r, ((S t).queue (.inl r) : ℝ) ≤ Y)
    (hn : 2 * (Fintype.card V + Y + (p.q + 1) * p.e) < (p.q : ℝ) ^ 2 - 1) {t : ℕ} (ht : t ≤ N) {x y : V}
    (hf : (S t).free.Adj x y) : deg (S t).toPos x ≤ p.q := by
  induction t with
  | zero => rw [h.start]; simp [deg]
  | succ t ih =>
    have hT := (h.turn t ht).answer
    have ih := ih (by omega) (hT.free_le hf)
    by_contra hc
    have h1 : deg (S (t + 1)).toPos x = p.q + 1 := by
      by_cases hx : x = u t ∨ x = v t
      · have := hT.deg_end (h.maker_not_free (by omega)) (ends_oth hx); omega
      · have := hT.deg_other (fun a => hx (.inl a)) fun a => hx (.inr a); omega
    have h2 := h.deficit_le ht x
    rw [h1] at h2
    push_cast at h2
    have h3 := hY _ ht (x, none)
    nlinarith [Nat.cast_nonneg (α := ℝ) (nbr (S (t + 1)).free x).card]

/-! ### The star -/

/-- `B_z` for a run. -/
noncomputable def Bz (p : Params) (S : ℕ → State V) (u v : ℕ → V) (s : ℕ) (x z : V) : ℝ :=
  atTurns u v s z fun t y => cost p.q (S s).free x z (S t).toPos y

/-- A pair that is free at time `s` isn't played before `s`, and isn't closed by a threat before `s`. -/
lemma not_threat (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) {t : ℕ} (ht : t < s) {x a b : V}
    (e : Ends (u t) (v t) a b) (ha : (S s).free.Adj x a) : b ≠ x ∧ x ∉ threats (S t).toPos a b := by
  have hT := (h.turn t (by omega)).answer
  have h1 := freeAfter_adj (hT.le (h.free_le (Nat.succ_le_of_lt ht) hs ha.symm))
  exact ⟨fun hb => h1.2.1 (hb ▸ e), h1.2.2 b e⟩

/-- **Steps 1 and 2 of SW1.** What a leaf `z` closes against the part outside `F(x)`. -/
lemma leaf (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (x z : V) :
    (p.q : ℝ) * deg (S s).toPos z - (deg (S s).toPos z : ℝ) ^ 2 / 2 - Bz p S u v s x z ≤
      atTurns u v s z fun t y => if y ∈ nbr (S s).free x then 0 else
        (cl p S u v t : ℝ) + thr S t z y (fun a => ¬ (S s).free.Adj x a) := by
  have h1 := h.sum_deg hs z (fun k => (p.q : ℝ) - k)
  rw [sum_q] at h1
  have h2 : atTurns u v s z (fun t _ => (p.q : ℝ) - deg (S t).toPos z) ≤ atTurns u v s z fun t y =>
      cost p.q (S s).free x z (S t).toPos y + if y ∈ nbr (S s).free x then 0 else
        (cl p S u v t : ℝ) + thr S t z y (fun a => ¬ (S s).free.Adj x a) := by
    refine atTurns_mono fun t ht hz => ?_
    have h3 := h.split (by omega) hz (fun a => (S s).free.Adj x a)
    unfold cost
    by_cases h4 : (S s).free.Adj x (oth (u t) (v t) z)
    · simp [mem_nbr, h4]
    · rw [ite_eq_right h4, ite_eq_right (by rwa [mem_nbr])]
      unfold thr at h3 ⊢
      linarith
  rw [atTurns_add] at h2
  have : (0 : ℝ) ≤ deg (S s).toPos z := Nat.cast_nonneg _
  unfold Bz
  linarith

/-- **Step 3 of SW1,** summed over any set `H` of leaves. -/
theorem leaves_le (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (hc : ∀ t < s, p.e ≤ cl p S u v t) {Z : ℝ}
    (hZ : ∀ R, ((S s).queue (.inr R) : ℝ) ≤ Z) (x : V) {H : Finset V} (hH : H ⊆ nbr (S s).free x) :
    ∑ z ∈ H, ((p.q : ℝ) * deg (S s).toPos z - (deg (S s).toPos z : ℝ) ^ 2 / 2 - Bz p S u v s x z -
      p.e * deg (S s).toPos z) ≤ H.card * ((Fintype.card V : ℝ) - (nbr (S s).free x).card) + Z := by
  set F := nbr (S s).free x with hF
  set C := univ \ F with hC
  have h1 := h.room hs (fixed_rect H C)
  have h2 : ∑ z ∈ H, ((p.q : ℝ) * deg (S s).toPos z - (deg (S s).toPos z : ℝ) ^ 2 / 2 - Bz p S u v s x z -
      p.e * deg (S s).toPos z) ≤ ∑ z ∈ H, atTurns u v s z fun t y => if y ∈ F then 0 else
        (cl p S u v t : ℝ) - p.e + thr S t z y (fun a => a ∈ C) := by
    refine sum_le_sum fun z hz => ?_
    have h3 := h.leaf hs x z
    have h4 := h.sum_deg hs z (fun _ => (p.e : ℝ))
    rw [sum_const, card_range, nsmul_eq_mul] at h4
    have h5 : atTurns u v s z (fun t y => if y ∈ F then 0 else
        (cl p S u v t : ℝ) + thr S t z y (fun a => ¬ (S s).free.Adj x a)) ≤
        atTurns u v s z (fun t y => (if y ∈ F then 0 else
          (cl p S u v t : ℝ) - p.e + thr S t z y (fun a => a ∈ C)) + p.e) := by
      refine atTurns_mono fun t ht hz => ?_
      split_ifs
      · simp
      · have : thr S t z (oth (u t) (v t) z) (fun a => ¬ (S s).free.Adj x a) =
          thr S t z (oth (u t) (v t) z) (fun a => a ∈ C) := by
          unfold thr; congr 1; ext a; simp only [mem_filter, hC, hF, mem_nbr, mem_sdiff, mem_univ, true_and]
        rw [this]; linarith
    rw [atTurns_add] at h5
    linarith
  rw [sum_atTurns (fun t ht => h.ne (by omega)) H] at h2
  have h3 : ∀ t ∈ range s, ((if u t ∈ H then (if v t ∈ F then 0 else
        (cl p S u v t : ℝ) - p.e + thr S t (u t) (v t) (fun a => a ∈ C)) else 0) +
      if v t ∈ H then (if u t ∈ F then 0 else
        (cl p S u v t : ℝ) - p.e + thr S t (v t) (u t) (fun a => a ∈ C)) else 0) ≤
      if (rect H C).Adj (u t) (v t) then ((cl p S u v t : ℝ) - p.e +
        thr S t (u t) (v t) ((rect H C).Adj (u t)) + thr S t (v t) (u t) ((rect H C).Adj (v t))) else 0 := by
    intro t ht
    have ht := mem_range.1 ht
    have hne := h.ne (show t < N by omega)
    have hc' : (p.e : ℝ) ≤ cl p S u v t := by exact_mod_cast hc t ht
    have key : ∀ a b, a ∈ H → thr S t a b (fun a => a ∈ C) ≤ thr S t a b ((rect H C).Adj a) := by
      intro a b ha
      exact thr_mono fun w hw hC => ⟨(mem_threats.1 hw).2.ne, .inl ⟨ha, hC⟩⟩
    have p1 := Nat.cast_nonneg (α := ℝ) (thr S t (u t) (v t) ((rect H C).Adj (u t)))
    have p2 := Nat.cast_nonneg (α := ℝ) (thr S t (v t) (u t) ((rect H C).Adj (v t)))
    by_cases h1 : u t ∈ H ∧ v t ∉ F
    · have h4 : v t ∉ H := fun a => h1.2 (hH a)
      have h5 : (rect H C).Adj (u t) (v t) := ⟨hne, .inl ⟨h1.1, by simp [hC, h1.2]⟩⟩
      have h6 := (Nat.cast_le (α := ℝ)).2 (key (u t) (v t) h1.1)
      rw [ite_eq_left h1.1, ite_eq_right h1.2, ite_eq_right h4, ite_eq_left h5]
      linarith
    · by_cases h2 : v t ∈ H ∧ u t ∉ F
      · have h4 : u t ∉ H := fun a => h2.2 (hH a)
        have h5 : (rect H C).Adj (u t) (v t) := ⟨hne, .inr ⟨h2.1, by simp [hC, h2.2]⟩⟩
        have h6 := (Nat.cast_le (α := ℝ)).2 (key (v t) (u t) h2.1)
        rw [ite_eq_right h4, ite_eq_left h2.1, ite_eq_right h2.2, ite_eq_left h5]
        linarith
      · have e1 : (if u t ∈ H then (if v t ∈ F then 0 else
            (cl p S u v t : ℝ) - p.e + thr S t (u t) (v t) (fun a => a ∈ C)) else 0) = 0 := by
          split_ifs with a b
          · rfl
          · exact absurd ⟨a, b⟩ h1
          · rfl
        have e2 : (if v t ∈ H then (if u t ∈ F then 0 else
            (cl p S u v t : ℝ) - p.e + thr S t (v t) (u t) (fun a => a ∈ C)) else 0) = 0 := by
          split_ifs with a b
          · rfl
          · exact absurd ⟨a, b⟩ h2
          · rfl
        rw [e1, e2, add_zero]
        split_ifs
        · linarith
        · exact le_rfl
  have h4 := h2.trans (sum_le_sum h3)
  have h5 : (pairs (rect H C) : ℝ) ≤ H.card * C.card := by exact_mod_cast pairs_rect_le H C
  have h6 : (C.card : ℝ) = Fintype.card V - F.card := by
    rw [hC, card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _)]
  have h7 := hZ (H, C)
  have : (0 : ℝ) ≤ pairs ((S s).free ⊓ rect H C) := Nat.cast_nonneg _
  rw [h6] at h5
  linarith

/-- **Step 5 of SW1.** The claims and the threats inside `F(x)` in the turns between `U ⊆ F(x)` and `F(x)`. A
pair inside `U` counts at both of its ends. -/
theorem partners_le (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (hc : ∀ t < s, p.e ≤ cl p S u v t) {Z : ℝ}
    (hZ : ∀ R, ((S s).queue (.inr R) : ℝ) ≤ Z) (x : V) {U : Finset V} (hU : U ⊆ nbr (S s).free x) :
    ∑ w ∈ U, (atTurns u v s w fun t y => if y ∈ nbr (S s).free x then
        (cl p S u v t : ℝ) - p.e + thr S t w y (fun a => a ∈ nbr (S s).free x) else 0) ≤
      U.card * (nbr (S s).free x).card + 2 * Z := by
  set F := nbr (S s).free x with hF
  have h1 := h.room hs (fixed_rect U F)
  have h2 := h.room hs (fixed_rect U U)
  rw [sum_atTurns (fun t ht => h.ne (by omega)) U]
  have h3 : ∀ t ∈ range s, ((if u t ∈ U then (if v t ∈ F then
        (cl p S u v t : ℝ) - p.e + thr S t (u t) (v t) (fun a => a ∈ F) else 0) else 0) +
      if v t ∈ U then (if u t ∈ F then
        (cl p S u v t : ℝ) - p.e + thr S t (v t) (u t) (fun a => a ∈ F) else 0) else 0) ≤
      (if (rect U F).Adj (u t) (v t) then ((cl p S u v t : ℝ) - p.e +
        thr S t (u t) (v t) ((rect U F).Adj (u t)) + thr S t (v t) (u t) ((rect U F).Adj (v t))) else 0) +
      if (rect U U).Adj (u t) (v t) then ((cl p S u v t : ℝ) - p.e +
        thr S t (u t) (v t) ((rect U U).Adj (u t)) + thr S t (v t) (u t) ((rect U U).Adj (v t))) else 0 := by
    intro t ht
    have ht := mem_range.1 ht
    have hne := h.ne (show t < N by omega)
    have hc' : (p.e : ℝ) ≤ cl p S u v t := by exact_mod_cast hc t ht
    have key : ∀ a b, a ∈ U → (thr S t a b (fun a => a ∈ F) : ℝ) ≤ thr S t a b ((rect U F).Adj a) := by
      intro a b ha
      exact Nat.cast_le.2 (thr_mono fun w hw hC => ⟨(mem_threats.1 hw).2.ne, .inl ⟨ha, hC⟩⟩)
    have p1 := Nat.cast_nonneg (α := ℝ) (thr S t (u t) (v t) ((rect U F).Adj (u t)))
    have p2 := Nat.cast_nonneg (α := ℝ) (thr S t (v t) (u t) ((rect U F).Adj (v t)))
    have p3 := Nat.cast_nonneg (α := ℝ) (thr S t (u t) (v t) ((rect U U).Adj (u t)))
    have p4 := Nat.cast_nonneg (α := ℝ) (thr S t (v t) (u t) ((rect U U).Adj (v t)))
    by_cases a1 : u t ∈ U <;> by_cases a2 : v t ∈ U
    · have b1 : (rect U F).Adj (u t) (v t) := ⟨hne, .inl ⟨a1, hU a2⟩⟩
      have b2 : (rect U U).Adj (u t) (v t) := ⟨hne, .inl ⟨a1, a2⟩⟩
      rw [ite_eq_left a1, ite_eq_left a2, ite_eq_left (hU a1), ite_eq_left (hU a2), ite_eq_left b1,
        ite_eq_left b2]
      linarith [key (u t) (v t) a1, key (v t) (u t) a2]
    · have b2 : ¬ (rect U U).Adj (u t) (v t) := fun a => a.2.elim (fun a => a2 a.2) fun a => a2 a.1
      rw [ite_eq_left a1, ite_eq_right a2, ite_eq_right b2, add_zero, add_zero]
      by_cases a3 : v t ∈ F
      · have b1 : (rect U F).Adj (u t) (v t) := ⟨hne, .inl ⟨a1, a3⟩⟩
        rw [ite_eq_left a3, ite_eq_left b1]
        linarith [key (u t) (v t) a1]
      · rw [ite_eq_right a3]; split_ifs <;> linarith
    · have b2 : ¬ (rect U U).Adj (u t) (v t) := fun a => a.2.elim (fun a => a1 a.1) fun a => a1 a.2
      rw [ite_eq_right a1, ite_eq_left a2, ite_eq_right b2, zero_add, add_zero]
      by_cases a3 : u t ∈ F
      · have b1 : (rect U F).Adj (u t) (v t) := ⟨hne, .inr ⟨a2, a3⟩⟩
        rw [ite_eq_left a3, ite_eq_left b1]
        linarith [key (v t) (u t) a2]
      · rw [ite_eq_right a3]; split_ifs <;> linarith
    · rw [ite_eq_right a1, ite_eq_right a2]; split_ifs <;> linarith
  have h4 := (sum_le_sum h3).trans_eq sum_add_distrib
  have h5 : (pairs (rect U F) : ℝ) + pairs (rect U U) ≤ U.card * F.card := by
    exact_mod_cast pairs_rect_add hU
  have h6 := hZ (U, F)
  have h7 := hZ (U, U)
  have : (0 : ℝ) ≤ pairs ((S s).free ⊓ rect U F) := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ pairs ((S s).free ⊓ rect U U) := Nat.cast_nonneg _
  linarith

/-- **Few edges to a small set** (point 3 of section 1 of the note). -/
theorem edges_le (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) {G : ℝ} (hG : 0 ≤ G)
    (hc : ∀ t < s, G ≤ (cl p S u v t : ℝ) - p.e) {Z : ℝ} (hZ : ∀ R, ((S s).queue (.inr R) : ℝ) ≤ Z)
    (U H : Finset V) : G * ∑ w ∈ U, (leaves (S s).toPos w H : ℝ) ≤ 2 * (U.card * H.card + Z) := by
  have h1 := h.room hs (fixed_rect U H)
  have h2 : ∑ w ∈ U, (leaves (S s).toPos w H : ℝ) =
      ∑ w ∈ U, atTurns u v s w (fun _ y => if y ∈ H then 1 else 0) :=
    sum_congr rfl fun w _ => (h.atTurns_count hs w H).symm
  rw [h2, sum_atTurns (fun t ht => h.ne (by omega)) U, mul_sum]
  have h3 : ∀ t ∈ range s, G * ((if u t ∈ U then (if v t ∈ H then (1 : ℝ) else 0) else 0) +
      if v t ∈ U then (if u t ∈ H then (1 : ℝ) else 0) else 0) ≤
      2 * if (rect U H).Adj (u t) (v t) then ((cl p S u v t : ℝ) - p.e +
        thr S t (u t) (v t) ((rect U H).Adj (u t)) + thr S t (v t) (u t) ((rect U H).Adj (v t))) else 0 := by
    intro t ht
    have ht := mem_range.1 ht
    have hne := h.ne (show t < N by omega)
    have hc' := hc t ht
    have p1 := Nat.cast_nonneg (α := ℝ) (thr S t (u t) (v t) ((rect U H).Adj (u t)))
    have p2 := Nat.cast_nonneg (α := ℝ) (thr S t (v t) (u t) ((rect U H).Adj (v t)))
    by_cases b : (rect U H).Adj (u t) (v t)
    · rw [ite_eq_left b]
      have : ((if u t ∈ U then (if v t ∈ H then (1 : ℝ) else 0) else 0) +
        if v t ∈ U then (if u t ∈ H then (1 : ℝ) else 0) else 0) ≤ 2 := by split_ifs <;> norm_num
      nlinarith
    · rw [ite_eq_right b]
      have e1 : (if u t ∈ U then (if v t ∈ H then (1 : ℝ) else 0) else 0) = 0 := by
        split_ifs with a c
        · exact absurd ⟨hne, .inl ⟨a, c⟩⟩ b
        · rfl
        · rfl
      have e2 : (if v t ∈ U then (if u t ∈ H then (1 : ℝ) else 0) else 0) = 0 := by
        split_ifs with a c
        · exact absurd ⟨hne, .inr ⟨a, c⟩⟩ b
        · rfl
        · rfl
      rw [e1, e2]; simp
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum]
  have h5 : (pairs (rect U H) : ℝ) ≤ U.card * H.card := by exact_mod_cast pairs_rect_le U H
  have h6 := hZ (U, H)
  have : (0 : ℝ) ≤ pairs ((S s).free ⊓ rect U H) := Nat.cast_nonneg _
  linarith

/-! ### SW1 -/

/-- `S_z` in edges: `√(2 |F| + q² - 2 n - 2 B_z)`, or `0`. (`q² - 2 n` is `a q²` of the note.) -/
noncomputable def Sz (p : Params) (S : ℕ → State V) (u v : ℕ → V) (s : ℕ) (x z : V) : ℝ :=
  √(2 * (nbr (S s).free x).card + (p.q : ℝ) ^ 2 - 2 * Fintype.card V - 2 * Bz p S u v s x z)

/-- The sum of `(S_z - δ_w - k)⁺` over the leaves `z` of `w` in `F(x)`, `k = 0, 1, …` in the order of time. -/
noncomputable def Xw (p : Params) (S : ℕ → State V) (u v : ℕ → V) (s : ℕ) (x w : V) : ℝ :=
  atTurns u v s w fun t y => if y ∈ nbr (S s).free x then
    max 0 (Sz p S u v s x y - outer (S s).toPos x w - leaves (S t).toPos w (nbr (S s).free x)) else 0

/-- The bad leaves: `d(z) > q - S_z + ω`. -/
noncomputable def bad (p : Params) (S : ℕ → State V) (u v : ℕ → V) (s : ℕ) (x : V) (ω : ℝ) : Finset V :=
  (nbr (S s).free x).filter fun z => (p.q : ℝ) - Sz p S u v s x z + ω < deg (S s).toPos z

lemma Bz_nonneg {s : ℕ} {x z : V} (hd : ∀ t ≤ s, deg (S t).toPos z ≤ p.q) : 0 ≤ Bz p S u v s x z := by
  unfold Bz atTurns
  refine sum_nonneg fun t ht => ?_
  split_ifs
  · beta_reduce
    unfold cost
    split_ifs
    · rw [sub_nonneg]; exact_mod_cast hd t (mem_range.1 ht).le
    · positivity
  · exact le_rfl

/-- **Bad leaves are few.** -/
theorem bad_le (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (hc : ∀ t < s, p.e ≤ cl p S u v t) {Z : ℝ}
    (hZ : ∀ R, ((S s).queue (.inr R) : ℝ) ≤ Z) (x : V) {ω : ℝ} (hω : 0 ≤ ω)
    (hd : ∀ z ∈ nbr (S s).free x, deg (S s).toPos z ≤ p.q) :
    (bad p S u v s x ω).card * (ω ^ 2 / 2 - p.e * p.q) ≤ Z := by
  have h1 := h.leaves_le hs hc hZ x (H := bad p S u v s x ω) (filter_subset _ _)
  have h2 : ∀ z ∈ bad p S u v s x ω, ((Fintype.card V : ℝ) - (nbr (S s).free x).card) +
      (ω ^ 2 / 2 - p.e * p.q) ≤ (p.q : ℝ) * deg (S s).toPos z - (deg (S s).toPos z : ℝ) ^ 2 / 2 -
        Bz p S u v s x z - p.e * deg (S s).toPos z := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    have hdq : (deg (S s).toPos z : ℝ) ≤ p.q := by exact_mod_cast hd z hz1
    have h3 : ω < Sz p S u v s x z := by linarith
    have h4 : 0 < Sz p S u v s x z := by linarith
    have h5 := Real.sq_sqrt (Real.sqrt_pos.1 h4).le
    change Sz p S u v s x z ^ 2 = _ at h5
    have h6 := mul_le_mul_of_nonneg_left hdq (Nat.cast_nonneg (α := ℝ) p.e)
    generalize Sz p S u v s x z = R at *
    have h7 : ((p.q : ℝ) - deg (S s).toPos z) ^ 2 ≤ (R - ω) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have h3 := card_nsmul_le_sum _ _ _ h2
  rw [nsmul_eq_mul] at h3
  linarith

/-- **SW1, one turn (step 4).** -/
lemma turn_ge (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (x : V) {ω : ℝ} (hω : 0 ≤ ω)
    (hS : ∀ z ∈ nbr (S s).free x, Sz p S u v s x z ≤ p.q) {t : ℕ} (ht : t < s) {w : V}
    (hw : w = u t ∨ w = v t) (hy : oth (u t) (v t) w ∈ nbr (S s).free x) :
    max 0 (Sz p S u v s x (oth (u t) (v t) w) - outer (S s).toPos x w -
        leaves (S t).toPos w (nbr (S s).free x)) ≤
      (cl p S u v t : ℝ) + thr S t w (oth (u t) (v t) w) (fun a => a ∈ nbr (S s).free x) + ω +
        p.q * if oth (u t) (v t) w ∈ bad p S u v s x ω then 1 else 0 := by
  set y := oth (u t) (v t) w with hydef
  have c0 := Nat.cast_nonneg (α := ℝ) (cl p S u v t)
  have t0 := Nat.cast_nonneg (α := ℝ) (thr S t w y (fun a => a ∈ nbr (S s).free x))
  have o0 := Nat.cast_nonneg (α := ℝ) (outer (S s).toPos x w)
  have l0 := Nat.cast_nonneg (α := ℝ) (leaves (S t).toPos w (nbr (S s).free x))
  by_cases hb : y ∈ bad p S u v s x ω
  · rw [ite_eq_left hb]
    exact max_le (by positivity) (by linarith [hS y hy])
  · rw [ite_eq_right hb, mul_zero, add_zero]
    refine max_le (by positivity) ?_
    have h1 := h.split (show t < N by omega) hw (fun a => a ∈ nbr (S s).free x)
    have h2 : (deg (S s).toPos y : ℝ) ≤ p.q - Sz p S u v s x y + ω := by
      by_contra hc
      exact hb (mem_filter.2 ⟨hy, not_le.1 hc⟩)
    have h3 : (thr S t w y (fun a => ¬ a ∈ nbr (S s).free x) : ℝ) ≤ deg (S s).toPos y := by
      refine Nat.cast_le.2 (card_le_card fun a ha => ?_)
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact h.maker_le ht.le hs (mem_threats.1 ha.1).1
    have h4 : (deg (S t).toPos w : ℝ) ≤ leaves (S t).toPos w (nbr (S s).free x) + outer (S s).toPos x w := by
      have : (univ.filter fun a => (S t).maker.Adj w a) ⊆
          ((nbr (S s).free x).filter fun a => (S t).maker.Adj w a) ∪
            univ.filter fun a => (S s).maker.Adj w a ∧ ¬ (S s).free.Adj x a := by
        intro a ha
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_nbr] at ha ⊢
        by_cases hf : (S s).free.Adj x a
        · exact .inl ⟨hf, ha⟩
        · exact .inr ⟨h.maker_le ht.le hs ha, hf⟩
      exact_mod_cast (card_le_card this).trans (card_union_le _ _)
    linarith

/-- **Theorem SW1, finite form,** summed over any set `U` of free partners of the centre `x`. -/
theorem sw1 (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) (hc : ∀ t < s, p.e ≤ cl p S u v t) {Z : ℝ}
    (hZ : ∀ R, ((S s).queue (.inr R) : ℝ) ≤ Z) (x : V) {ω : ℝ} (hω : 0 ≤ ω)
    (hd : ∀ t ≤ s, ∀ z ∈ nbr (S s).free x, deg (S t).toPos z ≤ p.q) {U : Finset V}
    (hU : U ⊆ nbr (S s).free x) : ∑ w ∈ U, Xw p S u v s x w ≤
      U.card * ((nbr (S s).free x).card + (p.e + ω) * p.q) + 2 * Z +
        p.q * ∑ w ∈ U, (leaves (S s).toPos w (bad p S u v s x ω) : ℝ) := by
  have h1 := h.partners_le hs hc hZ x hU
  have hF : 2 * ((nbr (S s).free x).card : ℝ) ≤ 2 * Fintype.card V := by
    have : ((nbr (S s).free x).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    linarith
  have hS : ∀ z ∈ nbr (S s).free x, Sz p S u v s x z ≤ p.q := by
    intro z hz
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    linarith [Bz_nonneg (p := p) (S := S) (u := u) (v := v) (x := x) fun t ht => hd t ht z hz]
  have h2 : ∀ w ∈ U, Xw p S u v s x w ≤ (atTurns u v s w fun t y => if y ∈ nbr (S s).free x then
        (cl p S u v t : ℝ) - p.e + thr S t w y (fun a => a ∈ nbr (S s).free x) else 0) +
      (p.e + ω) * p.q + p.q * leaves (S s).toPos w (bad p S u v s x ω) := by
    intro w hw
    have h3 : Xw p S u v s x w ≤ atTurns u v s w fun t y => ((if y ∈ nbr (S s).free x then
        (cl p S u v t : ℝ) - p.e + thr S t w y (fun a => a ∈ nbr (S s).free x) else 0) + (p.e + ω)) +
          p.q * if y ∈ bad p S u v s x ω then 1 else 0 := by
      refine atTurns_mono fun t ht hw => ?_
      have p0 : 0 ≤ (p.q : ℝ) * if oth (u t) (v t) w ∈ bad p S u v s x ω then 1 else 0 := by
        split_ifs <;> simp
      by_cases hy : oth (u t) (v t) w ∈ nbr (S s).free x
      · rw [ite_eq_left hy, ite_eq_left hy]
        linarith [h.turn_ge hs x hω hS ht hw hy]
      · rw [ite_eq_right hy, ite_eq_right hy]
        have := Nat.cast_nonneg (α := ℝ) p.e
        linarith
    rw [atTurns_add, atTurns_add, atTurns_mul, h.atTurns_count hs] at h3
    have h4 := h.sum_deg hs w (fun _ => (p.e : ℝ) + ω)
    rw [sum_const, card_range, nsmul_eq_mul] at h4
    have h5 : (deg (S s).toPos w : ℝ) ≤ p.q := by exact_mod_cast hd s le_rfl w (hU hw)
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ (p.e : ℝ) + ω by positivity)
    linarith
  have h3 := sum_le_sum h2
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h3
  linarith

/-! ### SW2, finite form -/

lemma tri {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    R ^ 2 / 2 - max 0 (R - m) ^ 2 / 2 ≤ ∑ k ∈ range m, max 0 (R - k) := by
  induction m with
  | zero => simp [hR]
  | succ m ih =>
    rw [sum_range_succ]
    have : max 0 (R - m) ^ 2 - max 0 (R - (m + 1 : ℕ)) ^ 2 ≤ 2 * max 0 (R - m) := by
      push_cast
      rcases le_total (R - m) 0 with h | h
      · rw [max_eq_left h, max_eq_left (by linarith)]; simp
      · rw [max_eq_right h]
        rcases le_total (R - (m + 1)) 0 with h' | h'
        · rw [max_eq_left h']; nlinarith
        · rw [max_eq_right h']; nlinarith
    linarith

/-- The leaves of `x`'s free partners where more than `B` is spent. -/
noncomputable def dear (p : Params) (S : ℕ → State V) (u v : ℕ → V) (s : ℕ) (x : V) (B : ℝ) : Finset V :=
  (nbr (S s).free x).filter fun z => B < Bz p S u v s x z

/-- `S_z` at the threshold `B`. -/
noncomputable def S0 (p : Params) (S : ℕ → State V) (s : ℕ) (x : V) (B : ℝ) : ℝ :=
  √(2 * (nbr (S s).free x).card + (p.q : ℝ) ^ 2 - 2 * Fintype.card V - 2 * B)

lemma Xw_ge (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) {x w : V} {B D : ℝ}
    (hw : outer (S s).toPos x w ≤ D) (hR : 0 ≤ S0 p S s x B - D) :
    (S0 p S s x B - D) ^ 2 / 2 - max 0 (S0 p S s x B - D - leaves (S s).toPos w (nbr (S s).free x)) ^ 2 / 2 -
      (S0 p S s x B - D) * leaves (S s).toPos w (dear p S u v s x B) ≤ Xw p S u v s x w := by
  set R := S0 p S s x B - D with hRdef
  have h1 := tri hR (leaves (S s).toPos w (nbr (S s).free x))
  rw [← h.atTurns_order hs w (nbr (S s).free x) fun k => max 0 (R - k)] at h1
  have h2 : atTurns u v s w (fun t y => if y ∈ nbr (S s).free x then
      max 0 (R - leaves (S t).toPos w (nbr (S s).free x)) else 0) ≤ atTurns u v s w fun t y =>
        (if y ∈ nbr (S s).free x then max 0 (Sz p S u v s x y - outer (S s).toPos x w -
          leaves (S t).toPos w (nbr (S s).free x)) else 0) +
            R * if y ∈ dear p S u v s x B then 1 else 0 := by
    refine atTurns_mono fun t ht _ => ?_
    generalize oth (u t) (v t) w = y
    have l0 := Nat.cast_nonneg (α := ℝ) (leaves (S t).toPos w (nbr (S s).free x))
    by_cases hy : y ∈ nbr (S s).free x
    · rw [ite_eq_left hy, ite_eq_left hy]
      by_cases hd : y ∈ dear p S u v s x B
      · rw [ite_eq_left hd, mul_one]
        have : max 0 (R - leaves (S t).toPos w (nbr (S s).free x)) ≤ R := max_le hR (by linarith)
        linarith [le_max_left 0 (Sz p S u v s x y - outer (S s).toPos x w -
          leaves (S t).toPos w (nbr (S s).free x))]
      · rw [ite_eq_right hd, mul_zero, add_zero]
        refine max_le_max_left 0 ?_
        have h3 : Bz p S u v s x y ≤ B := by
          by_contra hc
          exact hd (mem_filter.2 ⟨hy, not_le.1 hc⟩)
        have h4 : S0 p S s x B ≤ Sz p S u v s x y := Real.sqrt_le_sqrt (by linarith)
        linarith
    · rw [ite_eq_right hy, ite_eq_right hy, zero_add]
      split_ifs <;> simp [hR]
  rw [atTurns_add, atTurns_mul, h.atTurns_count hs] at h2
  unfold Xw
  linarith

/-- **Theorem SW2, finite form.** `U` is a nonempty set of free partners of `x`, each with `outer ≤ D`; on average
at most `β` of the leaves of `w ∈ U` have `B_z > B`; and each `w` has nearly `R = S0 - D` leaves in `F(x)` (up to
`ρ`). Then `R² ≤ 2 |F(x)| +` errors. -/
theorem sw2 (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) {G : ℝ} (hG : 0 < G)
    (hc : ∀ t < s, G ≤ (cl p S u v t : ℝ) - p.e) {Z : ℝ} (hZ : ∀ R, ((S s).queue (.inr R) : ℝ) ≤ Z) (x : V)
    {ω : ℝ} (hω : 0 ≤ ω) (hω' : 0 < ω ^ 2 / 2 - p.e * p.q)
    (hd : ∀ t ≤ s, ∀ z ∈ nbr (S s).free x, deg (S t).toPos z ≤ p.q) {U : Finset V}
    (hU : U ⊆ nbr (S s).free x) (hU0 : U.Nonempty) {B D ρ β : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hout : ∀ w ∈ U, outer (S s).toPos x w ≤ D)
    (hdear : ∑ w ∈ U, (leaves (S s).toPos w (dear p S u v s x B) : ℝ) ≤ β * U.card)
    (hm : ∀ w ∈ U, S0 p S s x B - D - ρ ≤ leaves (S s).toPos w (nbr (S s).free x))
    (hR : 0 ≤ S0 p S s x B - D) :
    (S0 p S s x B - D) ^ 2 ≤ 2 * (nbr (S s).free x).card + ρ ^ 2 + 2 * β * p.q + 2 * (p.e + ω) * p.q +
      4 * Z / U.card + 4 * p.q / G * (Z / (ω ^ 2 / 2 - p.e * p.q) + Z / U.card) := by
  have hc' : ∀ t < s, p.e ≤ cl p S u v t := fun t ht => by
    have := hc t ht
    exact_mod_cast (by linarith : (p.e : ℝ) ≤ cl p S u v t)
  have h1 := h.sw1 hs hc' hZ x hω hd hU
  have h2 := h.edges_le hs hG.le hc hZ U (bad p S u v s x ω)
  have h3 := (le_div_iff₀ hω').2 (h.bad_le hs hc' hZ x hω (hd s le_rfl))
  set b := Z / (ω ^ 2 / 2 - p.e * p.q)
  set E := ∑ w ∈ U, (leaves (S s).toPos w (bad p S u v s x ω) : ℝ)
  have hu : (0 : ℝ) < U.card := by exact_mod_cast hU0.card_pos
  have hF : ((nbr (S s).free x).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have hRq : S0 p S s x B - D ≤ p.q := by
    have : S0 p S s x B ≤ p.q := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by linarith⟩
    linarith
  set R := S0 p S s x B - D with hRdef
  have h4 : ∀ w ∈ U, R ^ 2 / 2 - ρ ^ 2 / 2 - R * leaves (S s).toPos w (dear p S u v s x B) ≤
      Xw p S u v s x w := by
    intro w hw
    have h5 := h.Xw_ge hs (hout w hw) (B := B) (by rw [← hRdef]; exact hR)
    rw [← hRdef] at h5
    have h6 : max 0 (R - leaves (S s).toPos w (nbr (S s).free x)) ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) (max_le hρ (by linarith [hm w hw])) 2
    linarith
  have h5 := (sum_le_sum h4).trans h1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h5
  have hE0 : 0 ≤ ∑ w ∈ U, (leaves (S s).toPos w (dear p S u v s x B) : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h6 := mul_le_mul hRq hdear hE0 (Nat.cast_nonneg _)
  have h7 : E ≤ 2 * (U.card * b + Z) / G := by
    rw [le_div_iff₀ hG]
    nlinarith
  have h8 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) p.q)
  have h9 : (U.card : ℝ) * R ^ 2 ≤ U.card * (2 * (nbr (S s).free x).card + ρ ^ 2 + 2 * β * p.q +
      2 * (p.e + ω) * p.q + 4 * Z / U.card + 4 * p.q / G * (b + Z / U.card)) := by
    have e1 : (U.card : ℝ) * (4 * Z / U.card) = 4 * Z := by field_simp
    have e2 : (U.card : ℝ) * (4 * p.q / G * (b + Z / U.card)) = 2 * (p.q * (2 * (U.card * b + Z) / G)) := by
      field_simp; ring
    rw [mul_add, e2, mul_add _ _ (4 * Z / _), e1]
    linarith
  exact le_of_mul_le_mul_left h9 hu

/-- **SW2 (i), finite form:** `q² - 2 n ≤ 2 B + D² + 2 D √(2 |F(x)|) +` errors, under the hypotheses of `sw2`.
Here `E` bounds the errors there. -/
theorem sw2_i (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) {G : ℝ} (hG : 0 < G)
    (hc : ∀ t < s, G ≤ (cl p S u v t : ℝ) - p.e) {Z : ℝ} (hZ : ∀ R, ((S s).queue (.inr R) : ℝ) ≤ Z) (x : V)
    {ω : ℝ} (hω : 0 ≤ ω) (hω' : 0 < ω ^ 2 / 2 - p.e * p.q)
    (hd : ∀ t ≤ s, ∀ z ∈ nbr (S s).free x, deg (S t).toPos z ≤ p.q) {U : Finset V}
    (hU : U ⊆ nbr (S s).free x) (hU0 : U.Nonempty) {B D ρ β E : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (hout : ∀ w ∈ U, outer (S s).toPos x w ≤ D)
    (hdear : ∑ w ∈ U, (leaves (S s).toPos w (dear p S u v s x B) : ℝ) ≤ β * U.card)
    (hm : ∀ w ∈ U, S0 p S s x B - D - ρ ≤ leaves (S s).toPos w (nbr (S s).free x)) (hE0 : 0 ≤ E)
    (hE : ρ ^ 2 + 2 * β * p.q + 2 * (p.e + ω) * p.q + 4 * Z / U.card +
      4 * p.q / G * (Z / (ω ^ 2 / 2 - p.e * p.q) + Z / U.card) ≤ E) :
    (p.q : ℝ) ^ 2 - 2 * Fintype.card V ≤ 2 * B + D ^ 2 + 2 * D * √(2 * (nbr (S s).free x).card + E) + E := by
  set f : ℝ := ((nbr (S s).free x).card : ℝ) with hf
  have f0 : 0 ≤ f := Nat.cast_nonneg _
  have h1 : S0 p S s x B ≤ D + √(2 * f + E) := by
    rcases le_total 0 (S0 p S s x B - D) with hR | hR
    · have := h.sw2 hs hG hc hZ x hω hω' hd hU hU0 hB hD hρ hout hdear hm hR
      have := Real.le_sqrt_of_sq_le (this.trans (show _ ≤ 2 * f + E by linarith))
      linarith
    · linarith [Real.sqrt_nonneg (2 * f + E)]
  have h2 : 2 * f + (p.q : ℝ) ^ 2 - 2 * Fintype.card V - 2 * B ≤ (D + √(2 * f + E)) ^ 2 :=
    (Real.sqrt_le_left (add_nonneg hD (Real.sqrt_nonneg _))).1 h1
  have h3 := Real.sq_sqrt (show 0 ≤ 2 * f + E by linarith)
  nlinarith

end Run

end StarTwins
