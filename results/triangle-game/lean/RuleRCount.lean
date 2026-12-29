import RuleR

/-!
# Pairs under rule R

For a pair `xy` let `G = |F(x) ∩ F(y)| - Q(x, y) - Q(y, x)`. It never rises, and in a turn that counts for
`xy` it falls by at least `c - e + tIn` (`Turn.gap_step`). So with `Y = A + 2 G`, `√Y` falls by nearly `1`
in such a turn (`sqrt_step`), and `√Y` stays above a positive bound. This gives `T(x, y)` directly
(`Run.pair_bound`), without cutting the play into runs.
-/

namespace RuleR

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn
open HeavySlack hiding Params State Turn Run Greedy Board left exists_turn track rule rule_card follows
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V]

/-- The free partners of `x`. -/
noncomputable def freeDeg (F : SimpleGraph V) (x : V) : ℕ := (univ.filter fun z => F.Adj x z).card

/-! ### The claims of a turn -/

/-- A claim that lowers one of the two queues of a pair takes away a common partner. -/
lemma claim_pair (B : Board V) {a b x y : V} (hab : B.free.Adj a b) (hxy : x ≠ y) :
    common (claim B a b).free x y + B.queue x (some y) + B.queue y (some x) ≤
      common B.free x y + (claim B a b).queue x (some y) + (claim B a b).queue y (some x) := by
  have hle : common (claim B a b).free x y ≤ common B.free x y := card_le_card fun z hz => by
    simp only [claim, SimpleGraph.deleteEdges_adj, mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.1, hz.2.1⟩
  have hlt : ∀ z, B.free.Adj x z → B.free.Adj y z → (s(x, z) = s(a, b) ∨ s(y, z) = s(a, b)) →
      common (claim B a b).free x y + 1 ≤ common B.free x y := by
    intro z h1 h2 h3
    refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2 ⟨z, by simp [h1, h2], ?_⟩)
    · simp only [claim, SimpleGraph.deleteEdges_adj, mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨hz.1.1, hz.2.1⟩
    · simp only [claim, SimpleGraph.deleteEdges_adj, mem_filter, mem_univ, true_and,
        Set.mem_singleton_iff]
      rcases h3 with h3 | h3 <;> simp [h3]
  have t1 : Touches B.free a b x (some y) → common (claim B a b).free x y + 1 ≤ common B.free x y := by
    rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact hlt b hab h (.inl rfl)
    · exact hlt a hab.symm h (.inl Sym2.eq_swap)
  have t2 : Touches B.free a b y (some x) → common (claim B a b).free x y + 1 ≤ common B.free x y := by
    rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact hlt b h hab (.inr rfl)
    · exact hlt a h hab.symm (.inr Sym2.eq_swap)
  have t3 : ¬ (Touches B.free a b x (some y) ∧ Touches B.free a b y (some x)) := by
    rintro ⟨⟨rfl, h⟩ | ⟨rfl, h⟩, ⟨h1, h'⟩ | ⟨h1, h'⟩⟩
    · exact hxy h1.symm
    · subst h1; exact h.ne rfl
    · subst h1; exact h.ne rfl
    · exact hxy h1.symm
  by_cases h1 : Touches B.free a b x (some y)
  · have h2 : ¬ Touches B.free a b y (some x) := fun h => t3 ⟨h1, h⟩
    have := t1 h1
    simp only [claim, h1, h2, ite_true, ite_false] at this ⊢
    omega
  · by_cases h2 : Touches B.free a b y (some x)
    · have := t2 h2
      simp only [claim, h1, h2, ite_true, ite_false] at this ⊢
      omega
    · simp only [claim, h1, h2, ite_false] at hle ⊢
      omega

lemma claim_one (B : Board V) {a b : V} (hab : B.free.Adj a b) (x : V) :
    freeDeg (claim B a b).free x + B.queue x none ≤ freeDeg B.free x + (claim B a b).queue x none := by
  have hle : freeDeg (claim B a b).free x ≤ freeDeg B.free x := card_le_card fun z hz => by
    simp only [claim, SimpleGraph.deleteEdges_adj, mem_filter, mem_univ, true_and] at hz ⊢
    exact hz.1
  by_cases h1 : Touches B.free a b x none
  · have : freeDeg (claim B a b).free x + 1 ≤ freeDeg B.free x := by
      obtain ⟨z, h2, h3⟩ : ∃ z, B.free.Adj x z ∧ s(x, z) = s(a, b) := by
        rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨b, hab, rfl⟩
        · exact ⟨a, hab.symm, Sym2.eq_swap⟩
      refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2 ⟨z, by simp [h2], ?_⟩)
      · simp only [claim, SimpleGraph.deleteEdges_adj, mem_filter, mem_univ, true_and] at hz ⊢
        exact hz.1
      · simp only [claim, SimpleGraph.deleteEdges_adj, mem_filter, mem_univ, true_and,
          Set.mem_singleton_iff]
        exact fun h => h.2 h3
    simp only [claim, h1, ite_true] at this ⊢
    omega
  · simp only [claim, h1, ite_false] at hle ⊢
    omega

lemma Greedy.pair {l : ℝ} {c : ℕ} {B B' : Board V} (h : Greedy l c B B') {x y : V} (hxy : x ≠ y) :
    common B'.free x y + B.queue x (some y) + B.queue y (some x) ≤
      common B.free x y + B'.queue x (some y) + B'.queue y (some x) := by
  induction h with
  | done | skip => exact le_rfl
  | step a b hab _ _ ih => have := claim_pair _ hab hxy; omega

lemma Greedy.one {l : ℝ} {c : ℕ} {B B' : Board V} (h : Greedy l c B B') (x : V) :
    freeDeg B'.free x + B.queue x none ≤ freeDeg B.free x + B'.queue x none := by
  induction h with
  | done | skip => exact le_rfl
  | step a b hab _ _ ih => have := claim_one _ hab x; omega

/-! ### One turn -/

lemma ends_oth {u v x : V} (h : x = u ∨ x = v) : Ends u v x (oth u v x) := by
  unfold oth
  by_cases h1 : x = u
  · exact .inl ⟨h1, by simp [h1]⟩
  · exact .inr ⟨h.resolve_left h1, by simp [h1]⟩

/-- `G`, the room of a pair. -/
noncomputable def gap (S : State V) (x y : V) : ℤ :=
  (common S.free x y : ℤ) - S.queue x (some y) - S.queue y (some x)

lemma gap_symm (S : State V) (x y : V) : gap S x y = gap S y x := by
  have : common S.free x y = common S.free y x := by unfold common; simp only [and_comm]
  unfold gap; rw [this]; ring

namespace Turn

variable {p : Params} {S S' : State V} {u v : V}

/-- `G` never rises. -/
lemma gap_le (h : Turn p S S' u v) {x y : V} (hxy : x ≠ y) : gap S' x y ≤ gap S x y := by
  have h1 := h.claims.pair hxy
  have h2 : common (freeAfter S.toPos u v) x y ≤ common S.free x y := card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact ⟨(freeAfter_adj hz.1).1, (freeAfter_adj hz.2).1⟩
  have h3 : ∀ a o, S.queue a o ≤ raised p S u v a o := fun a o => Nat.le_add_right _ _
  have h4 := h3 x (some y)
  have h5 := h3 y (some x)
  simp only at h1
  unfold gap
  omega

/-- In a turn that counts at `x`, `G` falls by at least `c - e + tIn`. -/
lemma gap_step (h : Turn p S S' u v) {x y : V} (hxy : x ≠ y) (hc : Counts S u v x y) :
    gap S' x y + ((left p S.toPos u v : ℤ) - p.e) + tIn S u v x y ≤ gap S x y := by
  have e := ends_oth hc.1
  have h1 := h.claims.pair hxy
  have h2 : common (freeAfter S.toPos u v) x y + tIn S u v x y ≤ common S.free x y := by
    unfold common tIn
    rw [← card_union_of_disjoint]
    · refine card_le_card fun z hz => ?_
      simp only [mem_union, mem_filter, mem_univ, true_and] at hz ⊢
      rcases hz with hz | hz
      · exact ⟨(freeAfter_adj hz.1).1, (freeAfter_adj hz.2).1⟩
      · exact ⟨(mem_threats.1 hz.1).2, hz.2⟩
    · rw [disjoint_left]
      intro z hz hz'
      simp only [mem_filter, mem_univ, true_and] at hz hz'
      exact (freeAfter_adj hz.1).2.2 _ e hz'.1
  have h4 : raised p S u v x (some y) = S.queue x (some y) + (left p S.toPos u v - p.e) := by
    have : Touches S.free u v x (some y) := by
      rcases e with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨a, b ▸ hc.2⟩
      · exact .inr ⟨a, b ▸ hc.2⟩
    unfold raised; rw [ite_eq_left this]
  have h5 : S.queue y (some x) ≤ raised p S u v y (some x) := Nat.le_add_right _ _
  simp only at h1
  unfold gap
  omega

/-- The same for all free partners of an end. -/
lemma one_step (h : Turn p S S' u v) {x : V} (hx : x = u ∨ x = v) :
    (freeDeg S'.free x : ℤ) - S'.queue x none + ((left p S.toPos u v : ℤ) - p.e) +
      (threats S.toPos x (oth u v x)).card ≤ freeDeg S.free x - S.queue x none := by
  have e := ends_oth hx
  have h1 := h.claims.one x
  have h2 : freeDeg (freeAfter S.toPos u v) x + (threats S.toPos x (oth u v x)).card ≤
      freeDeg S.free x := by
    unfold freeDeg
    rw [← card_union_of_disjoint]
    · refine card_le_card fun z hz => ?_
      simp only [mem_union, mem_filter, mem_univ, true_and] at hz ⊢
      rcases hz with hz | hz
      · exact (freeAfter_adj hz).1
      · exact (mem_threats.1 hz).2
    · rw [disjoint_left]
      intro z hz hz'
      simp only [mem_filter, mem_univ, true_and] at hz
      exact (freeAfter_adj hz).2.2 _ e hz'
  have h4 : raised p S u v x none = S.queue x none + (left p S.toPos u v - p.e) := by
    have : Touches S.free u v x none := by
      rcases e with ⟨a, -⟩ | ⟨a, -⟩
      · exact .inl ⟨a, trivial⟩
      · exact .inr ⟨a, trivial⟩
    unfold raised; rw [ite_eq_left this]
  simp only at h1
  omega

lemma one_le (h : Turn p S S' u v) (x : V) :
    (freeDeg S'.free x : ℤ) - S'.queue x none ≤ freeDeg S.free x - S.queue x none := by
  have h1 := h.claims.one x
  have h2 : freeDeg (freeAfter S.toPos u v) x ≤ freeDeg S.free x := card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact (freeAfter_adj hz).1
  have h4 : S.queue x none ≤ raised p S u v x none := Nat.le_add_right _ _
  simp only at h1
  omega

/-- `c + tIn + tOut` and the threats at the other end make up `q`; the latter are at most `deg x`. -/
lemma split (h : Turn p S S' u v) {x : V} (y : V) (hx : x = u ∨ x = v) :
    p.q ≤ left p S.toPos u v + tIn S u v x y + tOut S u v x y + deg S.toPos x ∧
      tIn S u v x y + tOut S u v x y = (threats S.toPos x (oth u v x)).card := by
  have h1 := h.answer.numThreats_end (ends_oth hx)
  have h2 : (threats S.toPos (oth u v x) x).card ≤ deg S.toPos x := card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and]
    exact (mem_threats.1 hz).1
  have h3 : tIn S u v x y + tOut S u v x y = (threats S.toPos x (oth u v x)).card :=
    card_filter_add_card_filter_not _
  have h4 := h.enough
  refine ⟨?_, h3⟩
  unfold left
  omega

lemma tOut_le (_ : Turn p S S' u v) (x y : V) : tOut S u v x y ≤ deg S.toPos (oth u v x) := by
  refine card_le_card fun z hz => ?_
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  exact (mem_threats.1 hz.1).1

/-- Only turns that count raise the threats on a pair. -/
lemma threats_step (h : Turn p S S' u v) (x y : V) : (threats S'.toPos y x).card ≤
    (threats S.toPos y x).card + if Counts S u v x y then 1 else 0 := by
  by_cases hx : x = u ∨ x = v
  · have e := ends_oth hx
    have hsub : threats S'.toPos y x ⊆ threats S.toPos y x ∪
        if Counts S u v x y then {oth u v x} else ∅ := by
      intro w hw
      rw [mem_threats] at hw
      have h2 := h.plain.free_le hw.2
      rw [mem_union, mem_threats]
      rcases (h.answer.nbr_end e w).1 hw.1 with rfl | h1
      · right; rw [ite_eq_left (show Counts S u v x y from ⟨hx, h2⟩)]; exact mem_singleton_self _
      · exact .inl ⟨h1, h2⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    split_ifs <;> simp
  · refine le_trans (card_le_card fun w hw => ?_) (Nat.le_add_right _ _)
    rw [mem_threats] at hw ⊢
    refine ⟨((h.answer.maker_adj x w).1 hw.1).resolve_right fun e => hx ?_, h.plain.free_le hw.2⟩
    rcases e with ⟨a, -⟩ | ⟨a, -⟩
    · exact .inl a
    · exact .inr a

end Turn

/-- One step of the square root. -/
lemma sqrt_step {Y Y' α b : ℝ} (hα : 0 < α) (hY : α ^ 2 ≤ Y) (hY' : α ^ 2 ≤ Y') (hb : 0 ≤ b)
    (h : Y' ≤ Y - 2 * (√Y - b)) : √Y' ≤ √Y - 1 + b / α := by
  have hs : α ≤ √Y := Real.le_sqrt_of_sq_le hY
  have hs0 : 0 < √Y := hα.trans_le hs
  have hsq : √Y ^ 2 = Y := Real.sq_sqrt (by nlinarith)
  have h1 : b / √Y ≤ b / α := div_le_div_of_nonneg_left hb hα hs
  have h2 : √Y * (b / √Y) = b := by field_simp
  have h3 : 0 ≤ √Y - 1 + b / √Y := by
    have : 0 ≤ √Y * (√Y - 1 + b / √Y) := by nlinarith
    exact nonneg_of_mul_nonneg_right this hs0
  have h4 : √Y' ≤ √Y - 1 + b / √Y := by
    refine Real.sqrt_le_iff.2 ⟨h3, ?_⟩
    nlinarith [sq_nonneg (1 - b / √Y)]
  linarith

/-! ### Runs -/

namespace Run

variable {p : Params} {N : ℕ} {S : ℕ → State V} {u v : ℕ → V}

lemma free_le (h : Run p N S u v) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) : (S t).free ≤ (S s).free := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih => exact (h.turn t ht).plain.free_le.trans (ih (by omega))

lemma noTriangle (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) :
    ThreatFree (S t).toPos ∧ NoTriangle (S t).toPos := by
  induction t with
  | zero =>
    rw [h.start]
    exact ⟨fun x w y hx => absurd hx (by simp), fun x w y hx => absurd hx (by simp)⟩
  | succ t ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hT := h.turn t ht
    exact ⟨hT.answer.threatFree i1, hT.plain.noTriangle i1 i2⟩

lemma pairSum_succ (f : State V → V → V → V → V → ℝ) (t : ℕ) (x y : V) :
    pairSum S u v f (t + 1) x y = pairSum S u v f t x y +
      ((if Counts (S t) (u t) (v t) x y then f (S t) (u t) (v t) x y else 0) +
        if Counts (S t) (u t) (v t) y x then f (S t) (u t) (v t) y x else 0) := sum_range_succ _ _

lemma pairSum_symm (f : State V → V → V → V → V → ℝ) (t : ℕ) (x y : V) :
    pairSum S u v f t x y = pairSum S u v f t y x := by
  unfold pairSum; exact sum_congr rfl fun s _ => add_comm _ _

/-- The threats on a pair number at most the turns that count for it. -/
lemma threats_le (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) (x y : V) :
    (numThreats (S t).toPos x y : ℝ) ≤ pairSum S u v (fun _ _ _ _ _ => 1) t x y := by
  induction t with
  | zero => rw [h.start]; simp [pairSum, numThreats, threats]
  | succ t ih =>
    have ih := ih (by omega)
    have h1 := (h.turn t ht).threats_step x y
    have h2 := (h.turn t ht).threats_step y x
    rw [pairSum_succ]
    unfold numThreats at ih ⊢
    have h1' : ((threats (S (t + 1)).toPos y x).card : ℝ) ≤ (threats (S t).toPos y x).card +
      if Counts (S t) (u t) (v t) x y then 1 else 0 := by exact_mod_cast h1
    have h2' : ((threats (S (t + 1)).toPos x y).card : ℝ) ≤ (threats (S t).toPos x y).card +
      if Counts (S t) (u t) (v t) y x then 1 else 0 := by exact_mod_cast h2
    push_cast at ih ⊢
    linarith

/-- A turn doesn't count for a pair at both ends, if the pair stays free. -/
lemma not_both (h : Run p N S u v) {t : ℕ} (ht : t < N) {x y : V} (hf : (S (t + 1)).free.Adj x y) :
    ¬ (Counts (S t) (u t) (v t) x y ∧ Counts (S t) (u t) (v t) y x) := by
  rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
  have hn := (freeAfter_adj ((h.turn t ht).answer.le hf)).2.1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hf.ne (h1.trans h2.symm)
  · exact hn (.inl ⟨h1, h2⟩)
  · exact hn (.inr ⟨h1, h2⟩)
  · exact hf.ne (h1.trans h2.symm)

/-- **The pair bound.** Let `Y = A + 2 G` and let `Z` bound the queues, with `α² ≤ A - 4 Z`, `α > 0`. Suppose
each turn that counts for a pair has `g = 0`, or `g = 1` and `√Y ≤ c - e + tIn + b`. Then the sum of `g` over
the turns that count for a free pair, plus `√Y`, is at most `√(A + 2 n)` plus the sum of `b / α`. -/
theorem pair_bound (h : Run p N S u v) {A Z α : ℝ} (hα : 0 < α) (hA : α ^ 2 ≤ A - 4 * Z)
    (hZ : ∀ t ≤ N, ∀ a o, ((S t).queue a o : ℝ) ≤ Z) (g b : State V → V → V → V → V → ℝ)
    (hb : ∀ S u v x y, 0 ≤ b S u v x y)
    (hg : ∀ t < N, ∀ x y, (S t).free.Adj x y → Counts (S t) (u t) (v t) x y →
      g (S t) (u t) (v t) x y = 0 ∨ g (S t) (u t) (v t) x y = 1 ∧ √(A + 2 * gap (S t) x y) ≤
        left p (S t).toPos (u t) (v t) - p.e + tIn (S t) (u t) (v t) x y + b (S t) (u t) (v t) x y)
    {t : ℕ} (ht : t ≤ N) {x y : V} (hf : (S t).free.Adj x y) :
    pairSum S u v g t x y + √(A + 2 * gap (S t) x y) ≤
      √(A + 2 * Fintype.card V) + pairSum S u v b t x y / α := by
  have hlow : ∀ t ≤ N, ∀ x y, α ^ 2 ≤ A + 2 * (gap (S t) x y : ℝ) := by
    intro t ht x y
    have h1 := hZ t ht x (some y)
    have h2 := hZ t ht y (some x)
    unfold gap
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (common (S t).free x y)]
  induction t with
  | zero =>
    have : (gap (S 0) x y : ℝ) ≤ Fintype.card V := by
      unfold gap
      rw [h.start]
      simp only [Nat.cast_zero, sub_zero, Int.cast_natCast]
      exact_mod_cast card_le_univ _
    simp only [pairSum, range_zero, sum_empty, zero_div, zero_add, add_zero]
    exact Real.sqrt_le_sqrt (by linarith)
  | succ t ih =>
    have hT := h.turn t ht
    have hf0 := hT.plain.free_le hf
    have ih := ih (by omega) hf0
    have key : ∀ x y, (S t).free.Adj x y → Counts (S t) (u t) (v t) x y →
        g (S t) (u t) (v t) x y + √(A + 2 * gap (S (t + 1)) x y) ≤
          √(A + 2 * gap (S t) x y) + b (S t) (u t) (v t) x y / α := by
      intro x y hf hc
      have hm : (gap (S (t + 1)) x y : ℝ) ≤ gap (S t) x y := by exact_mod_cast hT.gap_le hf.ne
      have hb0 := hb (S t) (u t) (v t) x y
      rcases hg t ht x y hf hc with h0 | ⟨h1, h2⟩
      · rw [h0]
        have := Real.sqrt_le_sqrt (show A + 2 * (gap (S (t + 1)) x y : ℝ) ≤ A + 2 * gap (S t) x y by linarith)
        have : 0 ≤ b (S t) (u t) (v t) x y / α := by positivity
        linarith
      · rw [h1]
        have h3 : (gap (S (t + 1)) x y : ℝ) + ((left p (S t).toPos (u t) (v t) : ℝ) - p.e) +
          tIn (S t) (u t) (v t) x y ≤ gap (S t) x y := by exact_mod_cast hT.gap_step hf.ne hc
        have := sqrt_step hα (hlow t (by omega) x y) (hlow (t + 1) ht x y) hb0 (by linarith)
        linarith
    rw [pairSum_succ, pairSum_succ, add_div]
    by_cases h1 : Counts (S t) (u t) (v t) x y
    · have h2 : ¬ Counts (S t) (u t) (v t) y x := fun h2 => h.not_both ht hf ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2, add_zero, add_zero]
      linarith [key x y hf0 h1]
    · by_cases h2 : Counts (S t) (u t) (v t) y x
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, zero_add, zero_add]
        have := key y x hf0.symm h2
        rw [gap_symm _ y x, gap_symm _ y x] at this
        linarith
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, add_zero, zero_div]
        have hm : (gap (S (t + 1)) x y : ℝ) ≤ gap (S t) x y := by exact_mod_cast hT.gap_le hf.ne
        have := Real.sqrt_le_sqrt (show A + 2 * (gap (S (t + 1)) x y : ℝ) ≤ A + 2 * gap (S t) x y by linarith)
        linarith

/-- No vertex is burned twice for a pair: the burned vertices, counted turn by turn, and the vertices that
are still free to `x` or `y` number at most `n` together. -/
theorem burn_le (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) {x y : V} (hf : (S t).free.Adj x y) :
    pairSum S u v (fun S u v x y => tOut S u v x y) t x y +
      ((univ.filter fun z => (S t).free.Adj x z ∨ (S t).free.Adj y z).card : ℝ) ≤ Fintype.card V := by
  induction t with
  | zero =>
    simp only [pairSum, range_zero, sum_empty, zero_add]
    exact_mod_cast card_le_univ _
  | succ t ih =>
    have hT := h.turn t ht
    have ih := ih (by omega) (hT.plain.free_le hf)
    have mono : ∀ x y, (univ.filter fun z => (S (t + 1)).free.Adj x z ∨ (S (t + 1)).free.Adj y z).card ≤
        (univ.filter fun z => (S t).free.Adj x z ∨ (S t).free.Adj y z).card := fun x y =>
      card_le_card fun z hz => by
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        exact hz.imp (fun a => hT.plain.free_le a) fun a => hT.plain.free_le a
    have key : ∀ x y, Counts (S t) (u t) (v t) x y → tOut (S t) (u t) (v t) x y +
        (univ.filter fun z => (S (t + 1)).free.Adj x z ∨ (S (t + 1)).free.Adj y z).card ≤
        (univ.filter fun z => (S t).free.Adj x z ∨ (S t).free.Adj y z).card := by
      intro x y hc
      unfold tOut
      rw [← card_union_of_disjoint]
      · refine card_le_card fun z hz => ?_
        simp only [mem_union, mem_filter, mem_univ, true_and] at hz ⊢
        rcases hz with hz | hz | hz
        · exact .inl (mem_threats.1 hz.1).2
        · exact .inl (hT.plain.free_le hz)
        · exact .inr (hT.plain.free_le hz)
      · rw [disjoint_left]
        intro z hz hz'
        simp only [mem_filter, mem_univ, true_and] at hz hz'
        rcases hz' with a | a
        · exact (freeAfter_adj (hT.answer.le a)).2.2 _ (ends_oth hc.1) hz.1
        · exact hz.2 (hT.plain.free_le a)
    rw [pairSum_succ]
    by_cases h1 : Counts (S t) (u t) (v t) x y
    · have h2 : ¬ Counts (S t) (u t) (v t) y x := fun h2 => h.not_both ht hf ⟨h1, h2⟩
      have h3 := (Nat.cast_le (α := ℝ)).2 (key x y h1)
      rw [Nat.cast_add] at h3
      rw [ite_eq_left h1, ite_eq_right h2]
      linarith
    · by_cases h2 : Counts (S t) (u t) (v t) y x
      · have h3 := key y x h2
        have hc : ∀ F : SimpleGraph V, (univ.filter fun z => F.Adj y z ∨ F.Adj x z) =
          univ.filter fun z => F.Adj x z ∨ F.Adj y z := fun F => by simp only [or_comm]
        rw [hc, hc] at h3
        have h3 := (Nat.cast_le (α := ℝ)).2 h3
        rw [Nat.cast_add] at h3
        rw [ite_eq_right h1, ite_eq_left h2]
        linarith
      · have h3 := (Nat.cast_le (α := ℝ)).2 (mono x y)
        rw [ite_eq_right h1, ite_eq_right h2]
        linarith

/-! ### Degrees and deficits -/

/-- The account of a vertex of degree `d`: `|F(x)| - Q(x, ∗) + Σ_{j<d} (q - j - e) ≤ n`. -/
lemma account (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) (x : V) :
    (freeDeg (S t).free x : ℤ) - (S t).queue x none +
      ∑ j ∈ range (deg (S t).toPos x), ((p.q : ℤ) - j - p.e) ≤ Fintype.card V := by
  induction t with
  | zero =>
    rw [h.start]
    simp only [deg, freeDeg]
    simpa using card_le_univ _
  | succ t ih =>
    have ih := ih (by omega)
    have hT := h.turn t ht
    by_cases hx : x = u t ∨ x = v t
    · rw [hT.answer.deg_end (h.maker_not_free (by omega)) (ends_oth hx), sum_range_succ]
      have h1 := hT.one_step hx
      obtain ⟨h2, h3⟩ := hT.split x hx
      omega
    · rw [hT.answer.deg_other (fun a => hx (.inl a)) fun a => hx (.inr a)]
      have := hT.one_le x
      omega

/-- **The corollary of ST2.** With `d = deg x`: `|F(x)| - n + q d - d² / 2 ≤ Q(x, ∗) + d e`. The left side is
the deficit of `x`, with `q²` for `β n`. -/
theorem deficit_le (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) (x : V) :
    (freeDeg (S t).free x : ℝ) - Fintype.card V + p.q * deg (S t).toPos x -
      (deg (S t).toPos x : ℝ) ^ 2 / 2 ≤ (S t).queue x none + deg (S t).toPos x * p.e := by
  have h1 := h.account ht x
  have h2 : ∀ d : ℕ, 2 * ∑ j ∈ range d, ((p.q : ℤ) - j - p.e) = d * (2 * p.q - d + 1 - 2 * p.e) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have h3 : 2 * ((freeDeg (S t).free x : ℤ) - (S t).queue x none) +
    deg (S t).toPos x * (2 * p.q - deg (S t).toPos x + 1 - 2 * p.e) ≤ 2 * Fintype.card V := by
    rw [← h2]; linarith
  have h4 : 2 * ((freeDeg (S t).free x : ℝ) - (S t).queue x none) +
    deg (S t).toPos x * (2 * p.q - deg (S t).toPos x + 1 - 2 * p.e) ≤ 2 * Fintype.card V := by
    exact_mod_cast h3
  linarith [Nat.cast_nonneg (α := ℝ) (deg (S t).toPos x)]

/-- A vertex with a free partner has degree at most `q`. -/
lemma deg_le (h : Run p N S u v) {Z : ℝ} (hZ : ∀ t ≤ N, ∀ a o, ((S t).queue a o : ℝ) ≤ Z)
    (hn : 2 * (Fintype.card V + Z + (p.q + 1) * p.e) < (p.q : ℝ) ^ 2 - 1) {t : ℕ} (ht : t ≤ N) {x y : V}
    (hf : (S t).free.Adj x y) : deg (S t).toPos x ≤ p.q := by
  induction t with
  | zero => rw [h.start]; simp [deg]
  | succ t ih =>
    have hT := h.turn t ht
    have ih := ih (by omega) (hT.plain.free_le hf)
    by_contra hc
    have h1 : deg (S (t + 1)).toPos x = p.q + 1 := by
      by_cases hx : x = u t ∨ x = v t
      · have := hT.answer.deg_end (h.maker_not_free (by omega)) (ends_oth hx); omega
      · have := hT.answer.deg_other (fun a => hx (.inl a)) fun a => hx (.inr a); omega
    have h2 := h.deficit_le ht x
    rw [h1] at h2
    push_cast at h2
    have h3 := hZ _ ht x none
    nlinarith [Nat.cast_nonneg (α := ℝ) (freeDeg (S (t + 1)).free x)]

/-- With `Y = q² - 2 n - 2 Z - 2 q e + 2 G`: `√Y ≤ q - deg x` for both ends of a free pair. -/
lemma sqrt_le (h : Run p N S u v) {Z : ℝ} (hZ : ∀ t ≤ N, ∀ a o, ((S t).queue a o : ℝ) ≤ Z)
    (hn : 2 * (Fintype.card V + Z + (p.q + 1) * p.e) < (p.q : ℝ) ^ 2 - 1) {t : ℕ} (ht : t ≤ N) {x y : V}
    (hf : (S t).free.Adj x y) :
    √((p.q : ℝ) ^ 2 - 2 * Fintype.card V - 2 * Z - 2 * p.q * p.e + 2 * gap (S t) x y) ≤
      p.q - deg (S t).toPos x := by
  have h1 : (deg (S t).toPos x : ℝ) ≤ p.q := by exact_mod_cast h.deg_le hZ hn ht hf
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h2 := h.deficit_le ht x
  have h3 := hZ t ht x none
  have h4 : (gap (S t) x y : ℝ) ≤ freeDeg (S t).free x := by
    have : common (S t).free x y ≤ freeDeg (S t).free x := card_le_card fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1
    have h5 : (common (S t).free x y : ℝ) ≤ freeDeg (S t).free x := by exact_mod_cast this
    unfold gap
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ((S t).queue x (some y)),
      Nat.cast_nonneg (α := ℝ) ((S t).queue y (some x))]
  have h5 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) p.e)
  nlinarith

end Run

end RuleR
