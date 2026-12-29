import RuleRDefs
import HeavySlackMain

/-!
# Rule R: one turn, and Theorem ST2

First what every turn that answers the threats does to the graphs (`Answer`). Then one claim, the claims
of a turn, one turn, and the potential `Φ + l q M` over a run (`Run.queue_le`).
-/

namespace RuleR

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn
open HeavySlack hiding Params State Turn Run Greedy Board left exists_turn track rule rule_card follows
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V]

/-! ### What every turn that answers the threats does to the graph -/

/-- Maker took `uv`, and at least all threats are closed. -/
structure Answer (P P' : Pos V) (u v : V) : Prop where
  free_uv : P.free.Adj u v
  maker_eq : P'.maker = P.maker ⊔ SimpleGraph.edge u v
  le : P'.free ≤ freeAfter P u v

lemma freeAfter_adj {P : Pos V} {u v x y : V} (h : (freeAfter P u v).Adj x y) :
    P.free.Adj x y ∧ ¬ Ends u v x y ∧ ∀ a, Ends u v x a → y ∉ threats P x a := afterThreats_adj h

namespace Answer

variable {P P' : Pos V} {u v : V}

lemma free_le (h : Answer P P' u v) : P'.free ≤ P.free := fun _ _ hxy => (h.le hxy).1

lemma maker_adj (h : Answer P P' u v) (x y : V) :
    P'.maker.Adj x y ↔ P.maker.Adj x y ∨ Ends u v x y := by
  have := h.free_uv.ne
  rw [h.maker_eq, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  unfold Ends
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact .inl h
    · right; tauto
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨by tauto, this⟩
    · exact .inr ⟨by tauto, this.symm⟩

lemma free_end (h : Answer P P' u v) {w z : V} (e : Ends u v w z) : P.free.Adj w z := by
  rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact h.free_uv
  · exact h.free_uv.symm

lemma ends_unique (h : Answer P P' u v) {w z y : V} (e : Ends u v w z) (e' : Ends u v w y) : y = z := by
  have := h.free_uv.ne
  rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases e' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h2, h4]
  · exact absurd (h1.symm.trans h3) this
  · exact absurd (h3.symm.trans h1) this
  · rw [h2, h4]

lemma deg_other (h : Answer P P' u v) {w : V} (hu : w ≠ u) (hv : w ≠ v) : deg P' w = deg P w := by
  unfold deg
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  rw [h.maker_adj]
  unfold Ends
  tauto

lemma deg_mono (h : Answer P P' u v) (w : V) : deg P w ≤ deg P' w := by
  refine card_le_card fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact (h.maker_adj _ _).2 (.inl hx)

lemma nbr_end (h : Answer P P' u v) {w z : V} (e : Ends u v w z) (x : V) :
    P'.maker.Adj w x ↔ x = z ∨ P.maker.Adj w x := by
  rw [h.maker_adj]
  constructor
  · rintro (h1 | h1)
    · exact .inr h1
    · exact .inl (h.ends_unique e h1)
  · rintro (rfl | h1)
    · exact .inr e
    · exact .inl h1

lemma deg_end (h : Answer P P' u v) (hm : ∀ a b, P.maker.Adj a b → ¬ P.free.Adj a b) {w z : V}
    (e : Ends u v w z) : deg P' w = deg P w + 1 := by
  have h1 : (univ.filter fun x => P'.maker.Adj w x) = insert z (univ.filter fun x => P.maker.Adj w x) := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert]; exact h.nbr_end e x
  unfold deg
  rw [h1, card_insert_of_notMem (by simpa using fun h' => hm _ _ h' (h.free_end e))]

lemma maker_not_free (h : Answer P P' u v) (hm : ∀ a b, P.maker.Adj a b → ¬ P.free.Adj a b) (a b : V)
    (hab : P'.maker.Adj a b) : ¬ P'.free.Adj a b := by
  intro hf
  rcases (h.maker_adj a b).1 hab with h1 | h1
  · exact hm a b h1 (h.free_le hf)
  · exact (freeAfter_adj (h.le hf)).2.1 h1

lemma numThreats_end (_ : Answer P P' u v) {w z : V} (e : Ends u v w z) :
    numThreats P u v = (threats P w z).card + (threats P z w).card := by
  rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rfl
  · rw [numThreats_comm]; rfl

lemma threatFree (h : Answer P P' u v) (h1 : ThreatFree P) : ThreatFree P' := by
  have key : ∀ x y, Ends u v x y → ∀ w, P.maker.Adj y w → ¬ P'.free.Adj x w := fun x y e w hw hf =>
    (freeAfter_adj (h.le hf)).2.2 y e (mem_threats.2 ⟨hw, h.free_le hf⟩)
  intro x w y hxw hwy hxy
  rw [h.maker_adj] at hxw hwy
  rcases hxw with a | a <;> rcases hwy with b | b
  · exact h1 x w y a b (h.free_le hxy)
  · exact key y w b.symm x a.symm hxy.symm
  · exact key x w a y b hxy
  · have : x = y := by
      have := h.free_uv.ne
      unfold Ends at a b
      rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp_all
    exact hxy.ne this

lemma plain (h : Answer P P' u v) {q c : ℕ} (hc : c + numThreats P u v = q) {E : Finset (Sym2 V)}
    (h2 : E.card ≤ c) (h3 : ∀ a b, (freeAfter P u v).Adj a b → ¬ P'.free.Adj a b → s(a, b) ∈ E) :
    PlainTurn q P P' u v := by
  refine ⟨h.free_uv, h.maker_eq, h.free_le,
    fun hf => (freeAfter_adj (h.le hf)).2.1 (ends_left _ _), ?_⟩
  have hsub : breakerClaims P P' u v ⊆
      ((threats P u v).image (fun w => s(u, w)) ∪
        (threats P v u).image (fun w => s(v, w))) ∪ E := by
    intro e he
    simp only [breakerClaims, mem_filter, mem_univ, true_and] at he
    obtain ⟨k1, k2, k3⟩ := he
    induction e using Sym2.ind with
    | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at k1 k2
    rw [mem_union]
    by_cases ha : (freeAfter P u v).Adj x y
    · exact Or.inr (h3 x y ha k2)
    · left
      have : ∃ a b, Ends u v a b ∧
          ((x = a ∧ (y = b ∨ P.maker.Adj b y)) ∨ (y = a ∧ (x = b ∨ P.maker.Adj b x))) := by
        by_contra hc
        push Not at hc
        refine ha ⟨k1, fun a b e => ⟨fun hx => ?_, fun hy => ?_⟩⟩
        · exact (hc a b e).1 hx
        · exact (hc a b e).2 hy
      obtain ⟨a, b, e, hh⟩ := this
      have hne : ∀ x y, x = a → y = b → s(x, y) = s(u, v) := by
        rintro x y rfl rfl
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      have hmem : ∀ w, P.free.Adj a w → P.maker.Adj b w → s(a, w) ∈
          (threats P u v).image (fun w => s(u, w)) ∪
          (threats P v u).image (fun w => s(v, w)) := by
        intro w hf hm
        rw [mem_union]
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (mem_image_of_mem _ (mem_threats.2 ⟨hm, hf⟩))
        · exact Or.inr (mem_image_of_mem (fun w => s(_, w)) (mem_threats.2 ⟨hm, hf⟩))
      rcases hh with ⟨rfl, hy | hm⟩ | ⟨rfl, hx | hm⟩
      · exact absurd (hne x y rfl hy) k3
      · exact hmem y k1 hm
      · exact absurd (Sym2.eq_swap.trans (hne y x rfl hx)) k3
      · rw [Sym2.eq_swap]; exact hmem x k1.symm hm
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ numThreats P u v + c :=
      add_le_add ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)) h2
    _ = q := by omega

end Answer


/-! ### One claim, one rise -/

/-- `Φ`, the sum of `e^{l Q}` over all queues. -/
noncomputable def total (l : ℝ) (Q : V → Option V → ℕ) : ℝ := ∑ a, ∑ o, Real.exp (l * Q a o)

lemma wt_nonneg (l : ℝ) (k : ℕ) : 0 ≤ wt l k := by unfold wt; split_ifs <;> positivity

lemma val_nonneg (l : ℝ) (B : Board V) (x y : V) : 0 ≤ val l B x y :=
  add_nonneg (sum_nonneg fun o _ => by split_ifs <;> simp [wt_nonneg])
    (sum_nonneg fun o _ => by split_ifs <;> simp [wt_nonneg])

lemma wt_mono {l : ℝ} (hl : 0 ≤ l) {j k : ℕ} (h : j ≤ k) : wt l j ≤ wt l k := by
  unfold wt
  split_ifs
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hl)
  · omega
  · positivity
  · rfl

lemma inRow_mono {F G : SimpleGraph V} (h : F ≤ G) {o : Option V} {z : V} (hz : InRow F o z) :
    InRow G o z := by
  cases o
  · trivial
  · exact h hz

lemma val_mono {l : ℝ} (hl : 0 ≤ l) {B C : Board V} (h1 : B.free ≤ C.free)
    (h2 : ∀ a o, B.queue a o ≤ C.queue a o) (x y : V) : val l B x y ≤ val l C x y := by
  have key : ∀ x y o, (if InRow B.free o y then wt l (B.queue x o) else 0) ≤
      if InRow C.free o y then wt l (C.queue x o) else 0 := by
    intro x y o
    by_cases h : InRow B.free o y
    · rw [ite_eq_left h, ite_eq_left (inRow_mono h1 h)]; exact wt_mono hl (h2 x o)
    · rw [ite_eq_right h]; split_ifs <;> simp [wt_nonneg]
  exact add_le_add (sum_le_sum fun o _ => key x y o) (sum_le_sum fun o _ => key y x o)

/-- A sum over the queues that `xy` touches. -/
lemma sum_touches {F : SimpleGraph V} {x y : V} (hxy : x ≠ y) (f : V → Option V → ℝ) :
    ∑ a, ∑ o, (if Touches F x y a o then f a o else 0) =
      (∑ o, if InRow F o y then f x o else 0) + ∑ o, if InRow F o x then f y o else 0 := by
  have h : ∀ a o, (if Touches F x y a o then f a o else 0) =
      (if a = x then (if InRow F o y then f x o else 0) else 0) +
        if a = y then (if InRow F o x then f y o else 0) else 0 := by
    intro a o
    unfold Touches
    by_cases h1 : a = x
    · subst h1; simp [hxy]
    · by_cases h2 : a = y
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [h, sum_add_distrib]
  congr 1 <;> rw [sum_comm] <;> refine sum_congr rfl fun o _ => ?_ <;> simp

/-- A claim lowers `Φ` by `1 - e^{-l}` times its value. -/
lemma claim_total {l : ℝ} (B : Board V) {x y : V} (hxy : x ≠ y) :
    total l (claim B x y).queue = total l B.queue - (1 - Real.exp (-l)) * val l B x y := by
  have h : ∀ a o, Real.exp (l * (claim B x y).queue a o) = Real.exp (l * B.queue a o) -
      (1 - Real.exp (-l)) * if Touches B.free x y a o then wt l (B.queue a o) else 0 := by
    intro a o
    unfold claim wt
    by_cases h1 : Touches B.free x y a o
    · by_cases h2 : 1 ≤ B.queue a o
      · simp only [h1, h2, ite_true, Nat.cast_sub h2]
        rw [show l * ((B.queue a o : ℝ) - (1 : ℕ)) = l * B.queue a o + -l by push_cast; ring,
          Real.exp_add]
        ring
      · simp [h1, show B.queue a o = 0 by omega]
    · simp [h1]
  unfold total val
  rw [← sum_touches hxy (fun a o => wt l (B.queue a o)), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun o _ => h a o

lemma sum_row_le (F : SimpleGraph V) (f : Option V → ℝ) (y : V) :
    (∑ o, if InRow F o y then f o + 1 else 0) ≤
      (∑ o, if InRow F o y then f o else 0) + (Fintype.card V + 1) := by
  have h2 : (∑ _o : Option V, (1 : ℝ)) = Fintype.card V + 1 := by simp
  rw [← h2, ← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  split_ifs <;> simp

lemma exp_le_wt (l : ℝ) (k : ℕ) : Real.exp (l * k) ≤ wt l k + 1 := by
  unfold wt
  split_ifs with h
  · linarith
  · simp [show k = 0 by omega]

/-- A rise by `r` of the queues that `uv` touches. -/
lemma raise_total {l : ℝ} (hl : 0 ≤ l) (B : Board V) {u v : V} (huv : u ≠ v) (r : ℕ) :
    total l (fun a o => B.queue a o + if Touches B.free u v a o then r else 0) ≤
      total l B.queue + (Real.exp (l * r) - 1) * (val l B u v + 2 * (Fintype.card V + 1)) := by
  have hE : 0 ≤ Real.exp (l * r) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have h : ∀ a o, Real.exp (l * ((B.queue a o + if Touches B.free u v a o then r else 0 : ℕ) : ℝ)) ≤
      Real.exp (l * B.queue a o) + (Real.exp (l * r) - 1) *
        if Touches B.free u v a o then wt l (B.queue a o) + 1 else 0 := by
    intro a o
    by_cases h1 : Touches B.free u v a o
    · simp only [h1, ite_true]
      rw [show l * ((B.queue a o + r : ℕ) : ℝ) = l * r + l * B.queue a o by push_cast; ring, Real.exp_add]
      have := mul_le_mul_of_nonneg_left (exp_le_wt l (B.queue a o)) hE
      linarith
    · simp [h1]
  have h2 : ∑ a, ∑ o, (if Touches B.free u v a o then wt l (B.queue a o) + 1 else 0) ≤
      val l B u v + 2 * (Fintype.card V + 1) := by
    rw [sum_touches huv (fun a o => wt l (B.queue a o) + 1)]
    have h3 := sum_row_le B.free (fun o => wt l (B.queue u o)) v
    have h4 := sum_row_le B.free (fun o => wt l (B.queue v o)) u
    unfold val
    linarith
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h2 hE) _)
  unfold total
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun o _ => h a o

lemma raise_val {l : ℝ} (hl : 0 ≤ l) (F : SimpleGraph V) (Q Q' : V → Option V → ℕ) (r : ℕ)
    (h : ∀ a o, Q' a o ≤ Q a o + r) (x y : V) :
    val l ⟨F, Q'⟩ x y ≤ Real.exp (l * r) * (val l ⟨F, Q⟩ x y + 2 * (Fintype.card V + 1)) := by
  have key : ∀ x y, (∑ o, if InRow F o y then wt l (Q' x o) else 0) ≤
      Real.exp (l * r) * ((∑ o, if InRow F o y then wt l (Q x o) else 0) + (Fintype.card V + 1)) := by
    intro x y
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_row_le F (fun o => wt l (Q x o)) y)
      (Real.exp_pos _).le)
    rw [mul_sum]
    refine sum_le_sum fun o _ => ?_
    split_ifs
    · refine (wt_mono hl (h x o)).trans ?_
      have h1 : wt l (Q x o + r) ≤ Real.exp (l * ((Q x o + r : ℕ) : ℝ)) := by
        unfold wt; split_ifs
        · rfl
        · positivity
      refine h1.trans ?_
      rw [show l * ((Q x o + r : ℕ) : ℝ) = l * r + l * Q x o by push_cast; ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_wt _ _) (Real.exp_pos _).le
    · simp
  have h1 := key x y
  have h2 := key y x
  unfold val
  linarith

/-! ### The claims of a turn -/

namespace Greedy

variable {l : ℝ} {c : ℕ} {B B' : Board V}

lemma free_le (h : Greedy l c B B') : B'.free ≤ B.free := by
  induction h with
  | done | skip => exact le_rfl
  | step x y _ _ _ ih => exact ih.trans (SimpleGraph.deleteEdges_le _)

lemma queue_le (h : Greedy l c B B') (a : V) (o : Option V) : B'.queue a o ≤ B.queue a o := by
  induction h with
  | done | skip => exact le_rfl
  | step x y _ _ _ ih => exact ih.trans (Nat.sub_le _ _)

lemma closes (h : Greedy l c B B') : ∃ E : Finset (Sym2 V), E.card ≤ c ∧
    ∀ a b, B.free.Adj a b → ¬ B'.free.Adj a b → s(a, b) ∈ E := by
  induction h with
  | done | skip => exact ⟨∅, by simp, fun a b h1 h2 => absurd h1 h2⟩
  | @step c B B' x y _ _ _ ih =>
    obtain ⟨E, h1, h2⟩ := ih
    refine ⟨insert s(x, y) E, (card_insert_le _ _).trans (by omega), fun a b h3 h4 => ?_⟩
    rw [mem_insert]
    by_cases h5 : s(a, b) = s(x, y)
    · exact .inl h5
    · exact .inr (h2 a b (by simpa [claim, SimpleGraph.deleteEdges_adj] using ⟨h3, by simpa using h5⟩) h4)

/-- **The comparison.** Every pair that is free after the claims was free before each of them, with a
value at least as large. So each claim was worth at least that much. -/
lemma falls (h : Greedy l c B B') (hl : 0 ≤ l) : total l B'.queue ≤ total l B.queue ∧
    ∀ x y, B'.free.Adj x y →
      total l B'.queue ≤ total l B.queue - c * (1 - Real.exp (-l)) * val l B' x y := by
  have hc : 0 ≤ 1 - Real.exp (-l) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  induction h with
  | done => exact ⟨le_rfl, by simp⟩
  | skip c B h => exact ⟨le_rfl, fun x y hxy => absurd hxy (h x y)⟩
  | @step c B B' x y hf hmax hr ih =>
    have h1 := claim_total (l := l) B hf.ne
    refine ⟨ih.1.trans ?_, fun a b hab => (ih.2 a b hab).trans ?_⟩
    · rw [h1]; linarith [mul_nonneg hc (val_nonneg l B x y)]
    · have h2 : (claim B x y).free ≤ B.free := SimpleGraph.deleteEdges_le _
      have h3 := hmax a b (h2 (hr.free_le hab))
      have h4 : val l B' a b ≤ val l B a b :=
        val_mono hl (hr.free_le.trans h2) (fun a o => (hr.queue_le a o).trans (Nat.sub_le _ _)) a b
      have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) hc
      rw [h1]; push_cast; linarith

lemma exist (l : ℝ) (c : ℕ) (B : Board V) : ∃ B', Greedy l c B B' := by
  induction c generalizing B with
  | zero => exact ⟨B, .done B⟩
  | succ c ih =>
    by_cases h : ∃ x y, B.free.Adj x y
    · obtain ⟨x₀, y₀, h0⟩ := h
      obtain ⟨⟨x, y⟩, h1, h2⟩ := exists_max_image (univ.filter fun e : V × V => B.free.Adj e.1 e.2)
        (fun e => val l B e.1 e.2) ⟨(x₀, y₀), by simpa using h0⟩
      simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
      obtain ⟨B', hB⟩ := ih (claim B x y)
      exact ⟨B', .step x y h1 h2 hB⟩
    · push Not at h
      exact ⟨B, .skip _ _ h⟩

end Greedy

/-! ### One turn -/

namespace Turn

variable {p : Params} {S S' : State V} {u v : V}

lemma answer (h : Turn p S S' u v) : Answer S.toPos S'.toPos u v :=
  ⟨h.free_uv, h.maker_eq, h.claims.free_le⟩

lemma plain (h : Turn p S S' u v) : PlainTurn p.q S.toPos S'.toPos u v := by
  obtain ⟨E, h1, h2⟩ := h.claims.closes
  have := h.enough
  exact h.answer.plain (c := left p S.toPos u v) (by unfold left; omega) h1 h2

lemma left_le (_ : Turn p S S' u v) : left p S.toPos u v ≤ p.q := Nat.sub_le _ _

end Turn

/-- The arithmetic of one turn. `L = M + 2 (n + 1)`, `M` and `M'` the largest values before and after. -/
lemma turn_num {l q c e L M M' N R b : ℝ} (hb : b = l * q) (hb1 : b ≤ 1) (hl : 0 ≤ l)
    (hc0 : 0 ≤ c) (hcq : c ≤ q) (he0 : 0 ≤ e) (_ : e ≤ c) (hq : 1 ≤ q) (he : 5 * (b * q) ≤ e)
    (hL : L = M + 2 * N) (hM : 0 ≤ M) (hN : 0 ≤ N) (hM' : M' ≤ (1 + 2 * b) * L)
    (hR : R ≤ l * (c - e) * (1 + b)) (hM0 : 0 ≤ M') :
    R * L - c * (l - l ^ 2) * M' + b * M' ≤ b * M + 2 * b * N := by
  have hL0 : 0 ≤ L := by linarith
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hbq : b ≤ b * q := le_mul_of_one_le_right hb0 hq
  have h1 : R * L ≤ l * (c - e) * (1 + b) * L := mul_le_mul_of_nonneg_right hR hL0
  have hlc : l * c ≤ b := by rw [hb]; exact mul_le_mul_of_nonneg_left hcq hl
  have h2 : (q - c + l * c) * M' ≤ (q - c + b) * ((1 + 2 * b) * L) :=
    mul_le_mul (by linarith) hM' hM0 (by linarith)
  have h3 : (c - e) * (1 + b) + (q - c + b) * (1 + 2 * b) ≤ q := by
    have a1 : b * c ≤ b * q := mul_le_mul_of_nonneg_left hcq hb0
    have a2 : 0 ≤ b * c := mul_nonneg hb0 hc0
    have a3 : 0 ≤ e * b := mul_nonneg he0 hb0
    have a4 : b * b ≤ b := by nlinarith
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hL0
  have h5 : l * (((c - e) * (1 + b) + (q - c + b) * (1 + 2 * b)) * L) ≤ l * (q * L) :=
    mul_le_mul_of_nonneg_left h4 hl
  have h6 : l * ((q - c + l * c) * M') ≤ l * ((q - c + b) * ((1 + 2 * b) * L)) :=
    mul_le_mul_of_nonneg_left h2 hl
  have h7 : l * (q * L) = b * M + 2 * b * N := by rw [hL, hb]; ring
  have h8 : l * ((q - c + l * c) * M') = b * M' - c * (l - l ^ 2) * M' := by rw [hb]; ring
  linarith

/-- **One turn.** If `M` bounds all values before the turn, there is a bound `M'` after it such that
`Φ + l q M` has grown by at most `2 l q (n + 1)`. Nothing is asked of the number of claims. -/
theorem Turn.potential {p : Params} {S S' : State V} {u v : V} (h : Turn p S S' u v) (hl : 0 < p.l)
    (hq : 1 ≤ p.q) (hb : p.l * p.q ≤ 1) (he : 5 * (p.l * p.q * p.q) ≤ p.e) {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ x y, S.free.Adj x y → val p.l ⟨S.free, S.queue⟩ x y ≤ M) :
    ∃ M', 0 ≤ M' ∧ (∀ x y, S'.free.Adj x y → val p.l ⟨S'.free, S'.queue⟩ x y ≤ M') ∧
      total p.l S'.queue + p.l * p.q * M' ≤
        total p.l S.queue + p.l * p.q * M + 2 * (p.l * p.q) * (Fintype.card V + 1) := by
  set c := left p S.toPos u v with hcdef
  set r := c - p.e with hr
  have hqR : (1 : ℝ) ≤ p.q := by exact_mod_cast hq
  have hcq : (c : ℝ) ≤ p.q := by exact_mod_cast h.left_le
  have hrc : (r : ℝ) ≤ c := by exact_mod_cast Nat.sub_le _ _
  have hlr : p.l * r ≤ p.l * p.q := mul_le_mul_of_nonneg_left (hrc.trans hcq) hl.le
  have hN : (0 : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by positivity
  have hb0 : 0 ≤ p.l * p.q := by positivity
  have f1 : total p.l S'.queue ≤ total p.l (raised p S u v) := (h.claims.falls hl.le).1
  have f2 : ∀ x y, S'.free.Adj x y → total p.l S'.queue ≤ total p.l (raised p S u v) -
      c * (1 - Real.exp (-p.l)) * val p.l ⟨S'.free, S'.queue⟩ x y := (h.claims.falls hl.le).2
  have hup := raise_total hl.le ⟨S.free, S.queue⟩ h.free_uv.ne r
  have hup' : total p.l (raised p S u v) ≤ total p.l S.queue +
      (Real.exp (p.l * r) - 1) * (M + 2 * (Fintype.card V + 1)) := by
    refine hup.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ ?_) _)
    · linarith [hval u v h.free_uv]
    · exact sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hvb : ∀ x y, S'.free.Adj x y → val p.l ⟨S'.free, S'.queue⟩ x y ≤
      Real.exp (p.l * r) * (M + 2 * (Fintype.card V + 1)) := by
    intro x y hxy
    have h1 : val p.l ⟨S'.free, S'.queue⟩ x y ≤ val p.l ⟨S.free, raised p S u v⟩ x y :=
      val_mono (B := ⟨S'.free, S'.queue⟩) (C := ⟨S.free, raised p S u v⟩) hl.le h.plain.free_le
        (fun a o => h.claims.queue_le a o) x y
    refine h1.trans ((raise_val hl.le S.free S.queue _ r (fun a o => ?_) x y).trans ?_)
    · unfold raised; split_ifs <;> omega
    · exact mul_le_mul_of_nonneg_left (by linarith [hval x y (h.plain.free_le hxy)]) (Real.exp_pos _).le
  -- the largest value after the turn
  by_cases hex : ∃ x y, S'.free.Adj x y
  swap
  · push Not at hex
    refine ⟨0, le_rfl, fun x y hxy => absurd hxy (hex x y), ?_⟩
    have hx : Real.exp (p.l * r) - 1 ≤ p.l * r * (1 + p.l * p.q) := by
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := p.l * r)
        (abs_le.2 ⟨by linarith [show 0 ≤ p.l * r by positivity], hlr.trans hb⟩))).2
      nlinarith [mul_le_mul_of_nonneg_left hlr (show 0 ≤ p.l * r by positivity)]
    by_cases hce : p.e ≤ c
    · have hrr : (r : ℝ) = c - p.e := Nat.cast_sub hce
      have := turn_num (R := Real.exp (p.l * r) - 1) (l := p.l) (q := p.q) (c := c) (e := p.e) (M := M) (M' := 0)
        (N := (Fintype.card V : ℝ) + 1) rfl hb hl.le (Nat.cast_nonneg _) hcq (Nat.cast_nonneg _)
        (by exact_mod_cast hce) hqR he rfl hM hN (by positivity) (by rw [← hrr]; exact hx) le_rfl
      linarith
    · have hr0 : r = 0 := by omega
      rw [hr0] at hup'
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero] at hup' ⊢
      have : 0 ≤ p.l * p.q * M := by positivity
      have : 0 ≤ 2 * (p.l * p.q) * ((Fintype.card V : ℝ) + 1) := by positivity
      linarith
  obtain ⟨x₀, y₀, h0⟩ := hex
  obtain ⟨⟨x, y⟩, h1, h2⟩ := exists_max_image (univ.filter fun e : V × V => S'.free.Adj e.1 e.2)
    (fun e => val p.l ⟨S'.free, S'.queue⟩ e.1 e.2) ⟨(x₀, y₀), by simpa using h0⟩
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
  refine ⟨val p.l ⟨S'.free, S'.queue⟩ x y, val_nonneg _ _ _ _, h2, ?_⟩
  have g1 := f2 x y h1
  have g2 := hvb x y h1
  have g3 := val_nonneg p.l ⟨S'.free, S'.queue⟩ x y
  have g2' : r = 0 → val p.l ⟨S'.free, S'.queue⟩ x y ≤ M := by
    intro hr0
    refine le_trans (val_mono (C := ⟨S.free, S.queue⟩) hl.le h.plain.free_le (fun a o => ?_) x y)
      (hval x y (h.plain.free_le h1))
    refine (h.claims.queue_le a o).trans_eq ?_
    simp only [raised, ← hcdef, ← hr, hr0, ite_self, add_zero]
  generalize val p.l ⟨S'.free, S'.queue⟩ x y = M' at *
  have hfall : (c : ℝ) * (p.l - p.l ^ 2) * M' ≤ c * (1 - Real.exp (-p.l)) * M' := by
    have hl1 : p.l ≤ 1 := by nlinarith
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -p.l)
      (abs_le.2 ⟨by linarith, by linarith⟩))).2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) g3
  have hx := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := p.l * r)
    (abs_le.2 ⟨by linarith [show 0 ≤ p.l * r by positivity], hlr.trans hb⟩))).2
  have hx1 : Real.exp (p.l * r) - 1 ≤ p.l * r * (1 + p.l * p.q) := by
    nlinarith [mul_le_mul_of_nonneg_left hlr (show 0 ≤ p.l * r by positivity)]
  by_cases hce : p.e ≤ c
  · have hrr : (r : ℝ) = c - p.e := Nat.cast_sub hce
    have hx2 : Real.exp (p.l * r) ≤ 1 + 2 * (p.l * p.q) := by
      nlinarith [mul_le_mul_of_nonneg_left hlr (show 0 ≤ p.l * r by positivity)]
    have := turn_num (R := Real.exp (p.l * r) - 1) (l := p.l) (q := p.q) (c := c) (e := p.e) (M := M) (M' := M')
      (N := (Fintype.card V : ℝ) + 1) rfl hb hl.le (Nat.cast_nonneg _) hcq (Nat.cast_nonneg _)
      (by exact_mod_cast hce) hqR he rfl hM hN
      (g2.trans (mul_le_mul_of_nonneg_right hx2 (by positivity))) (by rw [← hrr]; exact hx1) g3
    linarith
  · have hr0 : r = 0 := by omega
    have g4 : M' ≤ M := g2' hr0
    have g5 : 0 ≤ (c : ℝ) * (p.l - p.l ^ 2) * M' := by
      have : p.l ^ 2 ≤ p.l := by nlinarith
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) g3
    have g6 := mul_le_mul_of_nonneg_left g4 hb0
    have g7 : 0 ≤ 2 * (p.l * p.q) * ((Fintype.card V : ℝ) + 1) := by positivity
    rw [hr0] at hup'
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, sub_self, zero_mul, add_zero] at hup'
    linarith


/-! ### Runs -/

namespace Run

variable {p : Params} {N : ℕ} {S : ℕ → State V} {u v : ℕ → V}

lemma maker_not_free (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) :
    ∀ a b, (S t).maker.Adj a b → ¬ (S t).free.Adj a b := by
  induction t with
  | zero => rw [h.start]; intro a b h1; exact absurd h1 (by simp)
  | succ t ih => exact (h.turn t ht).answer.maker_not_free (ih (by omega))

/-- At most `n²` turns are played. -/
lemma turns_le (h : Run p N S u v) : N ≤ Fintype.card V ^ 2 := by
  have key : ∀ t ≤ N, t ≤ (univ.filter fun e : V × V => (S t).maker.Adj e.1 e.2).card := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hT := (h.turn t ht).answer
      refine (Nat.succ_le_succ (ih (by omega))).trans (card_lt_card ?_)
      refine (ssubset_iff_of_subset fun e he => ?_).2 ⟨(u t, v t), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at he ⊢
        exact (hT.maker_adj _ _).2 (.inl he)
      · simp only [mem_filter, mem_univ, true_and]
        exact (hT.maker_adj _ _).2 (.inr (ends_left _ _))
      · simp only [mem_filter, mem_univ, true_and]
        exact fun a => h.maker_not_free (by omega) _ _ a hT.free_uv
  refine (key N le_rfl).trans ((card_le_univ _).trans_eq ?_)
  rw [Fintype.card_prod, sq]

/-- **Theorem ST2, finite form.** Let `l q ≤ 1` and `5 l q² ≤ e`. Then after every turn of every run of
rule R all queues are at most `4 log (2 n) / l`. Nothing is asked of the number of claims in a turn. -/
theorem queue_le (h : Run p N S u v) (hl : 0 < p.l) (hq : 1 ≤ p.q) (hb : p.l * p.q ≤ 1)
    (he : 5 * (p.l * p.q * p.q) ≤ p.e) {t : ℕ} (ht : t ≤ N) (a : V) (o : Option V) :
    ((S t).queue a o : ℝ) ≤ 4 * Real.log (2 * Fintype.card V) / p.l := by
  set n := Fintype.card V with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨a⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hb0 : 0 ≤ p.l * p.q := by positivity
  have key : ∀ t ≤ N, ∃ M, 0 ≤ M ∧ (∀ x y, (S t).free.Adj x y → val p.l ⟨(S t).free, (S t).queue⟩ x y ≤ M) ∧
      total p.l (S t).queue + p.l * p.q * M ≤ n * (n + 1) + t * (2 * (p.l * p.q) * (n + 1)) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨0, le_rfl, fun x y _ => ?_, ?_⟩
      · rw [h.start]; simp [val, wt]
      · rw [h.start]; simp only [total, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, sum_const,
          card_univ, Fintype.card_option, nsmul_eq_mul, mul_one, add_zero, ← hn]
        push_cast; exact le_rfl
    | succ t ih =>
      obtain ⟨M, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨M', h4, h5, h6⟩ := (h.turn t ht).potential hl hq hb he h1 h2
      refine ⟨M', h4, h5, ?_⟩
      push_cast
      linarith
  obtain ⟨M, h1, -, h3⟩ := key t ht
  have h4 : Real.exp (p.l * (S t).queue a o) ≤ total p.l (S t).queue := by
    unfold total
    refine le_trans ?_ (single_le_sum (f := fun a => ∑ o, Real.exp (p.l * (S t).queue a o))
      (fun _ _ => by positivity) (mem_univ a))
    exact single_le_sum (f := fun o => Real.exp (p.l * (S t).queue a o)) (fun _ _ => by positivity)
      (mem_univ o)
  have h5 : (t : ℝ) ≤ n ^ 2 := by exact_mod_cast ht.trans h.turns_le
  have h6 : (t : ℝ) * (2 * (p.l * p.q) * (n + 1)) ≤ n ^ 2 * (2 * 1 * (n + 1)) :=
    mul_le_mul h5 (by gcongr) (by positivity) (by positivity)
  have h7 : 0 ≤ p.l * p.q * M := by positivity
  have h8 : Real.exp (p.l * (S t).queue a o) ≤ (2 * (n : ℝ)) ^ 4 := by
    have e1 : (n : ℝ) ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hnR (by norm_num)
    have e2 : (n : ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hnR (by norm_num)
    have e3 : (n : ℝ) ≤ n ^ 4 := le_self_pow₀ hnR (by norm_num)
    nlinarith
  have h9 := (Real.le_log_iff_exp_le (by positivity)).2 h8
  rw [Real.log_pow] at h9
  rw [le_div_iff₀ hl]
  push_cast at h9
  linarith

end Run

end RuleR
