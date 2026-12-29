import StarDefs
import RuleRMain

/-!
# Rule R+D: the potential, the queues, and Theorem PS2
-/

namespace StarTwins

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open RuleR (Answer freeAfter freeAfter_adj oth ends_oth)
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V]

/-- What the exponents, the share and the slack have to satisfy. `κ = max l₁ l₂`. -/
structure Fits (p : Params) (κ : ℝ) : Prop where
  l₁0 : 0 < p.l₁
  l₂0 : 0 < p.l₂
  l₁κ : p.l₁ ≤ κ
  l₂κ : p.l₂ ≤ κ
  th0 : 0 ≤ p.th
  th1 : p.th ≤ 1
  q1 : 1 ≤ p.q
  b1 : κ * p.q ≤ 1
  pay : p.th * p.q + κ * p.q * p.q ≤ p.e

variable {p : Params} {κ : ℝ}

/-! ### Weights and values -/

lemma start_pos (τ : Test V) : 0 < start τ := by
  rcases τ with r | R
  · exact one_pos
  · exact inv_pos.2 (by positivity)

lemma rate_pos (hp : Fits p κ) (τ : Test V) : 0 < rate p τ := by
  rcases τ with r | R
  · exact hp.l₁0
  · exact hp.l₂0

lemma rate_le (hp : Fits p κ) (τ : Test V) : rate p τ ≤ κ := by
  rcases τ with r | R
  · exact hp.l₁κ
  · exact hp.l₂κ

/-- The weight of a test with queue `k`. -/
noncomputable def wt (p : Params) (τ : Test V) (k : ℕ) : ℝ :=
  start τ * (1 - Real.exp (-rate p τ)) * Real.exp (rate p τ * k)

lemma fall_nonneg (hp : Fits p κ) (τ : Test V) : 0 ≤ 1 - Real.exp (-rate p τ) :=
  sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith [rate_pos hp τ]))

lemma wt_nonneg (hp : Fits p κ) (τ : Test V) (k : ℕ) : 0 ≤ wt p τ k :=
  mul_nonneg (mul_nonneg (start_pos τ).le (fall_nonneg hp τ)) (Real.exp_pos _).le

lemma wt_mono (hp : Fits p κ) (τ : Test V) {j k : ℕ} (h : j ≤ k) : wt p τ j ≤ wt p τ k :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast h)
    (rate_pos hp τ).le)) (mul_nonneg (start_pos τ).le (fall_nonneg hp τ))

lemma val_eq (B : Board V) (x y : V) :
    val p B x y = ∑ τ, if Has B.free τ x y ∧ 1 ≤ B.queue τ then wt p τ (B.queue τ) else 0 := by
  unfold val phi
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun τ _ => ?_
  unfold claim wt
  by_cases h1 : Has B.free τ x y
  · by_cases h2 : 1 ≤ B.queue τ
    · simp only [h1, h2, and_self, ite_true, Nat.cast_sub h2]
      rw [show rate p τ * ((B.queue τ : ℝ) - (1 : ℕ)) = -rate p τ + rate p τ * B.queue τ by
        push_cast; ring, Real.exp_add]
      ring
    · simp [h1, show B.queue τ = 0 by omega]
  · simp [h1]

lemma val_nonneg (hp : Fits p κ) (B : Board V) (x y : V) : 0 ≤ val p B x y := by
  rw [val_eq]; exact sum_nonneg fun τ _ => by split_ifs <;> simp [wt_nonneg hp]

lemma has_mono {F G : SimpleGraph V} (h : F ≤ G) {τ : Test V} {x y : V} (hz : Has F τ x y) :
    Has G τ x y := by
  rcases τ with r | R
  · exact hz.imp (fun a => ⟨a.1, RuleR.inRow_mono h a.2⟩) fun a => ⟨a.1, RuleR.inRow_mono h a.2⟩
  · exact hz

lemma val_mono (hp : Fits p κ) {B C : Board V} (h1 : B.free ≤ C.free) (h2 : ∀ τ, B.queue τ ≤ C.queue τ)
    (x y : V) : val p B x y ≤ val p C x y := by
  rw [val_eq, val_eq]
  refine sum_le_sum fun τ _ => ?_
  by_cases h : Has B.free τ x y ∧ 1 ≤ B.queue τ
  · rw [ite_eq_left h, ite_eq_left ⟨has_mono h1 h.1, h.2.trans (h2 τ)⟩]; exact wt_mono hp τ (h2 τ)
  · rw [ite_eq_right h]; split_ifs <;> simp [wt_nonneg hp]

lemma phi_mono (hp : Fits p κ) {Q Q' : Test V → ℕ} (h : ∀ τ, Q τ ≤ Q' τ) : phi p Q ≤ phi p Q' :=
  sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h τ) (rate_pos hp τ).le)) (start_pos τ).le

/-- The weights of the tests that contain a pair, all queues `0`. -/
lemma sum_start (hp : Fits p κ) (F : SimpleGraph V) {x y : V} (hxy : x ≠ y) :
    ∑ τ, (if Has F τ x y then start τ * (1 - Real.exp (-rate p τ)) else 0) ≤
      κ * (2 * Fintype.card V + 3) := by
  have hκ : 0 ≤ κ := hp.l₁0.le.trans hp.l₁κ
  have h1 : ∀ τ : Test V, (if Has F τ x y then start τ * (1 - Real.exp (-rate p τ)) else 0) ≤
      κ * if Has F τ x y then start τ else 0 := by
    intro τ
    split_ifs
    · have h2 : 1 - Real.exp (-rate p τ) ≤ rate p τ := by linarith [Real.add_one_le_exp (-rate p τ)]
      rw [mul_comm κ]
      exact mul_le_mul_of_nonneg_left (h2.trans (rate_le hp τ)) (start_pos τ).le
    · simp
  refine (sum_le_sum fun τ _ => h1 τ).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  rw [Fintype.sum_sum_type]
  have h3 : ∑ r : V × Option V, (if Has F (.inl r) x y then start (.inl r : Test V) else 0) ≤
      2 * Fintype.card V + 2 := by
    rw [Fintype.sum_prod_type]
    have := RuleR.sum_touches (F := F) hxy (fun _ _ => (1 : ℝ))
    simp only [Has, start, Sum.elim_inl]
    refine this.le.trans ?_
    have h4 : ∀ z, (∑ o : Option V, if RuleR.InRow F o z then (1 : ℝ) else 0) ≤ Fintype.card V + 1 := by
      intro z
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun o _ => by split_ifs <;> norm_num).trans ?_
      simp
    linarith [h4 x, h4 y]
  have h5 : ∑ R : Finset V × Finset V, (if Has F (.inr R) x y then start (.inr R : Test V) else 0) ≤ 1 := by
    refine (sum_le_sum (g := fun _ => (4 ^ Fintype.card V : ℝ)⁻¹) fun R _ => ?_).trans ?_
    · split_ifs
      · exact le_rfl
      · positivity
    · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset, nsmul_eq_mul]
      push_cast
      rw [← mul_pow]
      norm_num
  linarith

/-- The value with a weight also for the tests of queue `0`. -/
lemma full_le (hp : Fits p κ) (B : Board V) {x y : V} (hxy : x ≠ y) :
    ∑ τ, (if Has B.free τ x y then wt p τ (B.queue τ) else 0) ≤
      val p B x y + κ * (2 * Fintype.card V + 3) := by
  rw [val_eq]
  refine le_trans ?_ (add_le_add_right (sum_start hp B.free hxy) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun τ _ => ?_
  have h0 := mul_nonneg (start_pos τ).le (fall_nonneg hp τ)
  by_cases h1 : Has B.free τ x y
  · by_cases h2 : 1 ≤ B.queue τ
    · simp only [h1, h2, and_self, ite_true]; linarith
    · simp [h1, wt, show B.queue τ = 0 by omega]
  · simp [h1]

/-- `e^(l r) - 1 ≤ r e^(l r) (1 - e^(-l))`. -/
lemma exp_rise {l : ℝ} (_ : 0 ≤ l) (r : ℕ) :
    Real.exp (l * r) - 1 ≤ r * Real.exp (l * r) * (1 - Real.exp (-l)) := by
  have h1 := one_add_mul_le_pow (a := Real.exp (-l) - 1) (by linarith [Real.exp_pos (-l)]) r
  have h2 : (1 + (Real.exp (-l) - 1)) ^ r * Real.exp (l * r) = 1 := by
    rw [add_sub_cancel, ← Real.exp_nat_mul, ← Real.exp_add]; simp; ring
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (l * r)).le
  rw [h2] at h3
  linarith

lemma raise_phi (hp : Fits p κ) (B : Board V) {u v : V} (huv : u ≠ v) {r : ℕ} (hr : r ≤ p.q) :
    phi p (fun τ => B.queue τ + if Has B.free τ u v then r else 0) ≤ phi p B.queue +
      r * Real.exp (κ * p.q) * (val p B u v + κ * (2 * Fintype.card V + 3)) := by
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (full_le hp B huv) (by positivity)) _)
  unfold phi
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun τ _ => ?_
  by_cases h1 : Has B.free τ u v
  · simp only [h1, ite_true]
    have h2 : Real.exp (rate p τ * r) ≤ Real.exp (κ * p.q) := by
      refine Real.exp_le_exp.2 (mul_le_mul (rate_le hp τ) (by exact_mod_cast hr) (Nat.cast_nonneg _) ?_)
      exact (rate_pos hp τ).le.trans (rate_le hp τ)
    have h3 := (exp_rise (rate_pos hp τ).le r).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)) (fall_nonneg hp τ))
    have h4 : 0 ≤ start τ * Real.exp (rate p τ * B.queue τ) :=
      mul_nonneg (start_pos τ).le (Real.exp_pos _).le
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    rw [show rate p τ * ((B.queue τ + r : ℕ) : ℝ) = rate p τ * B.queue τ + rate p τ * r by push_cast; ring,
      Real.exp_add]
    unfold wt
    linarith
  · simp [h1]

lemma raise_val (hp : Fits p κ) (B : Board V) {x y : V} (hxy : x ≠ y) {r : ℕ} (hr : r ≤ p.q)
    {Q : Test V → ℕ} (hQ : ∀ τ, Q τ ≤ B.queue τ + r) : val p ⟨B.free, Q⟩ x y ≤
      Real.exp (κ * p.q) * (val p B x y + κ * (2 * Fintype.card V + 3)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (full_le hp B hxy) (Real.exp_pos _).le)
  rw [val_eq, mul_sum]
  refine sum_le_sum fun τ _ => ?_
  by_cases h1 : Has B.free τ x y
  · have h2 : Real.exp (rate p τ * r) ≤ Real.exp (κ * p.q) := by
      refine Real.exp_le_exp.2 (mul_le_mul (rate_le hp τ) (by exact_mod_cast hr) (Nat.cast_nonneg _) ?_)
      exact (rate_pos hp τ).le.trans (rate_le hp τ)
    have h3 : wt p τ (Q τ) ≤ Real.exp (κ * p.q) * wt p τ (B.queue τ) := by
      refine (wt_mono hp τ (hQ τ)).trans ?_
      have h4 : wt p τ (B.queue τ + r) = Real.exp (rate p τ * r) * wt p τ (B.queue τ) := by
        unfold wt
        rw [show rate p τ * ((B.queue τ + r : ℕ) : ℝ) = rate p τ * B.queue τ + rate p τ * r by
          push_cast; ring, Real.exp_add]
        ring
      rw [h4]
      exact mul_le_mul_of_nonneg_right h2 (wt_nonneg hp τ _)
    simp only [h1, true_and, ite_true]
    split_ifs
    · exact h3
    · exact mul_nonneg (Real.exp_pos _).le (wt_nonneg hp τ _)
  · simp [h1]

/-! ### Counting pairs -/

/-- The number of edges of a graph. -/
noncomputable def pairs (G : SimpleGraph V) : ℕ := (univ.filter fun e : Sym2 V => e ∈ G.edgeSet).card

lemma pairs_mono {F G : SimpleGraph V} (h : F ≤ G) : pairs F ≤ pairs G :=
  card_le_card fun e he => by
    simp only [mem_filter, mem_univ, true_and] at he ⊢
    exact SimpleGraph.edgeSet_mono h he

lemma pairs_delete (G : SimpleGraph V) (x y : V) :
    pairs (G.deleteEdges {s(x, y)}) + (if G.Adj x y then 1 else 0) = pairs G := by
  unfold pairs
  by_cases h : G.Adj x y
  · rw [ite_eq_left h]
    have h1 : (univ.filter fun e : Sym2 V => e ∈ (G.deleteEdges {s(x, y)}).edgeSet) =
        (univ.filter fun e : Sym2 V => e ∈ G.edgeSet).erase s(x, y) := by
      ext e
      simp only [SimpleGraph.edgeSet_deleteEdges, mem_filter, mem_univ, true_and, mem_erase, Set.mem_sdiff,
        Set.mem_singleton_iff]
      tauto
    have h2 := card_erase_add_one (s := univ.filter fun e : Sym2 V => e ∈ G.edgeSet) (a := s(x, y))
      (by simpa using h)
    rw [← h1] at h2
    convert h2
  · rw [ite_eq_right h, add_zero]
    congr 1
    ext e
    simp only [SimpleGraph.edgeSet_deleteEdges, mem_filter, mem_univ, true_and, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨fun a => a.1, fun a => ⟨a, fun b => h ?_⟩⟩
    rw [b] at a; exact a

lemma pairs_pos {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : 0 < pairs G :=
  card_pos.2 ⟨s(x, y), by simpa using h⟩

lemma pairs_eq_zero {G : SimpleGraph V} (h : ∀ x y, ¬ G.Adj x y) : pairs G = 0 := by
  unfold pairs
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e _
  induction e using Sym2.ind with
  | _ x y => exact h x y

/-- What a set of answers to `uv` closes: the pair itself and the threats in a graph `K`. -/
lemma pairs_after (P : Pos V) {u v : V} (huv : P.free.Adj u v) (K : SimpleGraph V) :
    pairs (freeAfter P u v ⊓ K) + ((threats P u v).filter fun w => K.Adj u w).card +
      ((threats P v u).filter fun w => K.Adj v w).card + (if K.Adj u v then 1 else 0) =
        pairs (P.free ⊓ K) := by
  have inj : ∀ a : V, Function.Injective fun w => s(a, w) := fun a x y h => Sym2.congr_right.1 h
  rw [← card_image_of_injective _ (inj u), ← card_image_of_injective _ (inj v)]
  have h1 : (if K.Adj u v then 1 else 0) = (if K.Adj u v then {s(u, v)} else ∅ : Finset (Sym2 V)).card := by
    split_ifs <;> simp
  rw [h1]
  unfold pairs
  have hne := huv.ne
  rw [← card_union_of_disjoint, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | _ x y =>
    simp only [mem_union, mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj,
      mem_image, mem_threats]
    constructor
    · rintro (((⟨h, k⟩ | ⟨w, ⟨⟨h2, h3⟩, k⟩, h4⟩) | ⟨w, ⟨⟨h2, h3⟩, k⟩, h4⟩) | h)
      · exact ⟨(freeAfter_adj h).1, k⟩
      · rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet, ← h4]; exact ⟨h3, k⟩
      · rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet, ← h4]; exact ⟨h3, k⟩
      · split_ifs at h with k
        · rw [mem_singleton] at h
          rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet, h]; exact ⟨huv, k⟩
        · simp at h
    · rintro ⟨h, k⟩
      by_cases hf : (freeAfter P u v).Adj x y
      · exact .inl (.inl (.inl ⟨hf, k⟩))
      have hh : ∃ a b, Ends u v a b ∧
          ((x = a ∧ (y = b ∨ P.maker.Adj b y)) ∨ (y = a ∧ (x = b ∨ P.maker.Adj b x))) := by
        by_contra hc
        push Not at hc
        refine hf ⟨h, fun a b e => ⟨fun hx => ?_, fun hy => ?_⟩⟩
        · exact (hc a b e).1 hx
        · exact (hc a b e).2 hy
      have two : ∀ a b, Ends u v a b → ∀ y, P.free.Adj a y → K.Adj a y → (y = b ∨ P.maker.Adj b y) →
          (∃ w, (((P.maker.Adj v w ∧ P.free.Adj u w) ∧ K.Adj u w) ∧ s(u, w) = s(a, y))) ∨
          (∃ w, (((P.maker.Adj u w ∧ P.free.Adj v w) ∧ K.Adj v w) ∧ s(v, w) = s(a, y))) ∨
          s(a, y) ∈ (if K.Adj u v then {s(u, v)} else ∅ : Finset (Sym2 V)) := by
        rintro a b e y hy hk (rfl | hm)
        · right; right
          rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hk]
          · simp [hk.symm]
        · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl ⟨y, ⟨⟨hm, hy⟩, hk⟩, rfl⟩
          · exact .inr (.inl ⟨y, ⟨⟨hm, hy⟩, hk⟩, rfl⟩)
      obtain ⟨a, b, e, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ := hh
      · rcases two x b e y h k h2 with h3 | h3 | h3
        · exact .inl (.inl (.inr h3))
        · exact .inl (.inr h3)
        · exact .inr h3
      · rcases two y b e x h.symm k.symm h2 with h3 | h3 | h3
        · rw [Sym2.eq_swap (a := y)] at h3; exact .inl (.inl (.inr h3))
        · rw [Sym2.eq_swap (a := y)] at h3; exact .inl (.inr h3)
        · rw [Sym2.eq_swap (a := y)] at h3; exact .inr h3
  · rw [disjoint_left]
    intro e he h
    split_ifs at h with k
    · rw [mem_singleton] at h
      subst h
      simp only [mem_union, mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj,
        mem_image, mem_threats] at he
      rcases he with (h | ⟨w, ⟨⟨h2, h3⟩, -⟩, h4⟩) | ⟨w, ⟨⟨h2, h3⟩, -⟩, h4⟩
      · exact (freeAfter_adj h.1).2.1 (ends_left _ _)
      · have : w = v := inj u h4
        exact h2.ne this.symm
      · have : w = u := inj v (h4.trans Sym2.eq_swap)
        exact h2.ne this.symm
    · simp at h
  · rw [disjoint_left]
    intro e he h
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_image, mem_threats] at he h
    obtain ⟨w, ⟨⟨h2, h3⟩, k⟩, rfl⟩ := h
    rcases he with h | ⟨w', ⟨⟨h2', h3'⟩, -⟩, h4⟩
    · exact (freeAfter_adj h.1).2.2 u (ends_right _ _) (mem_threats.2 ⟨h2, h3⟩)
    · rcases Sym2.eq_iff.1 h4 with ⟨a, -⟩ | ⟨a, b⟩
      · exact hne a
      · exact h2.ne a
  · rw [disjoint_left]
    intro e he h
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_threats] at he h
    obtain ⟨w, ⟨⟨h2, h3⟩, k⟩, rfl⟩ := h
    exact (freeAfter_adj he.1).2.2 v (ends_left _ _) (mem_threats.2 ⟨h2, h3⟩)

/-! ### The claims of a turn -/

lemma claim_free_le (B : Board V) (x y : V) : (claim B x y).free ≤ B.free :=
  SimpleGraph.deleteEdges_le _

lemma claim_queue_le (B : Board V) (x y : V) (τ : Test V) : (claim B x y).queue τ ≤ B.queue τ :=
  Nat.sub_le _ _

namespace Direct

variable {M : SimpleGraph V} {x : V} {m k : ℕ} {B B' : Board V}

lemma free_le (h : Direct M x m k B B') : B'.free ≤ B.free := by
  induction h with
  | done | stop => exact le_rfl
  | step y _ _ _ ih => exact ih.trans (claim_free_le _ _ _)

lemma queue_le (h : Direct M x m k B B') (τ : Test V) : B'.queue τ ≤ B.queue τ := by
  induction h with
  | done | stop => exact le_rfl
  | step y _ _ _ ih => exact ih.trans (claim_queue_le _ _ _ _)

lemma le (h : Direct M x m k B B') : k ≤ m := by
  induction h with
  | done | stop => exact Nat.zero_le _
  | step y _ _ _ ih => omega

lemma pairs_eq (h : Direct M x m k B B') : pairs B'.free + k = pairs B.free := by
  induction h with
  | done | stop => rfl
  | @step m k B B' y hy _ _ ih =>
    have := pairs_delete B.free x y
    rw [ite_eq_left hy] at this
    simp only [claim] at ih
    omega

lemma exist (M : SimpleGraph V) (x : V) (m : ℕ) (B : Board V) : ∃ k B', Direct M x m k B B' := by
  induction m generalizing B with
  | zero => exact ⟨0, B, .done B⟩
  | succ m ih =>
    by_cases h : ∃ y, B.free.Adj x y
    · obtain ⟨y₀, h0⟩ := h
      obtain ⟨y, h1, h2⟩ := exists_max_image (univ.filter fun y => B.free.Adj x y)
        (fun y => numThreats ⟨M, B.free⟩ x y) ⟨y₀, by simpa using h0⟩
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      obtain ⟨k, B', hB⟩ := ih (claim B x y)
      exact ⟨k + 1, B', .step y h1 h2 hB⟩
    · push Not at h
      exact ⟨0, B, .stop _ B h⟩

end Direct

namespace Greedy

variable {c : ℕ} {B B' : Board V}

lemma free_le (h : Greedy p c B B') : B'.free ≤ B.free := by
  induction h with
  | done | skip => exact le_rfl
  | step x y _ _ _ ih => exact ih.trans (claim_free_le _ _ _)

lemma queue_le (h : Greedy p c B B') (τ : Test V) : B'.queue τ ≤ B.queue τ := by
  induction h with
  | done | skip => exact le_rfl
  | step x y _ _ _ ih => exact ih.trans (claim_queue_le _ _ _ _)

lemma pairs_eq (h : Greedy p c B B') : pairs B'.free = pairs B.free - c := by
  induction h with
  | done => rfl
  | skip c B h => rw [pairs_eq_zero h]; omega
  | @step c B B' x y hy _ _ ih =>
    have := pairs_delete B.free x y
    rw [ite_eq_left hy] at this
    simp only [claim] at ih
    omega

/-- **The comparison.** Every pair free after the claims was free before each of them, with a value at least
as large. -/
lemma falls (h : Greedy p c B B') (hp : Fits p κ) : phi p B'.queue ≤ phi p B.queue ∧
    ∀ x y, B'.free.Adj x y → phi p B'.queue ≤ phi p B.queue - c * val p B' x y := by
  induction h with
  | done => exact ⟨le_rfl, by simp⟩
  | skip c B h => exact ⟨le_rfl, fun x y hxy => absurd hxy (h x y)⟩
  | @step c B B' x y hf hmax hr ih =>
    have h1 : phi p (claim B x y).queue = phi p B.queue - val p B x y := by unfold val; ring
    refine ⟨ih.1.trans (phi_mono hp (claim_queue_le B x y)), fun a b hab => (ih.2 a b hab).trans ?_⟩
    have h3 := hmax a b (claim_free_le B x y (hr.free_le hab))
    have h4 : val p B' a b ≤ val p B a b := val_mono hp (hr.free_le.trans (claim_free_le B x y))
      (fun τ => (hr.queue_le τ).trans (claim_queue_le B x y τ)) a b
    rw [h1]; push_cast; linarith

lemma exist (p : Params) (c : ℕ) (B : Board V) : ∃ B', Greedy p c B B' := by
  induction c generalizing B with
  | zero => exact ⟨B, .done B⟩
  | succ c ih =>
    by_cases h : ∃ x y, B.free.Adj x y
    · obtain ⟨x₀, y₀, h0⟩ := h
      obtain ⟨⟨x, y⟩, h1, h2⟩ := exists_max_image (univ.filter fun e : V × V => B.free.Adj e.1 e.2)
        (fun e => val p B e.1 e.2) ⟨(x₀, y₀), by simpa using h0⟩
      simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
      obtain ⟨B', hB⟩ := ih (claim B x y)
      exact ⟨B', .step x y h1 h2 hB⟩
    · push Not at h
      exact ⟨B, .skip _ _ h⟩

end Greedy

/-- For every free pair with at most `q` threats there is a turn of rule R+D. -/
theorem exists_turn (p : Params) (S : State V) {u v : V} (huv : S.free.Adj u v)
    (hT : numThreats S.toPos u v ≤ p.q) : ∃ S', Turn p S S' u v := by
  obtain ⟨k₁, B₁, h1⟩ := Direct.exist (S.maker ⊔ SimpleGraph.edge u v) u (direct p (left p S.toPos u v))
    ⟨freeAfter S.toPos u v, raised p S u v⟩
  obtain ⟨k₂, B₂, h2⟩ := Direct.exist (S.maker ⊔ SimpleGraph.edge u v) v (direct p (left p S.toPos u v)) B₁
  obtain ⟨B, h3⟩ := Greedy.exist p (left p S.toPos u v - k₁ - k₂) B₂
  exact ⟨⟨⟨S.maker ⊔ SimpleGraph.edge u v, B.free⟩, B.queue⟩, huv, rfl, hT, k₁, k₂, B₁, B₂, h1, h2, h3⟩

/-! ### One turn -/

lemma direct_le (hp : Fits p κ) (c : ℕ) : 2 * (direct p c : ℝ) ≤ p.th * c := by
  have := Nat.floor_le (show 0 ≤ p.th * c / 2 by have := hp.th0; positivity)
  unfold direct; linarith

namespace Turn

variable {S S' : State V} {u v : V}

lemma answer (h : Turn p S S' u v) : Answer S.toPos S'.toPos u v := by
  obtain ⟨k₁, k₂, B₁, B₂, h1, h2, h3⟩ := h.claims
  exact ⟨h.free_uv, h.maker_eq, h3.free_le.trans (h2.free_le.trans h1.free_le)⟩

lemma left_le (_ : Turn p S S' u v) : left p S.toPos u v ≤ p.q := Nat.sub_le _ _

/-- A turn closes `q + 1` pairs, or all. -/
lemma pairs_eq (h : Turn p S S' u v) (hp : Fits p κ) : pairs S'.free = pairs S.free - (p.q + 1) := by
  obtain ⟨k₁, k₂, B₁, B₂, h1, h2, h3⟩ := h.claims
  have e1 := h1.pairs_eq
  have e2 := h2.pairs_eq
  have e3 := h3.pairs_eq
  obtain ⟨K, hK⟩ : ∃ K : SimpleGraph V, K = ⊤ := ⟨_, rfl⟩
  have e4 := pairs_after S.toPos h.free_uv K
  have e5 := h.enough
  have hthr : ∀ a b, ((threats S.toPos a b).filter fun w => K.Adj a w).card =
      (threats S.toPos a b).card := by
    intro a b
    refine congrArg card (filter_true_of_mem fun w hw => ?_)
    rw [hK, SimpleGraph.top_adj]
    exact (mem_threats.1 hw).2.ne
  rw [ite_eq_left (by simpa [hK] using h.free_uv.ne), hK, inf_top_eq, inf_top_eq, ← hK] at e4
  have e6 := hthr u v
  have e7 := hthr v u
  have hk : k₁ + k₂ ≤ left p S.toPos u v := by
    have h5 := direct_le hp (left p S.toPos u v)
    have h6 : (k₁ : ℝ) ≤ _ := Nat.cast_le.2 h1.le
    have h7 : (k₂ : ℝ) ≤ _ := Nat.cast_le.2 h2.le
    have h8 := mul_le_mul_of_nonneg_right hp.th1 (Nat.cast_nonneg (α := ℝ) (left p S.toPos u v))
    exact_mod_cast (by linarith : (k₁ : ℝ) + k₂ ≤ left p S.toPos u v)
  simp only at e1 e2 e3
  unfold left at *
  unfold numThreats at e3 e5 hk
  omega

/-- **One turn.** If `M` bounds all values before the turn, there is a bound `M'` after it such that
`Φ + q M` has grown by at most `q κ (2 n + 3)`. Nothing is asked of the number of claims. -/
theorem potential (h : Turn p S S' u v) (hp : Fits p κ) {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ x y, S.free.Adj x y → val p ⟨S.free, S.queue⟩ x y ≤ M) :
    ∃ M', 0 ≤ M' ∧ (∀ x y, S'.free.Adj x y → val p ⟨S'.free, S'.queue⟩ x y ≤ M') ∧
      phi p S'.queue + p.q * M' ≤ phi p S.queue + p.q * M + p.q * (κ * (2 * Fintype.card V + 3)) := by
  obtain ⟨k₁, k₂, B₁, B₂, h1, h2, h3⟩ := h.claims
  have hS := h.answer.free_le
  set c := left p S.toPos u v with hc
  set r := c - p.e with hr
  set s := κ * (2 * (Fintype.card V : ℝ) + 3) with hs
  have hκ : 0 ≤ κ := hp.l₁0.le.trans hp.l₁κ
  have hs0 : 0 ≤ s := by positivity
  have hcq : c ≤ p.q := h.left_le
  have hcq' : (c : ℝ) ≤ p.q := by exact_mod_cast hcq
  have hrq : r ≤ p.q := (Nat.sub_le _ _).trans hcq
  have hq0 : (0 : ℝ) ≤ p.q := Nat.cast_nonneg _
  have hE : 1 ≤ Real.exp (κ * p.q) := Real.one_le_exp (by positivity)
  -- the claims of the rule
  have hk : (c : ℝ) - p.th * p.q ≤ (c - k₁ - k₂ : ℕ) := by
    have a1 := direct_le hp c
    have a2 : (k₁ : ℝ) ≤ _ := Nat.cast_le.2 h1.le
    have a3 : (k₂ : ℝ) ≤ _ := Nat.cast_le.2 h2.le
    have a4 : (c : ℝ) ≤ (c - k₁ - k₂ : ℕ) + k₁ + k₂ := by exact_mod_cast (by omega)
    have a5 := mul_le_mul_of_nonneg_left hcq' hp.th0
    linarith
  have hk' : ((c - k₁ - k₂ : ℕ) : ℝ) ≤ p.q := by exact_mod_cast (by omega : c - k₁ - k₂ ≤ p.q)
  -- the potential before the rule's claims
  have hup : phi p B₂.queue ≤ phi p S.queue + r * Real.exp (κ * p.q) * (M + s) := by
    refine (phi_mono hp fun τ => (h2.queue_le τ).trans (h1.queue_le τ)).trans ?_
    refine (raise_phi hp ⟨S.free, S.queue⟩ h.free_uv.ne hrq).trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_left (by linarith [hval u v h.free_uv]) (by positivity)
  have hq2 : ∀ τ, S'.queue τ ≤ raised p S u v τ := fun τ =>
    (h3.queue_le τ).trans ((h2.queue_le τ).trans (h1.queue_le τ))
  have hvb : ∀ x y, S'.free.Adj x y → val p ⟨S'.free, S'.queue⟩ x y ≤ Real.exp (κ * p.q) * (M + s) := by
    intro x y hxy
    refine (val_mono hp (B := ⟨S'.free, S'.queue⟩) (C := ⟨S.free, raised p S u v⟩) hS hq2 x y).trans ?_
    refine (raise_val hp ⟨S.free, S.queue⟩ hxy.ne hrq (fun τ => ?_)).trans ?_
    · simp only [raised, ← hc, ← hr]; split_ifs <;> omega
    · exact mul_le_mul_of_nonneg_left (by linarith [hval x y (hS hxy)]) (by linarith)
  have hv0 : r = 0 → ∀ x y, S'.free.Adj x y → val p ⟨S'.free, S'.queue⟩ x y ≤ M := by
    intro hr0 x y hxy
    refine (val_mono hp (C := ⟨S.free, S.queue⟩) hS (fun τ => ?_) x y).trans (hval x y (hS hxy))
    refine (hq2 τ).trans_eq ?_
    simp only [raised, ← hc, ← hr, hr0, ite_self, add_zero]
  -- the largest value after the turn
  obtain ⟨M', m0, m1, m2, m3, m4⟩ : ∃ M', 0 ≤ M' ∧
      (∀ x y, S'.free.Adj x y → val p ⟨S'.free, S'.queue⟩ x y ≤ M') ∧
      phi p S'.queue ≤ phi p B₂.queue - (c - k₁ - k₂ : ℕ) * M' ∧ M' ≤ Real.exp (κ * p.q) * (M + s) ∧
      (r = 0 → M' ≤ M) := by
    by_cases hex : ∃ x y, S'.free.Adj x y
    · obtain ⟨x₀, y₀, h0⟩ := hex
      obtain ⟨⟨x, y⟩, a1, a2⟩ := exists_max_image (univ.filter fun e : V × V => S'.free.Adj e.1 e.2)
        (fun e => val p ⟨S'.free, S'.queue⟩ e.1 e.2) ⟨(x₀, y₀), by simpa using h0⟩
      simp only [mem_filter, mem_univ, true_and, Prod.forall] at a1 a2
      exact ⟨_, val_nonneg hp _ x y, a2, (h3.falls hp).2 x y a1, hvb x y a1, fun h0 => hv0 h0 x y a1⟩
    · push Not at hex
      exact ⟨0, le_rfl, fun x y hxy => absurd hxy (hex x y), by simpa using (h3.falls hp).1,
        mul_nonneg (by linarith) (by linarith), fun _ => hM⟩
  refine ⟨M', m0, m1, ?_⟩
  by_cases hce : p.e ≤ c
  · have hrr : (r : ℝ) = c - p.e := Nat.cast_sub hce
    set K := ((c - k₁ - k₂ : ℕ) : ℝ) with hK
    set E := Real.exp (κ * p.q) with hEdef
    have hL : 0 ≤ M + s := by linarith
    have n1 : (p.q - K) * M' ≤ (p.q - K) * (E * (M + s)) := mul_le_mul_of_nonneg_left m3 (by linarith)
    have n2 : (r + (p.q - K)) ≤ p.q * (1 - κ * p.q) := by have := hp.pay; rw [hrr]; linarith
    have n3 : (1 - κ * p.q) * E ≤ 1 := by
      have := Real.add_one_le_exp (-(κ * p.q))
      calc (1 - κ * p.q) * E ≤ Real.exp (-(κ * p.q)) * E :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = 1 := by rw [hEdef, ← Real.exp_add]; simp
    have n4 := mul_le_mul_of_nonneg_right n2 (mul_nonneg (by linarith : 0 ≤ E) hL)
    have n5 := mul_le_mul_of_nonneg_left n3 (mul_nonneg hq0 hL)
    linarith
  · have hr0 : r = 0 := by omega
    have n1 := mul_le_mul_of_nonneg_left (m4 hr0) hq0
    have n2 : 0 ≤ ((c - k₁ - k₂ : ℕ) : ℝ) * M' := by positivity
    rw [hr0] at hup
    simp only [Nat.cast_zero, zero_mul, add_zero] at hup
    have : 0 ≤ p.q * s := by positivity
    linarith

end Turn

/-! ### Claims inside a test -/

/-- `C` is `B` after one claim on a free pair. -/
def OneClaim (B C : Board V) : Prop := ∃ x y, B.free.Adj x y ∧ C = claim B x y

lemma Direct.chain {M : SimpleGraph V} {x : V} {m k : ℕ} {B B' : Board V} (h : Direct M x m k B B') :
    Relation.ReflTransGen OneClaim B B' := by
  induction h with
  | done | stop => exact .refl
  | step y hy _ _ ih => exact .head ⟨x, y, hy, rfl⟩ ih

lemma Greedy.chain {c : ℕ} {B B' : Board V} (h : Greedy p c B B') :
    Relation.ReflTransGen OneClaim B B' := by
  induction h with
  | done | skip => exact .refl
  | step x y hy _ _ ih => exact .head ⟨x, y, hy, rfl⟩ ih

lemma chain_free_le {B B' : Board V} (h : Relation.ReflTransGen OneClaim B B') : B'.free ≤ B.free := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => obtain ⟨x, y, -, rfl⟩ := h; exact (claim_free_le _ _ _).trans ih

lemma has_symm {F : SimpleGraph V} {τ : Test V} {x y : V} (h : Has F τ x y) : Has F τ y x := by
  rcases τ with r | R
  · exact h.symm
  · exact h.symm

/-- The free pairs in a test. -/
def inTest (F : SimpleGraph V) (τ : Test V) : SimpleGraph V where
  Adj x y := F.Adj x y ∧ Has F τ x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, has_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma pairs_lt {F G : SimpleGraph V} (h : F ≤ G) {x y : V} (h1 : G.Adj x y) (h2 : ¬ F.Adj x y) :
    pairs F + 1 ≤ pairs G := by
  have h3 := pairs_delete G x y
  rw [ite_eq_left h1] at h3
  rw [← h3]
  refine Nat.add_le_add_right (pairs_mono fun a b hab => ?_) 1
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨h hab, fun he => h2 ?_⟩
  rw [Set.mem_singleton_iff] at he
  rw [← SimpleGraph.mem_edgeSet, ← he]; exact hab

/-- The queue of a test falls by at most the number of claims inside it. -/
lemma chain_queue {B B' : Board V} (h : Relation.ReflTransGen OneClaim B B') (τ : Test V) :
    B.queue τ ≤ B'.queue τ + pairs (inTest B.free τ ⊓ B'.freeᶜ) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Nat.le_add_right _ _
  | @head B C h1 h2 ih =>
    obtain ⟨x, y, hf, rfl⟩ := h1
    have hle : inTest (claim B x y).free τ ⊓ B'.freeᶜ ≤ inTest B.free τ ⊓ B'.freeᶜ := fun a b h =>
      ⟨⟨claim_free_le _ _ _ h.1.1, has_mono (claim_free_le _ _ _) h.1.2⟩, h.2⟩
    by_cases h3 : Has B.free τ x y
    · have h4 : ¬ (claim B x y).free.Adj x y := by simp [claim]
      have h5 := pairs_lt hle (x := x) (y := y)
        ⟨⟨hf, h3⟩, (SimpleGraph.compl_adj _ _ _).2 ⟨hf.ne, fun a => h4 (chain_free_le h2 a)⟩⟩
        fun a => h4 a.1.1
      simp only [claim, h3, ite_true] at ih h5
      omega
    · have h5 := pairs_mono hle
      simp only [claim, h3, ite_false] at ih h5
      omega

/-- `K` is the graph of a test that doesn't change during play. -/
def Fixed (τ : Test V) (K : SimpleGraph V) : Prop := ∀ (F : SimpleGraph V) x y, x ≠ y → (Has F τ x y ↔ K.Adj x y)

/-- For such a test the free pairs minus the queue never rise by a claim. -/
lemma chain_room {B B' : Board V} (h : Relation.ReflTransGen OneClaim B B') {τ : Test V} {K : SimpleGraph V}
    (hK : Fixed τ K) : pairs (B'.free ⊓ K) + B.queue τ ≤ pairs (B.free ⊓ K) + B'.queue τ := by
  induction h with
  | refl => exact le_rfl
  | @tail C D h1 h2 ih =>
    obtain ⟨x, y, hf, rfl⟩ := h2
    have hle : (claim C x y).free ⊓ K ≤ C.free ⊓ K := inf_le_inf_right _ (claim_free_le _ _ _)
    by_cases h3 : Has C.free τ x y
    · have h5 := pairs_lt hle (x := x) (y := y) ⟨hf, (hK _ _ _ hf.ne).1 h3⟩ fun a => by
        have := a.1
        simp [claim] at this
      simp only [claim, h3, ite_true] at ih h5 ⊢
      omega
    · have h5 := pairs_mono hle
      simp only [claim, h3, ite_false] at ih h5 ⊢
      omega

/-- The claims of a turn inside a test: the pairs that are free after the threats and lie in the test, and
aren't free after the turn. -/
noncomputable def claimed (S S' : State V) (u v : V) (τ : Test V) : ℕ :=
  pairs (inTest (freeAfter S.toPos u v) τ ⊓ S'.freeᶜ)

lemma Turn.chain {S S' : State V} {u v : V} (h : Turn p S S' u v) : Relation.ReflTransGen OneClaim
    ⟨freeAfter S.toPos u v, raised p S u v⟩ ⟨S'.free, S'.queue⟩ := by
  obtain ⟨k₁, k₂, B₁, B₂, h1, h2, h3⟩ := h.claims
  exact h1.chain.trans (h2.chain.trans h3.chain)

/-! ### Runs -/

namespace Run

variable {N : ℕ} {S : ℕ → State V} {u v : ℕ → V}

lemma prefix_run (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) : Run p s S u v :=
  ⟨h.start, fun t ht => h.turn t (by omega)⟩

lemma maker_not_free (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) :
    ∀ a b, (S t).maker.Adj a b → ¬ (S t).free.Adj a b := by
  induction t with
  | zero => rw [h.start]; intro a b h1; exact absurd h1 (by simp)
  | succ t ih => exact (h.turn t ht).answer.maker_not_free (ih (by omega))

lemma free_le (h : Run p N S u v) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) : (S t).free ≤ (S s).free := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih => exact (h.turn t ht).answer.free_le.trans (ih (by omega))

lemma maker_le (h : Run p N S u v) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) :
    (S s).maker ≤ (S t).maker := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih =>
    exact (ih (by omega)).trans fun a b hab => ((h.turn t ht).answer.maker_adj a b).2 (.inl hab)

/-- Each turn closes `q + 1` pairs. So a run has at most about `n² / q` turns. -/
lemma turns_le (h : Run p N S u v) (hp : Fits p κ) : N * (p.q + 1) ≤ Fintype.card V ^ 2 + p.q := by
  have key : ∀ t ≤ N, pairs (S t).free = pairs (S 0).free - t * (p.q + 1) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [(h.turn t ht).pairs_eq hp, ih (by omega), Nat.sub_sub, Nat.succ_mul]
  rcases N with - | N
  · simp
  have h1 := pairs_pos (h.turn N (by omega)).free_uv
  rw [key N (by omega)] at h1
  have h2 : pairs (S 0).free ≤ Fintype.card V ^ 2 := by
    refine (card_le_univ _).trans ?_
    rw [Sym2.card]
    have := Nat.choose_two_right (Fintype.card V + 1)
    rw [this]
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (Fintype.card V), sq_nonneg (Fintype.card V : ℤ), Nat.le_self_pow (n := 2) two_ne_zero (Fintype.card V)]
  rw [Nat.succ_mul]
  omega

/-- **The queues.** Whatever the number of claims in the turns, `start · e^(l Q) ≤ (2 n)^4` for each test. -/
theorem weight_le (h : Run p N S u v) (hp : Fits p κ) (hn : 1 ≤ Fintype.card V) {t : ℕ} (ht : t ≤ N)
    (τ : Test V) : StarTwins.start τ * Real.exp (rate p τ * (S t).queue τ) ≤ (2 * (Fintype.card V : ℝ)) ^ 4 := by
  set n := Fintype.card V with hn'
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ t ≤ N, ∃ M, 0 ≤ M ∧ (∀ x y, (S t).free.Adj x y → val p ⟨(S t).free, (S t).queue⟩ x y ≤ M) ∧
      phi p (S t).queue + p.q * M ≤ n * (n + 1) + 1 + t * (2 * n + 3) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨0, le_rfl, fun x y _ => ?_, ?_⟩
      · rw [val_eq, h.start]; simp
      · rw [h.start]
        have h1 : phi p (fun _ : Test V => 0) = n * (n + 1) + 1 := by
          unfold phi
          simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
          rw [Fintype.sum_sum_type]
          simp only [StarTwins.start, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_prod,
            Fintype.card_option, Fintype.card_finset, nsmul_eq_mul, mul_one]
          push_cast
          rw [← mul_pow, ← hn']
          norm_num
        rw [h1]; simp
    | succ t ih =>
      obtain ⟨M, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨M', h4, h5, h6⟩ := (h.turn t ht).potential hp h1 h2
      refine ⟨M', h4, h5, ?_⟩
      have h7 := mul_le_mul_of_nonneg_right hp.b1 (show 0 ≤ 2 * (n : ℝ) + 3 by positivity)
      push_cast
      linarith
  obtain ⟨M, h1, -, h3⟩ := key t ht
  have h4 : StarTwins.start τ * Real.exp (rate p τ * (S t).queue τ) ≤ phi p (S t).queue :=
    single_le_sum (f := fun τ => StarTwins.start τ * Real.exp (rate p τ * (S t).queue τ))
      (fun τ _ => mul_nonneg (start_pos τ).le (Real.exp_pos _).le) (mem_univ τ)
  have h5 : (t : ℝ) ≤ n ^ 2 := by
    have := h.turns_le hp
    have hq := hp.q1
    have h6 : t ≤ n ^ 2 := by
      by_contra hc
      push Not at hc
      have : (n ^ 2 + 1) * (p.q + 1) ≤ N * (p.q + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact_mod_cast h6
  have h6 : (t : ℝ) * (2 * n + 3) ≤ n ^ 2 * (2 * n + 3) := mul_le_mul_of_nonneg_right h5 (by positivity)
  have h7 : 0 ≤ p.q * M := by positivity
  have e1 : (n : ℝ) ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hnR (by norm_num)
  have e2 : (n : ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hnR (by norm_num)
  have e3 : (n : ℝ) ≤ n ^ 4 := le_self_pow₀ hnR (by norm_num)
  have e4 : (1 : ℝ) ≤ n ^ 4 := one_le_pow₀ hnR
  nlinarith

/-- **ST2 for the rows of rule R+D.** -/
theorem row_le (h : Run p N S u v) (hp : Fits p κ) (hn : 1 ≤ Fintype.card V) {t : ℕ} (ht : t ≤ N)
    (r : V × Option V) : ((S t).queue (.inl r) : ℝ) ≤ 4 * Real.log (2 * Fintype.card V) / p.l₁ := by
  have h1 := h.weight_le hp hn ht (.inl r)
  have hnR : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  simp only [StarTwins.start, rate, Sum.elim_inl, one_mul] at h1
  have h2 := (Real.le_log_iff_exp_le (by positivity)).2 h1
  rw [Real.log_pow] at h2
  rw [le_div_iff₀ hp.l₁0]
  push_cast at h2
  linarith

/-- **The queues of the rectangles.** -/
theorem rect_le (h : Run p N S u v) (hp : Fits p κ) (hn : 1 ≤ Fintype.card V) {t : ℕ} (ht : t ≤ N)
    (R : Finset V × Finset V) : ((S t).queue (.inr R) : ℝ) ≤
      (4 * Real.log (2 * Fintype.card V) + Fintype.card V * Real.log 4) / p.l₂ := by
  have h1 := h.weight_le hp hn ht (.inr R)
  have hnR : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  simp only [StarTwins.start, rate, Sum.elim_inr] at h1
  rw [inv_mul_le_iff₀ (by positivity)] at h1
  have h2 := (Real.le_log_iff_exp_le (by positivity)).2 h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
  rw [le_div_iff₀ hp.l₂0]
  push_cast at h2
  linarith

/-- **Theorem PS2, finite form,** for every test, so for all rows and all rectangles, and for every interval
of turns: the claims inside the test number at least the sum of `(c - e)⁺` over the turns whose pair lies in
the test, minus the queue at the end. Nothing is asked of `c`. -/
theorem claims_ge (h : Run p N S u v) (τ : Test V) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    ∑ t ∈ Ico a b, (if Has (S t).free τ (u t) (v t) then left p (S t).toPos (u t) (v t) - p.e else 0) ≤
      ∑ t ∈ Ico a b, claimed (S t) (S (t + 1)) (u t) (v t) τ + (S b).queue τ := by
  suffices H : (S a).queue τ +
      ∑ t ∈ Ico a b, (if Has (S t).free τ (u t) (v t) then left p (S t).toPos (u t) (v t) - p.e else 0) ≤
      ∑ t ∈ Ico a b, claimed (S t) (S (t + 1)) (u t) (v t) τ + (S b).queue τ by omega
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have ih := ih (by omega)
    have h1 := chain_queue (h.turn b hb).chain τ
    rw [sum_Ico_succ_top hab, sum_Ico_succ_top hab]
    unfold claimed at ih ⊢
    simp only [raised] at h1
    omega

end Run

end StarTwins
