import ChanceTestDefs
import SlowLarge

/-!
# The chance tests: there are few of them, and they are slow
-/

namespace ChanceTest

open Finset Chance SmallHeavy
open scoped Classical

variable {V : Type*} [Fintype V]

/-! ### The first `Q` neighbours -/

lemma mem_nbrs {h : List (V × V)} {z v : V} : v ∈ nbrs h z ↔ (z, v) ∈ h ∨ (v, z) ∈ h := by simp [nbrs]

lemma nbrs_cons (m : V × V) (h : List (V × V)) (z : V) :
    nbrs (m :: h) z = if z = m.1 then insert m.2 (nbrs h z) else
      if z = m.2 then insert m.1 (nbrs h z) else nbrs h z := by
  obtain ⟨x, y⟩ := m
  ext v
  split_ifs with h1 h2 <;> simp only [mem_nbrs, List.mem_cons, Prod.mk.injEq, mem_insert] <;> grind

lemma first_sub (Q : ℕ) (h : List (V × V)) (z : V) : first Q h z ⊆ nbrs h z := by
  induction h with
  | nil => simp [first]
  | cons m h ih =>
    rw [nbrs_cons, first]
    split_ifs <;> first | exact insert_subset_insert _ ih | exact ih.trans (subset_insert _ _) | exact ih

omit [Fintype V] in
lemma first_mono (Q : ℕ) (m : V × V) (h : List (V × V)) (z : V) : first Q h z ⊆ first Q (m :: h) z := by
  rw [first]
  split_ifs <;> first | exact subset_insert _ _ | exact subset_rfl

/-- One edge brings at most one new neighbour. -/
lemma first_new (Q : ℕ) (m : V × V) (h : List (V × V)) (z : V) :
    (first Q (m :: h) z \ first Q h z).card ≤ 1 := by
  have key : ∀ a, ((insert a (first Q h z)) \ first Q h z).card ≤ 1 := fun a =>
    (card_le_card (by intro v; simp only [mem_sdiff, mem_insert, mem_singleton]; tauto)).trans
      (card_singleton a).le
  rw [first]
  split_ifs
  · exact key _
  · exact key _
  · simp
  · simp

omit [Fintype V] in
lemma first_card (Q : ℕ) (h : List (V × V)) (z : V) : (first Q h z).card ≤ Q := by
  induction h with
  | nil => simp [first]
  | cons m h ih =>
    rw [first]
    split_ifs with h1
    · exact (card_insert_le _ _).trans h1
    · exact (card_insert_le _ _).trans h1
    · exact ih
    · exact ih

/-- As long as there are fewer than `Q`, these are all neighbours. -/
lemma first_all {Q : ℕ} {h : List (V × V)} {z : V} (lt : (first Q h z).card < Q) :
    first Q h z = nbrs h z := by
  induction h with
  | nil => ext v; simp [first, mem_nbrs]
  | cons m h ih =>
    have old : (first Q h z).card < Q := (card_le_card (first_mono Q m h z)).trans_lt lt
    rw [first, nbrs_cons, ite_eq_left old, ih old]

/-- **`first` is what its name says:** it takes `min Q (degree)` neighbours, and by `first_mono` the oldest ones. -/
theorem first_count (Q : ℕ) (h : List (V × V)) (z : V) : (first Q h z).card = min Q (nbrs h z).card := by
  rcases (first_card Q h z).lt_or_eq with lt | eq
  · have := first_all lt; rw [← this]; omega
  · have := card_le_card (first_sub Q h z); omega

/-- Up to degree `Q` nothing is cut off. -/
theorem first_eq {Q : ℕ} {h : List (V × V)} {z : V} (le : (nbrs h z).card ≤ Q) : first Q h z = nbrs h z :=
  eq_of_subset_of_card_le (first_sub Q h z) (by rw [first_count]; omega)

/-! ### The number of tests -/

/-- **At most `(2m + 2)^n` names.** -/
theorem card_name (m : ℕ) (b₁ : ℝ) : Fintype.card (Name V m b₁) ≤ (2 * m + 2) ^ Fintype.card V := by
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  exact (congrArg (· ^ Fintype.card V) (by ring)).le

/-- **At most `exp (A n)` tests,** `A = ln (4m + 4)`. -/
theorem card_tests (m : ℕ) (b₁ : ℝ) (n1 : 1 ≤ Fintype.card V) :
    (Fintype.card (Name V m b₁ × Bool) : ℝ) ≤ Real.exp (Real.log (4 * m + 4) * Fintype.card V) := by
  have p : (0 : ℝ) < 4 * m + 4 := by positivity
  rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log p, Fintype.card_prod, Fintype.card_bool]
  have a : (Fintype.card (Name V m b₁) : ℝ) ≤ (2 * m + 2) ^ Fintype.card V := by exact_mod_cast card_name m b₁
  have b : (2 : ℝ) ≤ 2 ^ Fintype.card V := le_self_pow₀ (by norm_num) (by omega)
  have c : (4 * m + 4 : ℝ) ^ Fintype.card V = (2 * m + 2) ^ Fintype.card V * 2 ^ Fintype.card V := by
    rw [← mul_pow]; congr 1; ring
  rw [c]; push_cast
  exact mul_le_mul a b (by norm_num) (by positivity)

/-! ### The weights lie in `[0, 1]` -/

lemma ramp_nonneg (ν x : ℝ) : 0 ≤ ramp ν x := le_max_left _ _

lemma ramp_le_one (ν x : ℝ) : ramp ν x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_one {ν x : ℝ} (ν0 : 0 < ν) (h : 2 * ν ≤ x) : ramp ν x = 1 := by
  have : 2 ≤ x / ν := (le_div_iff₀ ν0).2 h
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma ramp_pos {ν x : ℝ} (ν0 : 0 < ν) (h : 0 < ramp ν x) : ν < x := by
  by_contra c
  have : x / ν ≤ 1 := (div_le_one ν0).2 (not_lt.1 c)
  have : ramp ν x ≤ 0 := max_le le_rfl ((min_le_right _ _).trans (by linarith))
  linarith

/-- `φ` has slope `1/ν`. -/
lemma ramp_slow {ν x x' d : ℝ} (ν0 : 0 < ν) (d0 : 0 ≤ d) (h : x' ≤ x + d) : ramp ν x' ≤ ramp ν x + d / ν := by
  have q : 0 ≤ d / ν := by positivity
  have a : x' / ν ≤ x / ν + d / ν := by rw [← add_div]; gcongr
  have r0 := ramp_nonneg ν x
  refine max_le (by linarith) ?_
  rcases le_total 1 (x / ν - 1) with c | c
  · have : ramp ν x = 1 := by rw [ramp, min_eq_left c, max_eq_right zero_le_one]
    linarith [min_le_left (1 : ℝ) (x' / ν - 1)]
  · have : x / ν - 1 ≤ ramp ν x := by rw [ramp, min_eq_right c]; exact le_max_right _ _
    linarith [min_le_right (1 : ℝ) (x' / ν - 1)]

section
variable {m Q : ℕ} {ν b₁ : ℝ} {W' : Finset V} {cut : V → Fin (m + 1)} {star : Bool} {h : List (V × V)}
  {F : SimpleGraph V}

lemma half_nonneg (w z : V) : 0 ≤ half Q ν W' cut star h F w z := by
  unfold half; split_ifs; exacts [ramp_nonneg _ _, le_rfl]

lemma half_le_one (w z : V) : half Q ν W' cut star h F w z ≤ 1 := by
  unfold half; split_ifs; exacts [ramp_le_one _ _, zero_le_one]

/-- **The weight of a pair** `wz` with `w ∈ W'`, `z ∉ W'`. -/
lemma wt_in (τ : Name V m b₁ × Bool) {w z : V} (hw : w ∈ τ.1.1.1) (hz : z ∉ τ.1.1.1) :
    wt Q ν τ h F s(w, z) = if F.Adj w z then ramp ν (XX Q τ.1.1.2 τ.2 h F w z) else 0 := by
  simp [wt, half, hw, hz]

/-- It is `0` if both or none of the ends lie in `W'`. -/
lemma wt_out (τ : Name V m b₁ × Bool) {x y : V} (same : x ∈ τ.1.1.1 ↔ y ∈ τ.1.1.1) :
    wt Q ν τ h F s(x, y) = 0 := by
  by_cases hx : x ∈ τ.1.1.1
  · simp [wt, half, hx, same.1 hx]
  · have hy : y ∉ τ.1.1.1 := fun hy => hx (same.2 hy)
    simp [wt, half, hx, hy]

/-- Each pair has exactly one end in `W'`, or its weight is `0` whatever the position is. -/
lemma pair_cases (τ : Name V m b₁ × Bool) (f : Sym2 V) :
    (∃ w z, f = s(w, z) ∧ w ∈ τ.1.1.1 ∧ z ∉ τ.1.1.1) ∨ ∀ (Q : ℕ) (ν : ℝ) h F, wt Q ν τ h F f = 0 := by
  induction f using Sym2.ind with
  | _ x y =>
    by_cases hx : x ∈ τ.1.1.1 <;> by_cases hy : y ∈ τ.1.1.1
    · exact .inr fun _ _ _ _ => wt_out τ (by simp [hx, hy])
    · exact .inl ⟨x, y, rfl, hx, hy⟩
    · exact .inl ⟨y, x, Sym2.eq_swap, hy, hx⟩
    · exact .inr fun _ _ _ _ => wt_out τ (by simp [hx, hy])

theorem wt_nonneg (τ : Name V m b₁ × Bool) (f : Sym2 V) : 0 ≤ wt Q ν τ h F f := by
  rcases pair_cases τ f with ⟨w, z, rfl, hw, hz⟩ | z
  · rw [wt_in τ hw hz]; split_ifs; exacts [ramp_nonneg _ _, le_rfl]
  · exact (z _ _ _ _).ge

theorem wt_le_one (τ : Name V m b₁ × Bool) (f : Sym2 V) : wt Q ν τ h F f ≤ 1 := by
  rcases pair_cases τ f with ⟨w, z, rfl, hw, hz⟩ | z
  · rw [wt_in τ hw hz]; split_ifs; exacts [ramp_le_one _ _, zero_le_one]
  · exact (z _ _ _ _).trans_le zero_le_one

/-- **A pair with positive weight** has one end in `W'`, is free, and has `X > ν` (or `X* > ν`), all in the position
in which the weight was taken. -/
theorem wt_pos (ν0 : 0 < ν) (τ : Name V m b₁ × Bool) {f : Sym2 V} (pos : 0 < wt Q ν τ h F f) :
    ∃ w z, f = s(w, z) ∧ w ∈ τ.1.1.1 ∧ z ∉ τ.1.1.1 ∧ F.Adj w z ∧ ν < XX Q τ.1.1.2 τ.2 h F w z := by
  rcases pair_cases τ f with ⟨w, z, rfl, hw, hz⟩ | z
  · rw [wt_in τ hw hz] at pos
    split_ifs at pos with a
    · exact ⟨w, z, rfl, hw, hz, a, ramp_pos ν0 pos⟩
    · exact absurd pos (lt_irrefl _)
  · exact absurd (z Q ν h F) pos.ne'
end

/-! ### The rise -/

lemma parts {m : ℕ} (cut : V → Fin (m + 1)) (Y : Finset V) (Js : Finset (Fin (m + 1))) :
    ∑ k ∈ Js, ((Y ∩ cls cut k).card : ℝ) ≤ Y.card := by
  have : (Js.biUnion fun k => Y ∩ cls cut k).card = ∑ k ∈ Js, (Y ∩ cls cut k).card :=
    card_biUnion fun k _ k' _ ne => disjoint_left.2 fun v h1 h2 => ne (by simp [cls] at h1 h2; rw [← h1.2, h2.2])
  exact_mod_cast this ▸ card_le_card (biUnion_subset.2 fun k _ => inter_subset_left)

/-- `F(w)` loses at most as many vertices as pairs are closed on the whole board. -/
lemma fr_lost (F F' : SimpleGraph V) (w : V) : (fr F w \ fr F' w).card ≤ (lost F F').card := by
  refine card_le_card_of_injOn (fun v => s(w, v)) (fun v hv => ?_) fun a _ b _ e => Sym2.congr_right.1 e
  simp only [fr, coe_sdiff, coe_filter, mem_univ, true_and, Set.mem_sdiff, Set.mem_ofPred_eq] at hv
  simpa [lost] using hv

omit [Fintype V] in
/-- One class, a smaller set `Y'`: the excess grows by at most (neighbours in the class) · (loss) / (class). -/
lemma exc1_shrink {U : Type*} [DecidableEq U] (N : U → Finset V) {Y Y' : Finset V} (sub : Y' ⊆ Y) (C : Finset V)
    (z : U) :
    exc1 N Y' C z ≤ exc1 N Y C z + ((N z ∩ C).card : ℝ) / C.card * ((Y \ Y') ∩ C).card := by
  have l := exc1_later (N := N) (h := ((N z ∩ C).card : ℝ) / C.card) (by positivity) sub C z
  have d : dev1 N C (((N z ∩ C).card : ℝ) / C.card) z = 0 := by
    unfold dev1
    rcases C.eq_empty_or_nonempty with rfl | ne
    · simp
    · have : (C.card : ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
      rw [div_mul_cancel₀ _ this, sub_self, max_self]
  have e : (C ∩ Y) \ (C ∩ Y') = (Y \ Y') ∩ C := by
    ext v; simp only [mem_inter, mem_sdiff]; tauto
  rw [d, e, zero_add] at l
  exact l

/-- **The rise of `X`.** Between two positions Maker adds at most one edge (`h' = h` or `h' = m :: h`), nothing is
freed, and at most `q + 1` pairs are closed. Then `X` rises by at most `(1 + 2 b₂ / b₁) / q`, for every history. -/
theorem X_slow {m q : ℕ} {b₁ b₂ : ℝ} {cut : V → Fin (m + 1)}
    (size : ∀ k ≠ 0, cls cut k = ∅ ∨ b₁ * Fintype.card V ≤ ((cls cut k).card : ℝ)) (hb : 0 < b₁) (q1 : 1 ≤ q)
    (high : (q : ℝ) ^ 2 ≤ b₂ * Fintype.card V) {h h' : List (V × V)} (hh : h' = h ∨ ∃ e, h' = e :: h)
    {F F' : SimpleGraph V} (le : F' ≤ F) (few : (lost F F').card ≤ q + 1) (w z : V) :
    X q cut h' F' w z ≤ X q cut h F w z + (1 + 2 * b₂ / b₁) / q := by
  have q0 : (1 : ℝ) ≤ q := by exact_mod_cast q1
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨w⟩
  have b0 : 0 < b₁ * Fintype.card V := by positivity
  have sub : first q h z ⊆ first q h' z := by
    rcases hh with rfl | ⟨e, rfl⟩; exacts [subset_rfl, first_mono _ _ _ _]
  have new : ((first q h' z \ first q h z).card : ℝ) ≤ 1 := by
    rcases hh with rfl | ⟨e, rfl⟩
    · simp
    · exact_mod_cast first_new q e h z
  have fsub : fr F' w ⊆ fr F w := fun v hv => by simp only [fr, mem_filter, mem_univ, true_and] at hv ⊢; exact le hv
  have loss : ((fr F w \ fr F' w).card : ℝ) ≤ q + 1 := by exact_mod_cast (fr_lost F F' w).trans few
  -- class by class
  have one : ∀ k ∈ univ.erase (0 : Fin (m + 1)), exc1 (first q h') (fr F' w) (cls cut k) z ≤
      exc1 (first q h) (fr F w) (cls cut k) z + ((first q h' z \ first q h z) ∩ cls cut k).card +
        q / (b₁ * Fintype.card V) * ((fr F w \ fr F' w) ∩ cls cut k).card := by
    intro k hk
    have a1 := exc1_shrink (first q h') fsub (cls cut k) z
    have a2 := exc1_more (N := first q h) (N' := first q h') sub (fr F w) (cls cut k)
    have a3 : ((first q h' z ∩ cls cut k).card : ℝ) / (cls cut k).card ≤ q / (b₁ * Fintype.card V) := by
      rcases size k (ne_of_mem_erase hk) with e | big
      · rw [e]; simp; positivity
      · have : ((first q h' z ∩ cls cut k).card : ℝ) ≤ q := by
          exact_mod_cast (card_le_card inter_subset_left).trans (first_card q h' z)
        exact div_le_div₀ (by positivity) this b0 big
    have a4 := mul_le_mul_of_nonneg_right a3 (Nat.cast_nonneg ((fr F w \ fr F' w) ∩ cls cut k).card : (0 : ℝ) ≤ _)
    linarith
  have s := sum_le_sum one
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at s
  have p1 := (parts cut (first q h' z \ first q h z) (univ.erase 0)).trans new
  have p2 := mul_le_mul_of_nonneg_left ((parts cut (fr F w \ fr F' w) (univ.erase 0)).trans loss)
    (by positivity : (0 : ℝ) ≤ q / (b₁ * Fintype.card V))
  have p3 : (q : ℝ) / (b₁ * Fintype.card V) * (q + 1) ≤ 2 * b₂ / b₁ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ b0 hb]
    have : (q : ℝ) * (q + 1) ≤ 2 * (b₂ * Fintype.card V) := by nlinarith
    nlinarith
  unfold X
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold exc
  linarith

/-- **The rise of the weights:** at most `L / q` at each pair, `L = (1 + 2 b₂ / b₁) / ν`. -/
theorem wt_slow {m q : ℕ} {b₁ b₂ ν : ℝ} (hb : 0 < b₁) (ν0 : 0 < ν) (q1 : 1 ≤ q)
    (high : (q : ℝ) ^ 2 ≤ b₂ * Fintype.card V) (τ : Name V m b₁ × Bool) {h h' : List (V × V)}
    (hh : h' = h ∨ ∃ e, h' = e :: h) {F F' : SimpleGraph V} (le : F' ≤ F) (few : (lost F F').card ≤ q + 1)
    (f : Sym2 V) : wt q ν τ h' F' f ≤ wt q ν τ h F f + slope b₁ b₂ ν / q := by
  rcases pair_cases τ f with ⟨w, z, rfl, hw, hz⟩ | out
  · have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨w⟩
    have b20 : 0 ≤ b₂ := by
      by_contra c
      nlinarith [sq_nonneg (q : ℝ), mul_neg_of_neg_of_pos (not_le.1 c) n0]
    have d0 : 0 ≤ (1 + 2 * b₂ / b₁) / (q : ℝ) := by positivity
    have e : slope b₁ b₂ ν / q = (1 + 2 * b₂ / b₁) / (q : ℝ) / ν := by unfold slope; rw [div_right_comm]
    rw [wt_in τ hw hz, wt_in τ hw hz, e]
    by_cases a : F'.Adj w z
    · rw [ite_eq_left a, ite_eq_left (le a)]
      refine ramp_slow ν0 d0 ?_
      unfold XX
      split_ifs
      · exact X_slow τ.1.2 hb q1 high hh le few z w
      · exact X_slow τ.1.2 hb q1 high hh le few w z
    · rw [ite_eq_right a]
      have : 0 ≤ if F.Adj w z then ramp ν (XX q τ.1.1.2 τ.2 h F w z) else 0 := by
        split_ifs; exacts [ramp_nonneg _ _, le_rfl]
      have := div_nonneg d0 ν0.le
      linarith
  · rw [out, out]
    have : Nonempty V := by
      induction f using Sym2.ind with | _ x y => exact ⟨x⟩
    have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have b20 : 0 ≤ b₂ := by
      by_contra c
      nlinarith [sq_nonneg (q : ℝ), mul_neg_of_neg_of_pos (not_le.1 c) n0]
    unfold slope; positivity

end ChanceTest
