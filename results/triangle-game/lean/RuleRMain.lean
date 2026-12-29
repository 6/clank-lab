import RuleRCount

/-!
# Rule R wins the plain game when every Maker pair has a light end (Theorem ST3), and the frame (ST4, ST5)

* `follows`, `wins`: rule R as a strategy of the plain game.
* `light_threats`, `excess_threats`, `burn_threats`: `T ≤ q` on every free pair, finite forms.
* `light_end`: Theorem ST3.
* `wins_of_excess`: Theorem ST4. `wins_of_burn`: its form with burned vertices (Corollary ST5).
-/

namespace RuleR

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn
open HeavySlack hiding Params State Turn Run Greedy Board left exists_turn track rule rule_card follows
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V]

/-! ### The rule as a strategy -/

/-- For every free pair with at most `q` threats there is a turn of rule R. -/
theorem exists_turn (p : Params) (S : State V) {u v : V} (huv : S.free.Adj u v)
    (hT : numThreats S.toPos u v ≤ p.q) : ∃ S', Turn p S S' u v := by
  obtain ⟨B, hB⟩ := Greedy.exist p.l (left p S.toPos u v) ⟨freeAfter S.toPos u v, raised p S u v⟩
  exact ⟨⟨⟨S.maker ⊔ SimpleGraph.edge u v, B.free⟩, B.queue⟩, huv, rfl, hT, hB⟩

/-- The state after Maker's pairs in the list. -/
noncomputable def track (p : Params) : List (V × V) → State V
  | [] => ⟨⟨⊥, ⊤⟩, fun _ _ => 0⟩
  | m :: h => if H : ∃ S', Turn p (track p h) S' m.1 m.2 then H.choose else
      ⟨take (track p h).toPos m, (track p h).queue⟩

/-- Breaker's strategy: the pairs that the rule closes. -/
noncomputable def rule (p : Params) : Strategy V
  | [] => ∅
  | m :: h => breakerClaims (track p h).toPos (track p (m :: h)).toPos m.1 m.2

lemma rule_card (p : Params) (h : List (V × V)) : (rule p h).card ≤ p.q := by
  cases h with
  | nil => simp [rule]
  | cons m h =>
    simp only [rule]
    by_cases H : ∃ S', Turn p (track p h) S' m.1 m.2
    · have : Turn p (track p h) (track p (m :: h)) m.1 m.2 := by
        rw [track, dite_eq_left H]; exact H.choose_spec
      exact this.plain.budget
    · have : breakerClaims (track p h).toPos (track p (m :: h)).toPos m.1 m.2 = ∅ := by
        rw [track, dite_eq_right H, breakerClaims, filter_eq_empty_iff]
        intro e _ he
        apply he.2.1
        simp only [take, SimpleGraph.edgeSet_deleteEdges]
        exact ⟨he.1, he.2.2⟩
      rw [this]; simp

lemma Run.snoc {p : Params} {N : ℕ} {S : ℕ → State V} {u v : ℕ → V} (h : Run p N S u v)
    {A : SimpleGraph V → V → V → Prop} (hA : ∀ t < N, A (S t).maker (u t) (v t))
    {S' : State V} {x y : V} (hT : Turn p (S N) S' x y) (hxy : A (S N).maker x y) :
    ∃ S₁ u₁ v₁, Run p (N + 1) S₁ u₁ v₁ ∧ (∀ t < N + 1, A (S₁ t).maker (u₁ t) (v₁ t)) ∧
      S₁ (N + 1) = S' := by
  refine ⟨fun t => if t = N + 1 then S' else S t, fun t => if t = N then x else u t,
    fun t => if t = N then y else v t, ⟨?_, ?_⟩, ?_, by simp⟩
  · simpa using h.start
  · intro t ht
    by_cases htN : t = N
    · subst htN; simpa using hT
    · have h1 : t ≠ N + 1 := by omega
      have h2 : t + 1 ≠ N + 1 := by omega
      simpa only [htN, h1, h2, ite_false] using h.turn t (by omega)
  · intro t ht
    by_cases htN : t = N
    · subst htN; simpa using hxy
    · have h1 : t ≠ N + 1 := by omega
      simpa only [htN, h1, ite_false] using hA t (by omega)

/-- Every pair of Maker satisfied `A` when he took it. -/
def Plays (A : SimpleGraph V → V → V → Prop) (σ : Strategy V) : List (V × V) → Prop
  | [] => True
  | m :: h => A (after σ h).maker m.1 m.2 ∧ Plays A σ h

/-- As long as there is room, the strategy follows rule R. -/
theorem follows [Nonempty V] (p : Params) (A : SimpleGraph V → V → V → Prop)
    (room : ∀ (N : ℕ) (S : ℕ → State V) (u v : ℕ → V), Run p N S u v →
      (∀ t < N, A (S t).maker (u t) (v t)) →
      ∀ x y, (S N).free.Adj x y → numThreats (S N).toPos x y ≤ p.q)
    (τ : Strategy V)
    (hτ : ∀ h x y, (after τ h).free.Adj x y → (after (rule p) h).free.Adj x y)
    (h : List (V × V)) (hl : Legal τ h) (hp : Plays A τ h) :
    ∃ S u v, Run p h.length S u v ∧ (∀ t < h.length, A (S t).maker (u t) (v t)) ∧
      S h.length = track p h ∧ (track p h).toPos = after (rule p) h := by
  induction h with
  | nil =>
    obtain ⟨x⟩ := ‹Nonempty V›
    exact ⟨fun _ => track p [], fun _ => x, fun _ => x,
      ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩, fun t ht => absurd ht (Nat.not_lt_zero t), rfl, rfl⟩
  | cons m h ih =>
    obtain ⟨S, u, v, hrun, hA, hS, htr⟩ := ih hl.2 hp.2
    have hfree : (track p h).free.Adj m.1 m.2 := by
      have := hτ h _ _ hl.1
      rw [← htr] at this; exact this
    have hT : numThreats (track p h).toPos m.1 m.2 ≤ p.q := by
      have := room _ S u v hrun hA m.1 m.2
      rw [hS] at this
      exact this hfree
    have H := exists_turn p (track p h) hfree hT
    have hturn : Turn p (track p h) (track p (m :: h)) m.1 m.2 := by
      rw [track, dite_eq_left H]; exact H.choose_spec
    have hAm : A (S h.length).maker m.1 m.2 := by
      have := hp.1
      rwa [hS, htr, after_maker (rule p) τ]
    rw [← hS] at hturn
    obtain ⟨S₁, u₁, v₁, hrun₁, hA₁, hS₁⟩ := hrun.snoc hA hturn hAm
    rw [hS] at hturn
    refine ⟨S₁, u₁, v₁, hrun₁, hA₁, hS₁, ?_⟩
    have hmaker : (track p (m :: h)).maker = (after (rule p) (m :: h)).maker := by
      rw [hturn.maker_eq, htr]; rfl
    have hfr : (track p (m :: h)).free = (after (rule p) (m :: h)).free := by
      ext x y
      rw [after_cons_adj, ← htr]
      simp only [rule, breakerClaims, mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet]
      constructor
      · intro hxy
        refine ⟨hturn.plain.free_le hxy, fun he => hturn.plain.taken ?_, fun hc => hc.2.1 hxy⟩
        rw [← SimpleGraph.mem_edgeSet, ← he, SimpleGraph.mem_edgeSet]; exact hxy
      · rintro ⟨h1, h2, h3⟩
        by_contra hc
        exact h3 ⟨h1, hc, h2⟩
    have hP : ∀ P Q : Pos V, P.maker = Q.maker → P.free = Q.free → P = Q := by
      rintro ⟨a, b⟩ ⟨c, d⟩ rfl rfl; rfl
    exact hP _ _ hmaker hfr

/-- If rule R leaves at most `q` threats on every free pair, in all runs in which Maker's pairs satisfy
`A`, then Breaker wins the plain game against all such plays. -/
theorem wins [Nonempty V] (p : Params) (A : SimpleGraph V → V → V → Prop)
    (room : ∀ (N : ℕ) (S : ℕ → State V) (u v : ℕ → V), Run p N S u v →
      (∀ t < N, A (S t).maker (u t) (v t)) →
      ∀ x y, (S N).free.Adj x y → numThreats (S N).toPos x y ≤ p.q) :
    ∃ σ : Strategy V, Obeys p.q σ ∧ ∀ h, Legal σ h → Plays A σ h → (after σ h).maker.CliqueFree 3 := by
  obtain ⟨τ, h1, h2⟩ := exists_obeys (rule (V := V) p) (rule_card p)
  refine ⟨τ, h1, fun h hleg hp => ?_⟩
  obtain ⟨S, u, v, hrun, -, hS, htr⟩ := follows p A room τ h2 h hleg hp
  have := (noTriangle_iff _).1 (hrun.noTriangle le_rfl).2
  rw [hS, htr, after_maker (rule p) τ] at this
  exact this

/-! ### At most `q` threats: finite forms -/

section finite

variable {p : Params} {N : ℕ} {S : ℕ → State V} {u v : ℕ → V} {Z α : ℝ}

lemma pairSum_mono {f g : State V → V → V → V → V → ℝ} (t : ℕ) (x y : V)
    (h : ∀ s < t, ∀ x y, f (S s) (u s) (v s) x y ≤ g (S s) (u s) (v s) x y) :
    pairSum S u v f t x y ≤ pairSum S u v g t x y := by
  unfold pairSum
  refine sum_le_sum fun s hs => add_le_add ?_ ?_ <;> split_ifs
  · exact h s (mem_range.1 hs) _ _
  · rfl
  · exact h s (mem_range.1 hs) _ _
  · rfl

lemma pairSum_add_const (f : State V → V → V → V → V → ℝ) (c : ℝ) (t : ℕ) (x y : V) :
    pairSum S u v (fun S u v x y => f S u v x y + c) t x y =
      pairSum S u v f t x y + c * pairSum S u v (fun _ _ _ _ _ => 1) t x y := by
  unfold pairSum
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

/-- **ST5, finite form.** `T (1 - e / α) ≤ q - α + (burned vertices) / α` for every free pair. -/
theorem burn_threats (h : Run p N S u v) (hα : 0 < α)
    (hA : α ^ 2 ≤ (p.q : ℝ) ^ 2 - 2 * Fintype.card V - 6 * Z - 2 * p.q * p.e) (hZ0 : 0 ≤ Z)
    (hZ : ∀ t ≤ N, ∀ a o, ((S t).queue a o : ℝ) ≤ Z)
    (hn : 2 * (Fintype.card V + Z + (p.q + 1) * p.e) < (p.q : ℝ) ^ 2 - 1) {x y : V}
    (hf : (S N).free.Adj x y) (he : p.e ≤ α) :
    (numThreats (S N).toPos x y : ℝ) * (1 - p.e / α) ≤
      p.q - α + pairSum S u v (fun S u v x y => tOut S u v x y) N x y / α := by
  set A := (p.q : ℝ) ^ 2 - 2 * Fintype.card V - 2 * Z - 2 * p.q * p.e with hAdef
  have h1 := h.pair_bound hα (A := A) (by linarith) hZ (fun _ _ _ _ _ => 1)
    (fun S u v x y => tOut S u v x y + p.e) (fun _ _ _ _ _ => by positivity)
    (fun t ht x y hf hc => .inr ⟨rfl, ?_⟩) le_rfl hf
  swap
  · have h2 := h.sqrt_le hZ hn ht.le hf
    have h3 := (h.turn t ht).split y hc.1
    have h4 : (p.q : ℝ) ≤ left p (S t).toPos (u t) (v t) + tIn (S t) (u t) (v t) x y +
      tOut (S t) (u t) (v t) x y + deg (S t).toPos x := by exact_mod_cast h3.1
    linarith
  rw [pairSum_add_const (fun S u v x y => (tOut S u v x y : ℝ))] at h1
  have h2 := h.threats_le le_rfl x y
  have h3 : √(A + 2 * Fintype.card V) ≤ p.q := by
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    have : 0 ≤ 2 * (p.q : ℝ) * p.e := by positivity
    linarith
  have h4 : α ≤ √(A + 2 * gap (S N) x y) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := hZ N le_rfl x (some y)
    have h2 := hZ N le_rfl y (some x)
    unfold gap
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (common (S N).free x y)]
  have h5 : 0 ≤ 1 - p.e / α := sub_nonneg.2 ((div_le_one hα).2 he)
  refine (mul_le_mul_of_nonneg_right h2 h5).trans ?_
  rw [add_div, mul_div_right_comm] at h1
  linarith

/-- **ST4, finite form.** `T (1 - e / α) ≤ q - α + (excess) / α` for every free pair. -/
theorem excess_threats (h : Run p N S u v) (hα : 0 < α)
    (hA : α ^ 2 ≤ (p.q : ℝ) ^ 2 - 2 * Fintype.card V - 4 * Z)
    (hZ : ∀ t ≤ N, ∀ a o, ((S t).queue a o : ℝ) ≤ Z) {x y : V}
    (hf : (S N).free.Adj x y) (he : p.e ≤ α) :
    (numThreats (S N).toPos x y : ℝ) * (1 - p.e / α) ≤
      p.q - α + pairSum S u v (excess p.q) N x y / α := by
  set A := (p.q : ℝ) ^ 2 - 2 * Fintype.card V with hAdef
  have h1 := h.pair_bound hα (A := A) hA hZ (fun _ _ _ _ _ => 1)
    (fun S u v x y => excess p.q S u v x y + p.e)
    (fun _ _ _ _ _ => add_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    (fun t ht x y hf hc => .inr ⟨rfl, ?_⟩) le_rfl hf
  swap
  · have h2 : √(A + 2 * gap (S t) x y) ≤ √(A + 2 * common (S t).free x y) := by
      refine Real.sqrt_le_sqrt ?_
      unfold gap
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) ((S t).queue x (some y)),
        Nat.cast_nonneg (α := ℝ) ((S t).queue y (some x))]
    have h3 := le_max_right 0 (√((p.q : ℝ) ^ 2 - 2 * Fintype.card V + 2 * common (S t).free x y) -
      ((p.q - numThreats (S t).toPos (u t) (v t) : ℕ) + tIn (S t) (u t) (v t) x y))
    unfold excess left
    linarith
  rw [pairSum_add_const (excess p.q)] at h1
  have h2 := h.threats_le le_rfl x y
  have h3 : √(A + 2 * Fintype.card V) ≤ p.q :=
    Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by linarith⟩
  have h4 : α ≤ √(A + 2 * gap (S N) x y) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := hZ N le_rfl x (some y)
    have h2 := hZ N le_rfl y (some x)
    unfold gap
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (common (S N).free x y)]
  have h5 : 0 ≤ 1 - p.e / α := sub_nonneg.2 ((div_le_one hα).2 he)
  refine (mul_le_mul_of_nonneg_right h2 h5).trans ?_
  rw [add_div, mul_div_right_comm] at h1
  linarith

/-- The turns at `x` before which `x` had degree below `D`: at most `D`, and at most `deg x`. -/
lemma Run.early (h : Run p N S u v) (D : ℕ) {t : ℕ} (ht : t ≤ N) (x : V) :
    ∑ s ∈ range t, (if (x = u s ∨ x = v s) ∧ deg (S s).toPos x < D then (1 : ℝ) else 0) ≤
      min (D : ℝ) (deg (S t).toPos x : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih := ih (by omega)
    have hT := h.turn t ht
    rw [sum_range_succ]
    by_cases hx : x = u t ∨ x = v t
    · have h1 := hT.answer.deg_end (h.maker_not_free (by omega)) (ends_oth hx)
      rw [h1]
      by_cases h2 : deg (S t).toPos x < D
      · rw [ite_eq_left ⟨hx, h2⟩]
        rw [min_eq_right (by exact_mod_cast h2.le)] at ih
        rw [min_eq_right (by exact_mod_cast h2)]
        push_cast; linarith
      · rw [ite_eq_right (fun a => h2 a.2), add_zero]
        refine ih.trans (min_le_min_left _ ?_)
        push_cast; linarith
    · rw [ite_eq_right (fun a => hx a.1), add_zero,
        hT.answer.deg_other (fun a => hx (.inl a)) fun a => hx (.inr a)]
      exact ih

/-- **ST3, finite form.** If each of Maker's pairs has an end of degree below `D`, then
`T ≤ L + 2 D` for a number `L` with `L (1 - (D + e) / α) ≤ q - α`. -/
theorem light_threats (h : Run p N S u v) {D : ℕ}
    (hlight : ∀ t < N, deg (S t).toPos (u t) < D ∨ deg (S t).toPos (v t) < D) (hα : 0 < α)
    (hA : α ^ 2 ≤ (p.q : ℝ) ^ 2 - 2 * Fintype.card V - 6 * Z - 2 * p.q * p.e) (hZ0 : 0 ≤ Z)
    (hZ : ∀ t ≤ N, ∀ a o, ((S t).queue a o : ℝ) ≤ Z)
    (hn : 2 * (Fintype.card V + Z + (p.q + 1) * p.e) < (p.q : ℝ) ^ 2 - 1) {x y : V}
    (hf : (S N).free.Adj x y) :
    ∃ L : ℝ, (numThreats (S N).toPos x y : ℝ) ≤ L + 2 * D ∧ L * (1 - (D + p.e) / α) ≤ p.q - α := by
  set A := (p.q : ℝ) ^ 2 - 2 * Fintype.card V - 2 * Z - 2 * p.q * p.e with hAdef
  -- a turn is exempt if the end at which it counts is still light
  let g : State V → V → V → V → V → ℝ := fun S _ _ x _ => if deg S.toPos x < D then 0 else 1
  have h1 := h.pair_bound hα (A := A) (by linarith) hZ g (fun S u v x y => (D + p.e) * g S u v x y)
    (fun S u v x y => by simp only [g]; split_ifs <;> positivity) (fun t ht x y hf hc => ?_) le_rfl hf
  swap
  · by_cases hx : deg (S t).toPos x < D
    · exact .inl (by simp [g, hx])
    · refine .inr ⟨by simp [g, hx], ?_⟩
      have h2 := h.sqrt_le hZ hn ht.le hf
      have hT := h.turn t ht
      have h3 := hT.split y hc.1
      have h4 : (p.q : ℝ) ≤ left p (S t).toPos (u t) (v t) + tIn (S t) (u t) (v t) x y +
        tOut (S t) (u t) (v t) x y + deg (S t).toPos x := by exact_mod_cast h3.1
      have h5 : (tOut (S t) (u t) (v t) x y : ℝ) ≤ D := by
        have h6 := hT.tOut_le x y
        have h7 : deg (S t).toPos (oth (u t) (v t) x) < D := by
          have e := ends_oth hc.1
          rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
          · exact (hlight t ht).resolve_left (a ▸ hx)
          · exact (hlight t ht).resolve_right (a ▸ hx)
        exact_mod_cast h6.trans h7.le
      simp only [g, hx, ite_false, mul_one]
      linarith
  have h2 := h.threats_le le_rfl x y
  have h3 : √(A + 2 * Fintype.card V) ≤ p.q := by
    refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
    have : 0 ≤ 2 * (p.q : ℝ) * p.e := by positivity
    linarith
  have h4 : α ≤ √(A + 2 * gap (S N) x y) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := hZ N le_rfl x (some y)
    have h2 := hZ N le_rfl y (some x)
    unfold gap
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (common (S N).free x y)]
  have h5 : pairSum S u v (fun S u v x y => (D + p.e) * g S u v x y) N x y =
      (D + p.e) * pairSum S u v g N x y := by
    unfold pairSum
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  have h6 : pairSum S u v (fun _ _ _ _ _ => 1) N x y ≤ pairSum S u v g N x y + 2 * D := by
    have e1 := (h.early D le_rfl x).trans (min_le_left _ _)
    have e2 := (h.early D le_rfl y).trans (min_le_left _ _)
    have : pairSum S u v (fun _ _ _ _ _ => 1) N x y ≤ pairSum S u v g N x y +
        (∑ s ∈ range N, (if (x = u s ∨ x = v s) ∧ deg (S s).toPos x < D then (1 : ℝ) else 0) +
          ∑ s ∈ range N, (if (y = u s ∨ y = v s) ∧ deg (S s).toPos y < D then (1 : ℝ) else 0)) := by
      unfold pairSum
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      have key : ∀ x y, (if Counts (S s) (u s) (v s) x y then (1 : ℝ) else 0) ≤
          (if Counts (S s) (u s) (v s) x y then g (S s) (u s) (v s) x y else 0) +
            if (x = u s ∨ x = v s) ∧ deg (S s).toPos x < D then (1 : ℝ) else 0 := by
        intro x y
        by_cases hc : Counts (S s) (u s) (v s) x y
        · by_cases hd : deg (S s).toPos x < D
          · simp [hc, hc.1, hd, g]
          · simp [hc, hd, g]
        · rw [ite_eq_right hc, ite_eq_right hc]; split_ifs <;> simp
      linarith [key x y, key y x]
    linarith
  refine ⟨pairSum S u v g N x y, by linarith, ?_⟩
  rw [h5, mul_div_right_comm] at h1
  linarith

end finite

/-! ### Large `n` -/

/-- The parameters for `n` vertices: `q = ⌈√(β n)⌉`, `e = ⌈μ q⌉`, `l = 4 log (2 n) / (μ q²)`. So both `η`
and `ε` of the note are `μ`. -/
noncomputable def par (β μ : ℝ) (n : ℕ) : Params :=
  ⟨⌈√(β * n)⌉₊, ⌈μ * ⌈√(β * n)⌉₊⌉₊, 4 * Real.log (2 * n) / (μ * (⌈√(β * n)⌉₊ : ℝ) ^ 2)⟩

/-- For large `n` the queues are at most `μ q²`, `1 ≤ μ q`, `e ≤ 2 μ q` and `β n ≤ q²`. -/
lemma large {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧
    1 ≤ μ * (par β μ n).q ∧ β * n ≤ ((par β μ n).q : ℝ) ^ 2 ∧ ((par β μ n).e : ℝ) ≤ 2 * μ * (par β μ n).q ∧
    ∀ (N : ℕ) (S : ℕ → State (Fin n)) (u v : ℕ → Fin n), Run (par β μ n) N S u v →
      ∀ t ≤ N, ∀ a o, ((S t).queue a o : ℝ) ≤ μ * ((par β μ n).q : ℝ) ^ 2 := by
  set ξ := min (μ * μ / 20) (μ / 4) with hξ
  have hξ0 : 0 < ξ := lt_min (by positivity) (by positivity)
  obtain ⟨n₁, hn₁⟩ := Balancing.smallness_eventually (ε := 1) (C := √β + 1) one_pos
    (show 0 < ξ * β by positivity)
  refine ⟨max (max n₁ 1) ⌈(1 / μ) ^ 2 / β⌉₊, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsmall := hn₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hbig : (1 / μ) ^ 2 / β ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  simp only [par]
  have hq1 : √(β * n) ≤ ⌈√(β * (n : ℝ))⌉₊ := Nat.le_ceil _
  have hq2 : (⌈√(β * (n : ℝ))⌉₊ : ℝ) ≤ √(β * n) + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  generalize ⌈√(β * (n : ℝ))⌉₊ = q at *
  have hs0 : 0 < √(β * n) := Real.sqrt_pos.2 (by positivity)
  have hq0 : (0 : ℝ) < q := hs0.trans_le hq1
  have hq1' : 1 ≤ q := by exact_mod_cast hq0
  have hqn : β * n ≤ (q : ℝ) ^ 2 := (Real.sqrt_le_left hq0.le).1 hq1
  have hμq : 1 ≤ μ * q := by
    have : 1 / μ ≤ q := by
      refine le_trans (Real.le_sqrt_of_sq_le ?_) hq1
      have := (div_le_iff₀ hβ).1 hbig
      linarith
    have := (div_le_iff₀ hμ).1 this
    linarith
  have he : (⌈μ * (q : ℝ)⌉₊ : ℝ) ≤ 2 * μ * q := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ μ * q by positivity)).le
    linarith
  have hlog : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hlq : Real.log (2 * (n : ℝ)) ≤ ξ * q := by
    have h1 : (q : ℝ) ≤ (√β + 1) * √n := by
      rw [Real.sqrt_mul hβ.le] at hq2
      have := Real.one_le_sqrt.2 hnR
      linarith
    have h2 := hsmall q h1
    unfold Balancing.lam at h2
    rw [one_mul, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h2
    have h3 : ξ * β * n ≤ ξ * q * q := by nlinarith
    exact le_of_mul_le_mul_right (h2.trans h3) hq0
  have x1 : ξ * q ≤ μ * μ / 20 * q := mul_le_mul_of_nonneg_right (min_le_left _ _) hq0.le
  have x2 : ξ * q ≤ μ / 4 * q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq0.le
  refine ⟨hn1, hμq, hqn, he, fun N S u v h t ht a o => ?_⟩
  refine (h.queue_le (by positivity) hq1' ?_ ?_ ht a o).trans_eq ?_
  · show 4 * Real.log (2 * n) / (μ * (q : ℝ) ^ 2) * q ≤ 1
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  · show 5 * (4 * Real.log (2 * n) / (μ * (q : ℝ) ^ 2) * q * q) ≤ (⌈μ * (q : ℝ)⌉₊ : ℝ)
    refine le_trans ?_ (Nat.le_ceil _)
    have : 5 * (4 * Real.log (2 * n) / (μ * (q : ℝ) ^ 2) * q * q) = 20 * Real.log (2 * n) / μ := by
      field_simp; ring
    rw [this, div_le_iff₀ hμ]
    nlinarith
  · rw [Fintype.card_fin]
    field_simp

/-- The numbers of ST3, in units of `q`. -/
lemma light_num {a d : ℝ} (ha1 : a < 1) (ha0 : 0 < a) (hd0 : 0 < d) (hd : d * (1 + 2 * √a) < a) :
    ∃ α μ : ℝ, 0 < α ∧ 0 < μ ∧ α ^ 2 ≤ a - 10 * μ ∧ 11 * μ < a ∧ 2 * d + 2 * μ ≤ 1 ∧ d + 3 * μ < α ∧
      (1 - α) * α ≤ (α - d - 3 * μ) * (1 - 2 * d - 2 * μ) := by
  set r := √a with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 ha0
  have hra : r ^ 2 = a := Real.sq_sqrt ha0.le
  have hr1 : r < 1 := by nlinarith
  rw [← hra] at hd ⊢
  set f := r ^ 2 - d * (1 + 2 * r) with hf
  have hf0 : 0 < f := by linarith
  have hfr : f ≤ r ^ 2 := by have : 0 < d * (1 + 2 * r) := by positivity
                             linarith
  have hrr : r ^ 2 < r := by nlinarith
  have hfr0 : 0 < f * r := by positivity
  have hff : f * r ≤ f := by nlinarith
  have hfr2 : f * r ≤ r ^ 2 := hff.trans hfr
  have hd3 : d < 1 / 3 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 + 2 * r by positivity)]
  have hf2 : f * f ≤ f * r := mul_le_mul_of_nonneg_left (by linarith) hf0.le
  have hα2 : (r - f / 4) ^ 2 = r ^ 2 - f * r / 2 + f * f / 16 := by ring
  have hα0 : 0 < r - f / 4 := by linarith
  have hα1 : r - f / 4 < 1 := by linarith
  have key : d * (1 + 2 * (r - f / 4)) + f / 2 ≤ (r - f / 4) ^ 2 := by
    rw [hα2]
    have : 0 < d * f := by positivity
    have : 0 ≤ f * f := by positivity
    nlinarith
  have hfd : f ≤ 1 := by nlinarith
  refine ⟨r - f / 4, f * r / 100, hα0, by positivity, by rw [hα2]; linarith, by linarith, by linarith,
    ?_, ?_⟩
  · have : 0 < d * (r - f / 4) := by positivity
    nlinarith
  · generalize r - f / 4 = α at *
    have hm0 : 0 < f * r / 100 := by positivity
    have hm1 : f * r / 100 ≤ f / 100 := by linarith
    generalize f * r / 100 = m at *
    have e1 : (α - d - 3 * m) * (1 - 2 * d - 2 * m) =
      (α - d) * (1 - 2 * d) - 3 * m * (1 - 2 * d) - 2 * m * (α - d) + 6 * m * m := by ring
    rw [e1]
    have e2 : 3 * m * (1 - 2 * d) ≤ 3 * m := by nlinarith
    have e3 : 2 * m * (α - d) ≤ 2 * m := by nlinarith
    nlinarith [sq_nonneg d, mul_pos hm0 hm0]

lemma light_fin {α μ d q D e L T : ℝ} (hα : 0 < α) (hq : 0 < q) (c3 : 2 * d + 2 * μ ≤ 1)
    (c4 : d + 3 * μ < α) (c5 : (1 - α) * α ≤ (α - d - 3 * μ) * (1 - 2 * d - 2 * μ))
    (hD : D ≤ (d + μ) * q) (he : e ≤ 2 * μ * q) (h1 : T ≤ L + 2 * D)
    (h2 : L * (1 - (D + e) / (α * q)) ≤ q - α * q) : T ≤ q := by
  suffices h : L ≤ (1 - 2 * d - 2 * μ) * q by linarith
  rcases le_or_gt L 0 with hL | hL
  · exact hL.trans (mul_nonneg (by linarith) hq.le)
  have h3 : L * (α - d - 3 * μ) ≤ (1 - α) * α * q := by
    have e1 : L * (1 - (D + e) / (α * q)) * (α * q) = L * (α * q - (D + e)) := by field_simp
    have e2 := mul_le_mul_of_nonneg_right h2 (mul_pos hα hq).le
    rw [e1] at e2
    have e3 : L * ((α - d - 3 * μ) * q) ≤ L * (α * q - (D + e)) :=
      mul_le_mul_of_nonneg_left (by linarith) hL.le
    refine le_of_mul_le_mul_right ?_ hq
    calc L * (α - d - 3 * μ) * q = L * ((α - d - 3 * μ) * q) := by ring
      _ ≤ (q - α * q) * (α * q) := e3.trans e2
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_right c5 hq.le
  refine le_of_mul_le_mul_right (?_ : _ ≤ _ * (α - d - 3 * μ)) (by linarith)
  linarith

/-- **Theorem ST3, for the plain game,** with a slightly wider range of `δ`. Let
`β > 2`, `a = 1 - 2 / β`, `δ > 0` and `δ (1 + 2 √a) < a`. For `n` large, in the game on `n` vertices with
bias `q = ⌈√(β n)⌉`, Breaker has a strategy such that Maker has no triangle after any legal play in which
each of his pairs had an end of degree below `δ q` when he took it. -/
theorem light_end_wide {β δ : ℝ} (hβ : 2 < β) (hδ0 : 0 < δ) (hδ : δ * (1 + 2 * √(1 - 2 / β)) < 1 - 2 / β) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ σ : Strategy (Fin n), Obeys ⌈√(β * n)⌉₊ σ ∧
      ∀ h, Legal σ h → LightEnd σ (δ * ⌈√(β * n)⌉₊) h → (after σ h).maker.CliqueFree 3 := by
  have hβ0 : 0 < β := by linarith
  have h2β : 0 < 2 / β := by positivity
  have h2β1 : 2 / β < 1 := (div_lt_one hβ0).2 hβ
  obtain ⟨α, μ, hα, hμ, c1, c2, c3, c4, c5⟩ := light_num (a := 1 - 2 / β) (by linarith) (by linarith) hδ0 hδ
  obtain ⟨n₀, hn₀⟩ := large hβ0 hμ
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨n1, q0, q1, q2, q3⟩ := hn₀ n hn
  have hpq : (par β μ n).q = ⌈√(β * n)⌉₊ := rfl
  rw [← hpq]
  generalize par β μ n = p at *
  have : Nonempty (Fin n) := ⟨⟨0, n1⟩⟩
  have hq : (0 : ℝ) < p.q := by
    by_contra hc
    have : (p.q : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
    rw [this] at q0; linarith
  have hq2 : (0 : ℝ) < (p.q : ℝ) ^ 2 := by positivity
  have hnq : 2 * (n : ℝ) ≤ 2 / β * (p.q : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ0]; linarith
  have heq : (p.q : ℝ) * p.e ≤ 2 * μ * (p.q : ℝ) ^ 2 := by nlinarith
  have hqq : (p.q : ℝ) ≤ μ * (p.q : ℝ) ^ 2 := by nlinarith
  set D := ⌈δ * (p.q : ℝ)⌉₊ with hD
  have hD1 : (D : ℝ) ≤ (δ + μ) * p.q := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ δ * p.q by positivity)).le
    linarith
  let A : SimpleGraph (Fin n) → Fin n → Fin n → Prop := fun M x y => deg ⟨M, ⊥⟩ x < D ∨ deg ⟨M, ⊥⟩ y < D
  have room : ∀ (N : ℕ) (S : ℕ → State (Fin n)) (u v : ℕ → Fin n), Run p N S u v →
      (∀ t < N, A (S t).maker (u t) (v t)) →
      ∀ x y, (S N).free.Adj x y → numThreats (S N).toPos x y ≤ p.q := by
    intro N S u v h hA x y hf
    have hαq : 0 < α * p.q := by positivity
    have hA' : (α * p.q) ^ 2 ≤ (p.q : ℝ) ^ 2 - 2 * Fintype.card (Fin n) - 6 * (μ * (p.q : ℝ) ^ 2) -
        2 * p.q * p.e := by
      rw [Fintype.card_fin, mul_pow]
      have := mul_le_mul_of_nonneg_right c1 hq2.le
      linarith
    have he1 : (p.e : ℝ) ≤ 2 * μ * (p.q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ p.q := by exact_mod_cast hq
      nlinarith [Nat.cast_nonneg (α := ℝ) p.e]
    have hsq1 : (1 : ℝ) ≤ μ * (p.q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ p.q := by exact_mod_cast hq
      linarith
    have hn' : 2 * (Fintype.card (Fin n) + μ * (p.q : ℝ) ^ 2 + (p.q + 1) * p.e) < (p.q : ℝ) ^ 2 - 1 := by
      rw [Fintype.card_fin]
      have := mul_lt_mul_of_pos_right c2 hq2
      linarith
    have hlight : ∀ t < N, deg (S t).toPos (u t) < D ∨ deg (S t).toPos (v t) < D := hA
    obtain ⟨L, h4, h5⟩ := light_threats h hlight hαq hA' (by positivity) (q3 N S u v h) hn' hf
    exact_mod_cast light_fin hα hq c3 c4 c5 hD1 q2 h4 h5
  obtain ⟨σ, h1, h2⟩ := wins p A room
  refine ⟨σ, h1, fun h hl hp => h2 h hl ?_⟩
  clear hl
  induction h with
  | nil => trivial
  | cons m h ih =>
    exact ⟨hp.1.imp (fun a => Nat.lt_ceil.2 a) fun a => Nat.lt_ceil.2 a, ih hp.2⟩

/-- **Theorem ST3, for the plain game.** Let `β > 2` and
`0 < δ < (1 - 2 / β) / 4`. For `n` large, in the game on `n` vertices with bias `q = ⌈√(β n)⌉`, Breaker has
a strategy such that Maker has no triangle after any legal play in which each of his pairs had an end of
degree below `δ q` when he took it. -/
theorem light_end {β δ : ℝ} (hβ : 2 < β) (hδ0 : 0 < δ) (hδ : δ < (1 - 2 / β) / 4) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ σ : Strategy (Fin n), Obeys ⌈√(β * n)⌉₊ σ ∧
      ∀ h, Legal σ h → LightEnd σ (δ * ⌈√(β * n)⌉₊) h → (after σ h).maker.CliqueFree 3 := by
  refine light_end_wide hβ hδ0 ?_
  have h1 : √(1 - 2 / β) ≤ 1 := Real.sqrt_le_one.2 (by have : 0 < 2 / β := by positivity
                                                       linarith)
  nlinarith

/-! ### The frame for all plays -/

lemma frame_fin {a s μ α q e E T : ℝ} (hα : 0 < α) (_ : α ≤ 1) (hα2 : α ^ 2 = a - s / 2) (hq : 0 < q)
    (hs : 0 < s) (hμ : 40 * μ ≤ s) (he : e ≤ 2 * μ * q) (hE : E ≤ (a - s) * q ^ 2) (h2 : 4 * μ < α)
    (h : T * (1 - e / (α * q)) ≤ q - α * q + E / (α * q)) : T ≤ q := by
  have h3 : 0 < 1 - e / (α * q) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  refine le_of_mul_le_mul_right (h.trans ?_) h3
  have h4 : E / (α * q) ≤ (a - s) * q ^ 2 / (α * q) := div_le_div_of_nonneg_right hE (by positivity)
  have h5 : (a - s) * q ^ 2 / (α * q) = α * q - s / 2 * q / α := by
    field_simp; rw [hα2]; ring
  have h6 : q * (e / (α * q)) ≤ s / 2 * q / α := by
    have : q * (e / (α * q)) = e / α := by field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ hα.le
    nlinarith
  linarith

/-- What both frames need for large `n`. -/
lemma frame_num {β s μ : ℝ} (hβ : 2 < β) (_ : 0 < s) (hsa : s ≤ 1 - 2 / β) (hμ : 0 < μ) (hμs : 40 * μ ≤ s)
    {n : ℕ} {p : Params} (q0 : 1 ≤ μ * p.q) (q1 : β * n ≤ (p.q : ℝ) ^ 2) (q2 : (p.e : ℝ) ≤ 2 * μ * p.q) :
    ∃ α, 0 < α ∧ α ≤ 1 ∧ α ^ 2 = 1 - 2 / β - s / 2 ∧ 4 * μ < α ∧ (0 : ℝ) < p.q ∧
      (α * p.q) ^ 2 ≤ (p.q : ℝ) ^ 2 - 2 * n - 6 * (μ * (p.q : ℝ) ^ 2) - 2 * p.q * p.e ∧
      2 * (n + μ * (p.q : ℝ) ^ 2 + (p.q + 1) * p.e) < (p.q : ℝ) ^ 2 - 1 ∧ (p.e : ℝ) ≤ α * p.q := by
  have hβ0 : 0 < β := by linarith
  have h2β : 0 < 2 / β := by positivity
  have hα2 : √(1 - 2 / β - s / 2) ^ 2 = 1 - 2 / β - s / 2 := Real.sq_sqrt (by linarith)
  have hα : 0 < √(1 - 2 / β - s / 2) := Real.sqrt_pos.2 (by linarith)
  have hα1 : √(1 - 2 / β - s / 2) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  generalize √(1 - 2 / β - s / 2) = α at *
  have h4 : 4 * μ < α := by nlinarith
  have hq : (0 : ℝ) < p.q := by
    by_contra hc
    have : (p.q : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
    rw [this] at q0; linarith
  have hq2 : (0 : ℝ) < (p.q : ℝ) ^ 2 := by positivity
  have hq1 : (1 : ℝ) ≤ p.q := by exact_mod_cast hq
  have hnq : 2 * (n : ℝ) ≤ 2 / β * (p.q : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ0]; linarith
  have heq : (p.q : ℝ) * p.e ≤ 2 * μ * (p.q : ℝ) ^ 2 := by nlinarith
  have hqq : (p.q : ℝ) ≤ μ * (p.q : ℝ) ^ 2 := by nlinarith
  have he1 : (p.e : ℝ) ≤ 2 * μ * (p.q : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) p.e]
  have hs2 := mul_le_mul_of_nonneg_right hμs hq2.le
  have hs3 := mul_le_mul_of_nonneg_right hsa hq2.le
  have hμ2 : 0 < μ * (p.q : ℝ) ^ 2 := by positivity
  refine ⟨α, hα, hα1, hα2, h4, hq, ?_, by linarith, by nlinarith⟩
  rw [mul_pow, hα2]
  linarith

/-- **Theorem ST4, for the plain game.** Let `β > 2`, `a = 1 - 2 / β` and
`0 < σ ≤ a`. For all small `μ > 0` and all large `n`: if in every run of rule R the excess of every free pair
is at most `(a - σ) q²`, then Breaker wins the plain game with bias `q = ⌈√(β n)⌉`. -/
theorem wins_of_excess {β s μ : ℝ} (hβ : 2 < β) (hs : 0 < s) (hsa : s ≤ 1 - 2 / β) (hμ : 0 < μ)
    (hμs : 40 * μ ≤ s) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ (N : ℕ) (S : ℕ → State (Fin n)) (u v : ℕ → Fin n), Run (par β μ n) N S u v →
        ∀ x y, (S N).free.Adj x y → pairSum S u v (excess (par β μ n).q) N x y ≤
          (1 - 2 / β - s) * ((par β μ n).q : ℝ) ^ 2) →
      ∃ σ : Strategy (Fin n), Obeys ⌈√(β * n)⌉₊ σ ∧ ∀ h, Legal σ h → (after σ h).maker.CliqueFree 3 := by
  obtain ⟨n₀, hn₀⟩ := large (show 0 < β by linarith) hμ
  refine ⟨n₀, fun n hn hE => ?_⟩
  obtain ⟨n1, q0, q1, q2, q3⟩ := hn₀ n hn
  have hpq : (par β μ n).q = ⌈√(β * n)⌉₊ := rfl
  rw [← hpq]
  generalize par β μ n = p at *
  have : Nonempty (Fin n) := ⟨⟨0, n1⟩⟩
  obtain ⟨α, hα, hα1, hα2, h4, hq, hA, -, he⟩ := frame_num hβ hs hsa hμ hμs q0 q1 q2
  have hplay : ∀ σ : Strategy (Fin n), ∀ h, Plays (fun _ _ _ => True) σ h := fun σ h => by
    induction h with
    | nil => trivial
    | cons m h ih => exact ⟨trivial, ih⟩
  obtain ⟨σ, h1, h2⟩ := wins p (fun _ _ _ => True) (fun N S u v h _ x y hf => by
    have h5 := excess_threats (Z := μ * (p.q : ℝ) ^ 2) h (mul_pos hα hq) (by
      rw [Fintype.card_fin]
      have : 0 < μ * (p.q : ℝ) ^ 2 := by positivity
      have : 0 ≤ 2 * (p.q : ℝ) * p.e := by positivity
      linarith) (q3 N S u v h) hf he
    exact_mod_cast frame_fin hα hα1 hα2 hq hs hμs q2 (hE N S u v h x y hf) h4 h5)
  exact ⟨σ, h1, fun h hl => h2 h hl (hplay σ h)⟩

/-- **Corollary ST5, for the plain game.** Let `β > 2` and `0 < σ ≤ β - 2`. For all small `μ > 0` and all
large `n`: if in every run of rule R every free pair has at most `(β - 2 - σ) n` burned vertices, then
Breaker wins the plain game with bias `⌈√(β n)⌉`. -/
theorem wins_of_burn {β s μ : ℝ} (hβ : 2 < β) (hs : 0 < s) (hsa : s ≤ β - 2) (hμ : 0 < μ)
    (hμs : 40 * μ ≤ s / β) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ (N : ℕ) (S : ℕ → State (Fin n)) (u v : ℕ → Fin n), Run (par β μ n) N S u v →
        ∀ x y, (S N).free.Adj x y →
          pairSum S u v (fun S u v x y => tOut S u v x y) N x y ≤ (β - 2 - s) * n) →
      ∃ σ : Strategy (Fin n), Obeys ⌈√(β * n)⌉₊ σ ∧ ∀ h, Legal σ h → (after σ h).maker.CliqueFree 3 := by
  have hβ0 : 0 < β := by linarith
  have hs' : 0 < s / β := by positivity
  have ha : (β - 2) / β = 1 - 2 / β := by field_simp
  have hsa' : s / β ≤ 1 - 2 / β := by rw [← ha]; exact div_le_div_of_nonneg_right hsa hβ0.le
  obtain ⟨n₀, hn₀⟩ := large hβ0 hμ
  refine ⟨n₀, fun n hn hE => ?_⟩
  obtain ⟨n1, q0, q1, q2, q3⟩ := hn₀ n hn
  have hpq : (par β μ n).q = ⌈√(β * n)⌉₊ := rfl
  rw [← hpq]
  generalize par β μ n = p at *
  have : Nonempty (Fin n) := ⟨⟨0, n1⟩⟩
  obtain ⟨α, hα, hα1, hα2, h4, hq, hA, hn', he⟩ := frame_num hβ hs' hsa' hμ hμs q0 q1 q2
  have hplay : ∀ σ : Strategy (Fin n), ∀ h, Plays (fun _ _ _ => True) σ h := fun σ h => by
    induction h with
    | nil => trivial
    | cons m h ih => exact ⟨trivial, ih⟩
  have hburn : (β - 2 - s) * n ≤ (1 - 2 / β - s / β) * (p.q : ℝ) ^ 2 := by
    have h1 : (1 - 2 / β - s / β) = (β - 2 - s) / β := by field_simp
    rw [h1, div_mul_eq_mul_div, le_div_iff₀ hβ0]
    have := mul_le_mul_of_nonneg_left q1 (show 0 ≤ β - 2 - s by linarith)
    linarith
  obtain ⟨σ, h1, h2⟩ := wins p (fun _ _ _ => True) (fun N S u v h _ x y hf => by
    have h5 := burn_threats (Z := μ * (p.q : ℝ) ^ 2) h (mul_pos hα hq) (by rw [Fintype.card_fin]; exact hA)
      (by positivity) (q3 N S u v h) (by rw [Fintype.card_fin]; exact hn') hf he
    exact_mod_cast frame_fin hα hα1 hα2 hq hs' hμs q2 ((hE N S u v h x y hf).trans hburn) h4 h5)
  exact ⟨σ, h1, fun h hl => h2 h hl (hplay σ h)⟩

end RuleR
