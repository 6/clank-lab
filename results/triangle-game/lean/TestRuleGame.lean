import StarMain
import TestRule

/-!
# The rule of `TestRuleDefs.lean` as a strategy of the plain game, and Counting lemma for large `n`
-/

namespace TestRule

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open RuleR (Answer freeAfter freeAfter_adj oth ends_oth)
open StarTwins (pairs pairs_mono pairs_delete pairs_pos freePairs_card pairs_take)
open scoped Classical

set_option linter.unusedSectionVars false

variable {V S : Type*} [Fintype V] [Fintype S] {p : Params V S}

lemma exists_next (hp : Share p) (S₀ : State V S) (m : V × V) : ∃ S₁, Next p S₀ m S₁ := by
  by_cases H : S₀.free.Adj m.1 m.2 ∧ numThreats S₀.toPos m.1 m.2 ≤ p.q
  · obtain ⟨S₁, h⟩ := exists_turn p S₀ H.1 H.2
    refine ⟨S₁, h.maker_eq, h.answer.le.trans h.freeAfter_le, ?_, fun _ _ => h⟩
    rw [freePairs_card, freePairs_card, pairs_take H.1, h.pairs_eq hp]
    omega
  · obtain ⟨G, P, hB⟩ := Best.exist S₀.w p.κ (fun _ _ => 0) p.q (take S₀.toPos m).free S₀.num
    refine ⟨⟨⟨(take S₀.toPos m).maker, G⟩, S₀.hist, S₀.w, S₀.num⟩, rfl, hB.free_le, ?_, fun a b => absurd ⟨a, b⟩ H⟩
    rw [freePairs_card, freePairs_card]
    exact hB.pairs_eq

lemma track_next (hp : Share p) (m : V × V) (h : List (V × V)) : Next p (track p h) m (track p (m :: h)) := by
  have H := exists_next hp (track p h) m
  rw [track, dite_eq_left H]
  exact H.choose_spec

/-- The strategy leads to the tracked positions. -/
theorem after_rule (hp : Share p) (h : List (V × V)) : after (rule p) h = (track p h).toPos := by
  induction h with
  | nil => rfl
  | cons m h ih =>
    have hN := track_next hp m h
    have hP : ∀ P Q : Pos V, P.maker = Q.maker → P.free = Q.free → P = Q := by
      rintro ⟨a, b⟩ ⟨c, d⟩ rfl rfl; rfl
    refine hP _ _ ?_ ?_
    · rw [hN.maker_eq, ← ih]; rfl
    · ext x y
      change ((take (after (rule p) h) m).free.deleteEdges (rule p (m :: h))).Adj x y ↔ _
      rw [ih, SimpleGraph.deleteEdges_adj]
      simp only [rule, coe_sdiff, Set.mem_sdiff, mem_coe, freePairs, mem_filter, mem_univ, true_and,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hc
        exact h2 ⟨h1, hc⟩
      · exact fun h1 => ⟨hN.free_le h1, fun h2 => h2.2 h1⟩

/-- **The strategy obeys the rules of the plain game,** in every position and for every family of tests. -/
theorem rule_obeys (hp : Share p) : Obeys p.q (rule p) := by
  intro m h
  have hN := track_next hp m h
  rw [after_rule hp]
  refine ⟨sdiff_subset, ?_⟩
  have h1 : freePairs (track p (m :: h)).toPos ⊆ freePairs (take (track p h).toPos m) := by
    intro e he
    simp only [freePairs, mem_filter, mem_univ, true_and] at he ⊢
    exact SimpleGraph.edgeSet_mono hN.free_le he
  simp only [rule]
  rw [card_sdiff_of_subset h1, hN.budget]
  omega

/-- The play `h` (Maker's pairs, latest first) against the strategy is the run `St`, `u`, `v`. -/
structure Follows (p : Params V S) (h : List (V × V)) (St : ℕ → State V S) (u v : ℕ → V) : Prop where
  run : Run p h.length St u v
  state : ∀ t ≤ h.length, St t = track p (h.drop (h.length - t))
  pair : ∀ t < h.length, h[h.length - 1 - t]? = some (u t, v t)

lemma Follows.last {h : List (V × V)} {St : ℕ → State V S} {u v : ℕ → V} (F : Follows p h St u v) :
    St h.length = track p h := by simpa using F.state _ le_rfl

/-- The positions of the run are those of the game. -/
lemma Follows.pos (hp : Share p) {h : List (V × V)} {St : ℕ → State V S} {u v : ℕ → V} (F : Follows p h St u v)
    {t : ℕ} (ht : t ≤ h.length) : (St t).toPos = after (rule p) (h.drop (h.length - t)) := by
  rw [after_rule hp, F.state t ht]

/-- The first `s` turns. -/
lemma Follows.part {h : List (V × V)} {St : ℕ → State V S} {u v : ℕ → V} (F : Follows p h St u v) {s : ℕ}
    (hs : s ≤ h.length) : Follows p (h.drop (h.length - s)) St u v ∧ (h.drop (h.length - s)).length = s := by
  have len : (h.drop (h.length - s)).length = s := by rw [List.length_drop]; omega
  refine ⟨⟨by rw [len]; exact F.run.prefix_run hs, fun t ht => ?_, fun t ht => ?_⟩, len⟩
  · rw [len] at ht ⊢
    rw [List.drop_drop, F.state t (by omega)]
    congr 2; omega
  · rw [len] at ht ⊢
    rw [List.getElem?_drop, ← F.pair t (by omega)]
    congr 1; omega

/-- **Every legal play is a run of the rule,** as long as no pair with more than `q` threats was free: either all
of the play `h`, or a part `h'` of it from the start, after which such a pair is free. -/
theorem follows [Nonempty V] (hp : Share p) (h : List (V × V)) (hl : Legal (rule p) h) :
    (∃ St u v, Follows p h St u v) ∨ ∃ h', h' <:+ h ∧ ∃ St u v, Follows p h' St u v ∧
      ∃ x y, (St h'.length).free.Adj x y ∧ p.q < numThreats (St h'.length).toPos x y := by
  induction h with
  | nil =>
    obtain ⟨x⟩ := ‹Nonempty V›
    refine .inl ⟨fun _ => begin p, fun _ => x, fun _ => x, ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩, ?_,
      fun t ht => absurd ht (Nat.not_lt_zero t)⟩
    intro t _
    simp [track]
  | cons m h ih =>
    rcases ih hl.2 with ⟨St, u, v, F⟩ | ⟨h', h1, h2⟩
    swap
    · exact .inr ⟨h', h1.trans (List.suffix_cons m h), h2⟩
    have hfree : (St h.length).free.Adj m.1 m.2 := by
      have := hl.1
      rwa [after_rule hp, ← F.last] at this
    by_cases hT : numThreats (St h.length).toPos m.1 m.2 ≤ p.q
    swap
    · exact .inr ⟨h, List.suffix_cons m h, St, u, v, F, m.1, m.2, hfree, not_le.1 hT⟩
    left
    have hturn := (track_next hp m h).rule (by rwa [← F.last]) (by rwa [← F.last])
    rw [← F.last] at hturn
    have len : (m :: h).length = h.length + 1 := rfl
    refine ⟨fun t => if t = h.length + 1 then track p (m :: h) else St t,
      fun t => if t = h.length then m.1 else u t, fun t => if t = h.length then m.2 else v t, ⟨?_, ?_⟩, ?_, ?_⟩
    · simpa using F.run.start
    · intro t ht
      by_cases htN : t = h.length
      · subst htN; simpa using hturn
      · have h1 : t ≠ h.length + 1 := by omega
        have h2 : t + 1 ≠ h.length + 1 := by omega
        simpa only [htN, h1, h2, ite_false] using F.run.turn t (by omega)
    · intro t ht
      by_cases h1 : t = h.length + 1
      · subst h1; simp
      · have h2 : (m :: h).length - t = (h.length - t) + 1 := by omega
        simp only [h1, ite_false]
        rw [h2, List.drop_succ_cons]
        exact F.state t (by omega)
    · intro t ht
      by_cases h1 : t = h.length
      · subst h1; simp
      · have h2 : (m :: h).length - 1 - t = (h.length - 1 - t) + 1 := by omega
        simp only [h1, ite_false]
        rw [h2, List.getElem?_cons_succ]
        exact F.pair t (by omega)

namespace Run

variable {N : ℕ} {St : ℕ → State V S} {u v : ℕ → V}

lemma threatFree (h : Run p N St u v) {t : ℕ} (ht : t ≤ N) : ThreatFree (St t).toPos := by
  induction t with
  | zero => intro x w y hx; rw [h.start] at hx; exact absurd hx (by simp [begin])
  | succ t ih => exact (h.turn t ht).answer.threatFree (ih (by omega))

/-- In a run Maker has no triangle. -/
lemma noTriangle (h : Run p N St u v) {t : ℕ} (ht : t ≤ N) : NoTriangle (St t).toPos := by
  induction t with
  | zero => intro x w y hx; rw [h.start] at hx; exact absurd hx (by simp [begin])
  | succ t ih =>
    have hT := (h.turn t ht).answer
    have hP : PlainTurn (breakerClaims (St t).toPos (St (t + 1)).toPos (u t) (v t)).card (St t).toPos
        (St (t + 1)).toPos (u t) (v t) := ⟨hT.free_uv, hT.maker_eq, hT.free_le,
      fun hf => (freeAfter_adj (hT.le hf)).2.1 (ends_left _ _), le_rfl⟩
    exact hP.noTriangle (h.threatFree (by omega)) (ih (by omega))

end Run

/-- If Maker has a triangle, then before that a free pair had more than `q` threats, and until then the play was a
run of the rule. -/
theorem of_triangle [Nonempty V] (hp : Share p) (h : List (V × V)) (hl : Legal (rule p) h)
    (ht : ¬ (after (rule p) h).maker.CliqueFree 3) : ∃ h', h' <:+ h ∧ ∃ St u v, Follows p h' St u v ∧
      ∃ x y, (St h'.length).free.Adj x y ∧ p.q < numThreats (St h'.length).toPos x y := by
  refine (follows hp h hl).resolve_left ?_
  rintro ⟨St, u, v, F⟩
  refine ht ?_
  have := (noTriangle_iff _).1 (F.run.noTriangle le_rfl)
  rwa [F.last, ← after_rule hp] at this

/-! ### Counting lemma for large `n` -/

/-- The weight sum of Theorem 1, `Σ c · g(e)` over the turns `i, …, t - 1`. -/
noncomputable def dues (p : Params V S) (St : ℕ → State V S) (u v : ℕ → V) (τ : V ⊕ S) (i t : ℕ) : ℝ :=
  ∑ j ∈ Ico i t, (cl p.q St u v j : ℝ) * weight p (St j).hist τ s(u j, v j)

/-- The weight of the claims in the turns `i, …, t - 1`. -/
noncomputable def paid (p : Params V S) (St : ℕ → State V S) (u v : ℕ → V) (τ : V ⊕ S) (i t : ℕ) : ℝ :=
  ∑ j ∈ Ico i t, ∑ f ∈ claims St u v j, weight p (St (j + 1)).hist τ f

/-- **Theorem 1, in the plain game.** For `n` large, `b₁ n ≤ q² ≤ b₂ n` and every family of
at most `e^(A n)` slow tests, the strategy obeys the rules, and in every run with `c ≥ c₀ q` in all turns and every
interval of turns, the claims at a vertex number at least `(1 - η) Σ c - ε q²`, and the claims weigh at least
`(1 - η) Σ c g(e) - ε n²` in every test. -/
theorem theorem_one_game {b₁ b₂ c₀ η ε A L : ℝ} (hb : 0 < b₁) (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 < ε) (hA : 0 < A) (hL : 0 ≤ L) : ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → b₁ * n ≤ (q : ℝ) ^ 2 →
      (q : ℝ) ^ 2 ≤ b₂ * n → ∀ (T : Type) [Fintype T] (test : T → Hist (Fin n) → Sym2 (Fin n) → ℝ),
      Family q c₀ A L test → ∀ p, p = par η (ε / 2) A L n q test → Obeys q (rule p) ∧
        ∀ N St u v, Run p N St u v → (∀ j < N, c₀ * q ≤ cl q St u v j) → ∀ i t, i ≤ t → t ≤ N →
          (∀ x, (1 - η) * dues p St u v (.inl x) i t - ε * q ^ 2 ≤ paid p St u v (.inl x) i t) ∧
          ∀ s, (1 - η) * dues p St u v (.inr s) i t - ε * n ^ 2 ≤ paid p St u v (.inr s) i t := by
  obtain ⟨n₀, H⟩ := SlowTests.large (b₁ := b₁) (b₂ := b₂) (L := L) hb hc hη (half_pos hε) hA
  refine ⟨max n₀ ⌈b₂⌉₊, fun n q hn lo hi T _ test fam p hp => ?_⟩
  have big := H n q ((le_max_left _ _).trans hn) lo hi
  have nb : b₂ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast big.q1
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast big.n2
  have e1 : 1 ≤ ε / 2 * q := by
    have h1 : (1 : ℝ) / 2 ≤ Real.log n :=
      (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans (Real.log_le_log two_pos n2)
    have h2 : η * c₀ ≤ 1 := by nlinarith
    have h3 : η * c₀ * (ε / 2 * q) ≤ 1 * (ε / 2 * q) := mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith [big.rows]
  have e2 : (q : ℝ) ≤ ε / 2 * n ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (α := ℝ) q)
    have h2 : b₂ * n ≤ n * n := mul_le_mul_of_nonneg_right nb (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (hi.trans h2) (half_pos hε).le
    linarith
  subst hp
  refine ⟨rule_obeys ⟨by simp only [par]; linarith, by simp only [par]; linarith⟩, fun N St u v h many i t it tN => ?_⟩
  have key := fun τ => claims_ge hc hη hη1 (half_pos hε) hA hL big e1 e2 fam h many τ it tN
  constructor
  · intro x
    have := key (.inl x)
    simp only [SlowTests.er, Sum.elim_inl] at this
    unfold dues paid
    refine le_trans (le_of_eq ?_) this
    simp only [par]; ring
  · intro s
    have := key (.inr s)
    simp only [SlowTests.er, Sum.elim_inr] at this
    unfold dues paid
    refine le_trans (le_of_eq ?_) this
    simp only [par]; ring

end TestRule
