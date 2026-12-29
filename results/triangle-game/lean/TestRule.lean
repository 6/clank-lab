import StarHot
import SlowLarge
import TestRuleDefs

/-!
# The rule of `TestRuleDefs.lean`: one turn, runs, and Theorem 1 for runs
-/

namespace TestRule

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open RuleR (Answer freeAfter freeAfter_adj oth ends_oth)
open StarTwins (Board Direct pairs pairs_mono pairs_delete pairs_pos pairs_eq_zero pairs_after)
open scoped Classical

set_option linter.unusedSectionVars false

variable {V S : Type*} [Fintype V] [Fintype S] {p : Params V S}

/-! ### Closed pairs -/

lemma mem_closed {G G' : SimpleGraph V} {f : Sym2 V} : f ∈ closed G G' ↔ f ∈ G.edgeSet ∧ f ∉ G'.edgeSet := by
  simp [closed]

lemma pairs_closed {G G' : SimpleGraph V} (h : G' ≤ G) : pairs G' + (closed G G').card = pairs G := by
  unfold pairs
  rw [← card_union_of_disjoint]
  · congr 1; ext f
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_closed]
    have := @SimpleGraph.edgeSet_mono _ _ _ h f
    tauto
  · exact disjoint_left.2 fun f h1 h2 => (mem_closed.1 h2).2 (by simpa using h1)

lemma closed_trans {G G' G'' : SimpleGraph V} (h1 : G' ≤ G) (h2 : G'' ≤ G') :
    closed G G'' = closed G G' ∪ closed G' G'' ∧ Disjoint (closed G G') (closed G' G'') := by
  have a := @SimpleGraph.edgeSet_mono _ _ _ h1
  have b := @SimpleGraph.edgeSet_mono _ _ _ h2
  refine ⟨?_, disjoint_left.2 fun f h1 h2 => (mem_closed.1 h1).2 (mem_closed.1 h2).1⟩
  ext f
  simp only [mem_union, mem_closed]
  have := @a f; have := @b f
  tauto

lemma edgeSet_closed {G G' : SimpleGraph V} (h : G' ≤ G) : G.edgeSet \ ↑(closed G G') = G'.edgeSet := by
  have a := @SimpleGraph.edgeSet_mono _ _ _ h
  ext f
  simp only [Set.mem_sdiff, mem_coe, mem_closed]
  have := @a f
  tauto

lemma ncard_edgeSet (G : SimpleGraph V) : G.edgeSet.ncard = pairs G := by
  unfold pairs
  rw [← Set.ncard_coe_finset]
  congr 1; ext f; simp

/-! ### Best claims -/

namespace Best

variable {w κ : V ⊕ S → ℝ} {g : V ⊕ S → Sym2 V → ℝ} {c : ℕ} {G G' : SimpleGraph V} {P P' : V ⊕ S → ℝ}

lemma free_le (h : Best w κ g c G P G' P') : G' ≤ G := by
  induction h with
  | done | skip => exact le_rfl
  | step f _ _ _ ih => exact ih.trans (SimpleGraph.deleteEdges_le _)

lemma pairs_del {f : Sym2 V} (hf : f ∈ G.edgeSet) : pairs (G.deleteEdges {f}) + 1 = pairs G := by
  induction f using Sym2.ind with
  | _ x y =>
  have := pairs_delete G x y
  rwa [ite_eq_left ((SimpleGraph.mem_edgeSet _).1 hf)] at this

lemma pairs_eq (h : Best w κ g c G P G' P') : pairs G' = pairs G - c := by
  induction h with
  | done => rfl
  | skip c G P h => rw [pairs_eq_zero h]; omega
  | step f hf _ _ ih => have := pairs_del hf; omega

/-- The numbers fall by the weights of the claims. -/
lemma num_eq (h : Best w κ g c G P G' P') : P' = fun τ => P τ - ∑ f ∈ closed G G', g τ f := by
  induction h with
  | done | skip =>
    funext τ
    rw [show ∀ G : SimpleGraph V, closed G G = ∅ from fun G => by ext; simp [mem_closed]]; simp
  | @step c G G' P P' f hf _ hr ih =>
    rw [ih]
    funext τ
    obtain ⟨a, b⟩ := closed_trans (SimpleGraph.deleteEdges_le (G := G) {f}) hr.free_le
    have e : closed G (G.deleteEdges {f}) = {f} := by
      ext x; rw [mem_closed, SimpleGraph.edgeSet_deleteEdges, mem_singleton]
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h => by tauto, fun h => by subst h; tauto⟩
    rw [a, sum_union b, e, sum_singleton]; ring

lemma closings (h : Best w κ g c G P G' P') (hc : c ≤ pairs G) :
    SlowTests.Closings w κ g c G.edgeSet P G'.edgeSet P' := by
  induction h with
  | done => exact .done _ _
  | skip c G P h =>
    rw [pairs_eq_zero h] at hc
    obtain rfl : c = 0 := by omega
    exact .done _ _
  | step f hf hmax _ ih =>
    have := ih (by have := pairs_del hf; omega)
    rw [SimpleGraph.edgeSet_deleteEdges] at this
    exact .best f hf hmax this

lemma exist (w κ : V ⊕ S → ℝ) (g : V ⊕ S → Sym2 V → ℝ) (c : ℕ) (G : SimpleGraph V) (P : V ⊕ S → ℝ) :
    ∃ G' P', Best w κ g c G P G' P' := by
  induction c generalizing G P with
  | zero => exact ⟨G, P, .done G P⟩
  | succ c ih =>
    by_cases h : ∃ x y, G.Adj x y
    · obtain ⟨x, y, h0⟩ := h
      obtain ⟨f, h1, h2⟩ := Set.exists_max_image G.edgeSet (SlowTests.val w κ g P) (Set.toFinite _) ⟨s(x, y), h0⟩
      obtain ⟨G', P', h3⟩ := ih (G.deleteEdges {f}) fun τ => P τ - g τ f
      exact ⟨G', P', .step f h1 h2 h3⟩
    · push Not at h
      exact ⟨G, P, .skip _ G P h⟩

end Best

/-! ### One turn -/

theorem exists_turn (p : Params V S) (S₀ : State V S) {u v : V} (huv : S₀.free.Adj u v)
    (hT : numThreats S₀.toPos u v ≤ p.q) : ∃ S₁, Turn p S₀ S₁ u v := by
  obtain ⟨k₁, B₁, h1⟩ := Direct.exist (S₀.maker ⊔ SimpleGraph.edge u v) u ⌊p.θ * left p.q S₀.toPos u v / 2⌋₊
    ⟨freeAfter S₀.toPos u v, fun _ => 0⟩
  obtain ⟨k₂, B₂, h2⟩ := Direct.exist (S₀.maker ⊔ SimpleGraph.edge u v) v ⌊p.θ * left p.q S₀.toPos u v / 2⌋₊ B₁
  obtain ⟨G', P', h3⟩ := Best.exist (fade p S₀.w) p.κ (weight p (grow S₀.hist S₀.toPos u v))
    (left p.q S₀.toPos u v - k₁ - k₂) B₂.free
    (fun τ => S₀.num τ + (1 - p.η) * left p.q S₀.toPos u v * weight p S₀.hist τ s(u, v) -
        ∑ f ∈ closed (freeAfter S₀.toPos u v) B₂.free, weight p (grow S₀.hist S₀.toPos u v) τ f)
  exact ⟨⟨⟨_, G'⟩, _, _, fun τ => max 0 (P' τ)⟩, huv, hT, rfl, rfl, rfl, k₁, k₂, B₁, B₂, P', h1, h2, h3, rfl⟩

/-- `freeAfter` closes Maker's pair and `T` more. -/
lemma pairs_freeAfter {P : Pos V} {u v : V} (huv : P.free.Adj u v) :
    pairs (freeAfter P u v) + numThreats P u v + 1 = pairs P.free := by
  obtain ⟨K, hK⟩ : ∃ K : SimpleGraph V, K = ⊤ := ⟨_, rfl⟩
  have h := pairs_after P huv K
  have e : ∀ a b, ((threats P a b).filter fun w => K.Adj a w) = threats P a b := fun a b =>
    filter_true_of_mem fun w hw => by rw [hK]; exact (mem_threats.1 hw).2.ne
  rw [e, e, ite_eq_left (by rw [hK]; exact huv.ne), hK, inf_top_eq, inf_top_eq] at h
  unfold numThreats
  omega

/-- What is asked of `θ`. -/
structure Share (p : Params V S) : Prop where
  θ0 : 0 ≤ p.θ
  θ1 : p.θ ≤ 1

lemma direct_le (hp : Share p) (c : ℕ) : 2 * (⌊p.θ * c / 2⌋₊ : ℝ) ≤ p.θ * c := by
  have := Nat.floor_le (show 0 ≤ p.θ * c / 2 by have := hp.θ0; positivity)
  linarith

lemma direct_le' (hp : Share p) (c : ℕ) : 2 * ⌊p.θ * c / 2⌋₊ ≤ c := by
  have h1 := direct_le hp c
  have h2 : p.θ * c ≤ c := mul_le_of_le_one_left (Nat.cast_nonneg c) hp.θ1
  exact_mod_cast h1.trans h2

namespace Turn

variable {S₀ S₁ : State V S} {u v : V}

lemma answer (h : Turn p S₀ S₁ u v) : Answer S₀.toPos S₁.toPos u v := by
  obtain ⟨k₁, k₂, B₁, B₂, Pb, h1, h2, h3, -⟩ := h.claims
  exact ⟨h.free_uv, h.maker_eq, h3.free_le.trans (h2.free_le.trans h1.free_le)⟩

lemma claims_eq (h : Turn p S₀ S₁ u v) (hp : Share p) :
    pairs S₁.free = pairs (freeAfter S₀.toPos u v) - left p.q S₀.toPos u v := by
  obtain ⟨k₁, k₂, B₁, B₂, Pb, h1, h2, h3, -⟩ := h.claims
  have e1 := h1.pairs_eq
  have e2 := h2.pairs_eq
  have e3 := h3.pairs_eq
  have e4 := h1.le
  have e5 := h2.le
  have e6 := direct_le' hp (left p.q S₀.toPos u v)
  simp only at e1
  omega

/-- A turn closes `q + 1` pairs, or all. -/
lemma pairs_eq (h : Turn p S₀ S₁ u v) (hp : Share p) : pairs S₁.free = pairs S₀.free - (p.q + 1) := by
  have h1 := h.claims_eq hp
  have h2 := pairs_freeAfter h.free_uv
  have h3 := h.enough
  unfold left at h1
  omega

/-- A turn after which some pair is free made all its claims. -/
lemma full (h : Turn p S₀ S₁ u v) (hp : Share p) (hf : 0 < pairs S₁.free) :
    left p.q S₀.toPos u v ≤ pairs (freeAfter S₀.toPos u v) := by
  have := h.claims_eq hp; omega

lemma edgeSet_take (h : Turn p S₀ S₁ u v) : (take S₀.toPos (u, v)).free.edgeSet = S₀.free.edgeSet \ {s(u, v)} := by
  have := h.free_uv
  exact SimpleGraph.edgeSet_deleteEdges _

lemma freeAfter_le (h : Turn p S₀ S₁ u v) : freeAfter S₀.toPos u v ≤ (take S₀.toPos (u, v)).free := by
  have := h.free_uv
  intro x y hxy
  have h1 := freeAfter_adj hxy
  simp only [take, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨h1.1, fun he => h1.2.1 ?_⟩
  rcases Sym2.eq_iff.1 he with a | a
  · exact .inl a
  · exact .inr a

/-- A full turn of the rule is a turn of `SlowTests`. -/
theorem slow (h : Turn p S₀ S₁ u v) (hp : Share p) (hθ : ∀ s H f, 0 ≤ p.test s H f)
    (hfull : left p.q S₀.toPos u v ≤ pairs (freeAfter S₀.toPos u v))
    (hs : ∀ τ, ∀ f ∈ S₀.free.edgeSet, weight p S₁.hist τ f ≤ weight p S₀.hist τ f + p.ℓ τ) :
    ∃ Pa Pb, SlowTests.Turn p.κ p.ℓ p.q p.η p.θ S₀.w S₁.w (weight p S₀.hist) (weight p S₁.hist) S₀.num Pa Pb
        S₁.num S₀.free.edgeSet S₁.free.edgeSet s(u, v) (left p.q S₀.toPos u v : ℕ) ∧
      ∀ τ, Pa τ - Pb τ = ∑ f ∈ closed (freeAfter S₀.toPos u v) S₁.free, weight p S₁.hist τ f := by
  obtain ⟨k₁, k₂, B₁, B₂, Pb, h1, h2, h3, h4⟩ := h.claims
  have w0 : ∀ τ f, 0 ≤ weight p S₁.hist τ f := by
    rintro (v | s) f <;> simp only [weight, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp [hθ]
  have e1 := h1.pairs_eq
  have e2 := h2.pairs_eq
  have e4 := h1.le
  have e5 := h2.le
  have e6 := direct_le' hp (left p.q S₀.toPos u v)
  have e7 := direct_le hp (left p.q S₀.toPos u v)
  simp only at e1
  have le2 := h2.free_le.trans h1.free_le
  simp only at le2
  have hcl := h3.closings (by omega)
  set c := left p.q S₀.toPos u v with hc
  refine ⟨fun τ => S₀.num τ + (1 - p.η) * c * weight p S₀.hist τ s(u, v), Pb, ⟨h.free_uv, ?_, rfl, hs, ?_,
    ⟨c - k₁ - k₂, ?_, ?_, ?_⟩, h4⟩, fun τ => ?_⟩
  · exact_mod_cast Nat.sub_le _ _
  · exact h.w_eq
  · rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    have : (k₁ : ℝ) + k₂ ≤ 2 * (⌊p.θ * c / 2⌋₊ : ℝ) := by exact_mod_cast (by omega)
    push_cast; linarith
  · exact_mod_cast (by omega : c - k₁ - k₂ ≤ c)
  · rw [← h.edgeSet_take]
    refine SlowTests.closings_after (fun _ _ => 0) (fun _ _ => le_rfl)
      (closed (take S₀.toPos (u, v)).free (freeAfter S₀.toPos u v)) _ _ ?_
    rw [edgeSet_closed h.freeAfter_le]
    simp only [sum_const_zero, sub_zero]
    refine SlowTests.closings_after (weight p S₁.hist) w0 (closed (freeAfter S₀.toPos u v) B₂.free) _ _ ?_
    rw [edgeSet_closed le2]
    exact hcl
  · obtain ⟨a, b⟩ := closed_trans le2 h3.free_le
    rw [h3.num_eq, a, sum_union b]; ring

end Turn

/-! ### Runs -/

namespace Run

variable {N : ℕ} {St : ℕ → State V S} {u v : ℕ → V}

lemma prefix_run (h : Run p N St u v) {s : ℕ} (hs : s ≤ N) : Run p s St u v :=
  ⟨h.start, fun t ht => h.turn t (by omega)⟩

/-- All turns but the last leave some pair free. -/
lemma full (h : Run p N St u v) (hp : Share p) {t : ℕ} (ht : t + 1 < N) :
    left p.q (St t).toPos (u t) (v t) ≤ pairs (freeAfter (St t).toPos (u t) (v t)) :=
  (h.turn t (by omega)).full hp (pairs_pos (h.turn (t + 1) ht).free_uv)

lemma pairs_eq (h : Run p N St u v) (hp : Share p) {t : ℕ} (ht : t ≤ N) :
    pairs (St t).free = pairs (⊤ : SimpleGraph V) - t * (p.q + 1) := by
  induction t with
  | zero => rw [h.start]; simp [begin]
  | succ t ih => rw [(h.turn t ht).pairs_eq hp, ih (by omega), Nat.sub_sub, Nat.succ_mul]

lemma pairs_top : pairs (⊤ : SimpleGraph V) ≤ Fintype.card V ^ 2 := by
  have h := StarTwins.pairs_rect_le (univ : Finset V) univ
  rw [card_univ, ← sq] at h
  refine (pairs_mono fun a b hab => ?_).trans h
  exact ⟨hab, .inl ⟨mem_univ _, mem_univ _⟩⟩

/-- A run has at most about `n² / q` turns. -/
lemma turns_lt (h : Run p (N + 1) St u v) (hp : Share p) : N * (p.q + 1) < Fintype.card V ^ 2 := by
  have h1 := pairs_pos (h.turn N (by omega)).free_uv
  rw [h.pairs_eq hp (by omega)] at h1
  have := pairs_top (V := V)
  omega

/-- The histories of a run with `c ≥ c₀ q` are among those on which the tests are slow. -/
lemma seen (h : Run p N St u v) (hp : Share p) {c₀ : ℝ} {t : ℕ} (ht : t ≤ N)
    (hc : ∀ j < t, c₀ * p.q ≤ cl p.q St u v j) : Seen p.q c₀ (St t).hist (St t).toPos := by
  induction t with
  | zero => rw [h.start]; exact .start
  | succ t ih =>
    have hT := h.turn t ht
    rw [hT.hist_eq]
    refine .turn (u t) (v t) (ih (by omega) fun j hj => hc j (by omega)) hT.free_uv (hc t (by omega)) hT.enough
      hT.maker_eq hT.answer.le ?_
    have e : ∀ Q : Pos V, (freePairs Q).card = pairs Q.free := fun Q => by unfold freePairs pairs; congr!
    rw [e, e, hT.pairs_eq hp]
    have := Best.pairs_del (G := (St t).free) (f := s(u t, v t)) hT.free_uv
    change _ = pairs ((St t).free.deleteEdges {s(u t, v t)}) - _
    omega

/-- The free pairs when the weights were taken include those before Maker's next pair. -/
lemma free_le_last (h : Run p N St u v) {t : ℕ} (ht : t ≤ N) : (St t).free ≤ lastFree (St t).hist := by
  rcases t with _ | t
  · rw [h.start]; exact le_top
  · have hT := h.turn t ht
    rw [hT.hist_eq]
    exact hT.answer.le.trans hT.freeAfter_le

/-- The weights rise by at most `ℓ` in a turn. -/
lemma slow (h : Run p N St u v) (hp : Share p) {c₀ L : ℝ} (hS : ∀ s, Slow p.q c₀ L (p.test s))
    (h0 : ∀ v, 0 ≤ p.ℓ (.inl v)) (hℓ : ∀ s, p.ℓ (.inr s) = L / p.q) (hL : 0 ≤ L)
    (h1 : ∀ s H f, 0 ≤ p.test s H f) {t : ℕ} (ht : t < N) (hc : ∀ j < t, c₀ * p.q ≤ cl p.q St u v j) (τ : V ⊕ S) :
    ∀ f ∈ (St t).free.edgeSet, weight p (St (t + 1)).hist τ f ≤ weight p (St t).hist τ f + p.ℓ τ := by
  intro f hf
  have hT := h.turn t ht
  rcases τ with v | s
  · simp only [weight, Sum.elim_inl]; linarith [h0 v]
  · simp only [weight, Sum.elim_inr, hℓ]
    rw [ite_eq_left (SimpleGraph.edgeSet_mono (h.free_le_last ht.le) hf)]
    have hL' : 0 ≤ L / p.q := by positivity
    split_ifs with h2
    · rw [hT.hist_eq] at h2 ⊢
      exact hS s _ _ (h.seen hp ht.le hc) _ _ hT.free_uv f h2
    · linarith [h1 s (St t).hist f]

end Run

/-! ### Theorem 1 -/

variable {n : ℕ} {T : Type*} [Fintype T]

/-- The rule for `n` vertices: `θ = η / 2`, and the exponents, rises and start weights of `SlowLarge.lean`. -/
noncomputable def par (η ε A L : ℝ) (n q : ℕ) (test : T → Hist (Fin n) → Sym2 (Fin n) → ℝ) : Params (Fin n) T :=
  ⟨q, η, η / 2, test, SlowTests.ex ε A n q, SlowTests.sl L n q, SlowTests.w₀ A n⟩

/-- What is asked of a family of tests: at most `e^(A n)`, weights in `[0, 1]`, and slow. -/
structure Family (q : ℕ) (c₀ A L : ℝ) (test : T → Hist (Fin n) → Sym2 (Fin n) → ℝ) : Prop where
  card : (Fintype.card T : ℝ) ≤ Real.exp (A * n)
  nonneg : ∀ s H f, 0 ≤ test s H f
  le_one : ∀ s H f, test s H f ≤ 1
  slow : ∀ s, Slow q c₀ L (test s)

/-- **Counting lemma for the rule in the plain game.** For every run in which all turns have
`c ≥ c₀ q`, every row or test and every interval `i, …, t - 1` of turns: the claims weigh at least
`(1 - η) Σ c · g(e)`, up to twice the error `er`. In turn `j` the weight of Maker's pair is that taken last before
it, right after his pair of turn `j - 1`; the weight of a claim is that taken right after his pair of turn `j`.
All turns count, also a last one in which fewer than `c` pairs were left. -/
theorem claims_ge {b₁ b₂ c₀ η ε A L : ℝ} {q : ℕ} (hc : 0 < c₀) (hη : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 < ε) (hA : 0 < A) (hL : 0 ≤ L) (big : SlowTests.Large b₁ b₂ c₀ η ε A L n q) (big' : 1 ≤ ε * q)
    (big'' : (q : ℝ) ≤ ε * n ^ 2)
    {test : T → Hist (Fin n) → Sym2 (Fin n) → ℝ} (fam : Family q c₀ A L test) {N : ℕ}
    {St : ℕ → State (Fin n) T} {u v : ℕ → Fin n} (h : Run (par η ε A L n q test) N St u v)
    (many : ∀ t < N, c₀ * q ≤ cl q St u v t) (τ : Fin n ⊕ T) {i t : ℕ} (it : i ≤ t) (tN : t ≤ N) :
    (1 - η) * ∑ j ∈ Ico i t, (cl q St u v j : ℝ) * weight (par η ε A L n q test) (St j).hist τ s(u j, v j) -
        2 * SlowTests.er ε n q τ ≤
      ∑ j ∈ Ico i t, ∑ f ∈ claims St u v j, weight (par η ε A L n q test) (St (j + 1)).hist τ f := by
  set p := par η ε A L n q test with hp
  have sh : Share p := ⟨by simp only [hp, par]; linarith, by simp only [hp, par]; linarith⟩
  have w0 : ∀ H τ f, 0 ≤ weight p H τ f := by
    rintro H (v | s) f <;> simp only [weight, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      simp [hp, par, fam.nonneg]
  have w1 : ∀ H τ f, weight p H τ f ≤ 1 := by
    rintro H (v | s) f <;> simp only [weight, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      simp [hp, par, fam.le_one]
  have er0 : 0 ≤ SlowTests.er (S := T) ε n q τ := by
    rcases τ with v | s <;> simp only [SlowTests.er, Sum.elim_inl, Sum.elim_inr] <;> positivity
  -- the first `M` turns are full
  have key : ∀ M, M ≤ N → (∀ j < M, left q (St j).toPos (u j) (v j) ≤
      pairs (freeAfter (St j).toPos (u j) (v j))) → M * q ≤ n ^ 2 → ∀ t, i ≤ t → t ≤ M →
      (1 - η) * ∑ j ∈ Ico i t, (cl q St u v j : ℝ) * weight p (St j).hist τ s(u j, v j) - SlowTests.er ε n q τ ≤
      ∑ j ∈ Ico i t, ∑ f ∈ claims St u v j, weight p (St (j + 1)).hist τ f := by
    intro M MN hfull turns t it tM
    have H : ∀ j, ∃ Pa Pb, j < M → SlowTests.Turn p.κ p.ℓ p.q p.η p.θ (St j).w (St (j + 1)).w
        (weight p (St j).hist) (weight p (St (j + 1)).hist) (St j).num Pa Pb (St (j + 1)).num (St j).free.edgeSet
        (St (j + 1)).free.edgeSet s(u j, v j) (left p.q (St j).toPos (u j) (v j) : ℕ) ∧
        ∀ τ, Pa τ - Pb τ = ∑ f ∈ claims St u v j, weight p (St (j + 1)).hist τ f := by
      intro j
      by_cases hj : j < M
      · obtain ⟨Pa, Pb, a⟩ := (h.turn j (by omega)).slow sh fam.nonneg (hfull j hj)
          (h.slow sh (c₀ := c₀) (L := L) fam.slow (fun _ => le_rfl) (fun _ => rfl) hL fam.nonneg (by omega)
            fun r hr => many r (by omega))
        exact ⟨Pa, Pb, fun _ => a⟩
      · exact ⟨0, 0, fun a => absurd a hj⟩
    choose Pa Pb HP using H
    refine SlowTests.theorem_one (c := cl q St u v) (N := M) (W := fun j => (St j).w)
      (G := fun j => weight p (St j).hist) (P := fun j => (St j).num) (Pa := Pa) (Pb := Pb)
      (F := fun j => (St j).free.edgeSet) (e := fun j => s(u j, v j)) (D := claims St u v)
      hc hη hη1 hε hA hL big fam.card turns ⟨?_, fun j hj => (HP j hj).1⟩ ?_ (fun j => w0 _) (fun j => w1 _)
      (fun j hj => many j (by omega)) (fun j hj => (HP j hj).2) τ it tM
    · simp only [h.start]; rfl
    · simp only [h.start]; rfl
  rcases N with _ | N
  · obtain rfl : t = 0 := by omega
    obtain rfl : i = 0 := by omega
    simpa using er0
  have turns := h.turns_lt sh
  rw [Fintype.card_fin] at turns
  have key := key N (by omega) (fun j hj => h.full sh (by omega)) (by
    have : N * (p.q + 1) = N * q + N := by rw [show p.q = q from rfl]; ring
    omega)
  rcases Nat.lt_or_ge N t with ht | ht
  · obtain rfl : t = N + 1 := by omega
    rcases Nat.lt_or_ge N i with hi | hi
    · obtain rfl : i = N + 1 := by omega
      simpa using er0
    -- the last turn may be short, and costs at most `q`
    have k := key N hi le_rfl
    rw [sum_Ico_succ_top hi, sum_Ico_succ_top hi]
    have a1 : (cl q St u v N : ℝ) ≤ q := by exact_mod_cast Nat.sub_le _ _
    have a2 : (cl q St u v N : ℝ) * weight p (St N).hist τ s(u N, v N) ≤ q := by
      have := mul_le_mul a1 (w1 (St N).hist τ s(u N, v N)) (w0 _ _ _) (Nat.cast_nonneg _)
      linarith
    have a0 : 0 ≤ (cl q St u v N : ℝ) * weight p (St N).hist τ s(u N, v N) :=
      mul_nonneg (Nat.cast_nonneg _) (w0 _ _ _)
    have a3 : 0 ≤ ∑ f ∈ claims St u v N, weight p (St (N + 1)).hist τ f := sum_nonneg fun f _ => w0 _ _ _
    have a4 : (q : ℝ) ≤ SlowTests.er (S := T) ε n q τ := by
      rcases τ with v | s <;> simp only [SlowTests.er, Sum.elim_inl, Sum.elim_inr]
      · have := mul_le_mul_of_nonneg_right big' (Nat.cast_nonneg (α := ℝ) q)
        linarith
      · exact big''
    have a5 := mul_nonneg hη.le a0
    linarith
  · linarith [key t it ht]

end TestRule
