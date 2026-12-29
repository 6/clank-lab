import StarEnd
import LeafPairsOrder

/-!
# Section 4 joined to the rule and to the star

The chance tests are a family of slow tests for the rule; in a run their weights are those of `ChanceTestDefs.lean`.
Bad joins and the leaves of `StarFactsDefs.lean` are those of `LemmaTwoOrder.lean` and `LeafPairsOrder.lean`.
-/

namespace StarGame

open Finset
open SmallHeavy (Pos threats numThreats deg mem_threats Ends PlainTurn breakerClaims ends_left)
open StarTwins (rect starAt nbr mem_nbr pairs pairs_take pairs_pos freePairs_card)
open PlainGame (take)
open TestRule
open scoped Classical

set_option linter.unusedSectionVars false

/-! ### The tests -/

/-- The chance test `τ` as a test of the rule: Maker's pairs come from the history, the free pairs are those of the
moment when the weights were taken. -/
noncomputable def chance {V : Type} [Fintype V] {m : ℕ} {b' : ℝ} (q : ℕ) (ν : ℝ) (τ : ChanceTest.Name V m b' × Bool) :
    Hist V → Sym2 V → ℝ := fun H f => ChanceTest.wt q ν τ (H.map Prod.fst) (lastFree H) f

section
variable {V : Type} [Fintype V]

lemma lost_card {F F' : SimpleGraph V} (le : F' ≤ F) : pairs F' + (ChanceTest.lost F F').card = pairs F :=
  pairs_closed le

lemma card_names (m : ℕ) (b' : ℝ) (n1 : 1 ≤ Fintype.card V) [Fintype (ChanceTest.Name V m b' × Bool)] :
    (Fintype.card (ChanceTest.Name V m b' × Bool) : ℝ) ≤ Real.exp (Real.log (4 * m + 4) * Fintype.card V) := by
  convert ChanceTest.card_tests m b' n1

/-- Since the weights were taken Breaker has closed at most `q` pairs. -/
lemma seen_lost {q : ℕ} {c₀ : ℝ} {H : Hist V} {P : Pos V} (s : Seen q c₀ H P) :
    P.free ≤ lastFree H ∧ (ChanceTest.lost (lastFree H) P.free).card ≤ q := by
  cases s with
  | start => exact ⟨le_rfl, by rw [show (⟨⊥, ⊤⟩ : Pos V).free = lastFree [] from rfl, ChanceTest.lost_self]; omega⟩
  | @turn H P₀ _ u v before free many enough maker thr budget =>
    have h1 : P.free ≤ (take P₀ (u, v)).free := by
      intro a b hab
      obtain ⟨x1, x2, -⟩ := RuleR.freeAfter_adj (thr hab)
      change (P₀.free.deleteEdges {s(u, v)}).Adj a b
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      exact ⟨x1, fun e => x2 e⟩
    refine ⟨h1, ?_⟩
    have h2 := lost_card h1
    rw [freePairs_card, freePairs_card] at budget
    change (ChanceTest.lost (take P₀ (u, v)).free P.free).card ≤ q
    omega

end

/-- **The chance tests are such a family.** -/
theorem chance_family {n m q : ℕ} {b' b₂ ν c₀ : ℝ} (n1 : 1 ≤ n) (hb : 0 < b') (ν0 : 0 < ν) (q1 : 1 ≤ q)
    (high : (q : ℝ) ^ 2 ≤ b₂ * n) : Family q c₀ (Real.log (4 * m + 4)) (ChanceTest.slope b' b₂ ν)
      (fun τ : ChanceTest.Name (Fin n) m b' × Bool => chance q ν τ) := by
  refine ⟨?_, fun s H f => ChanceTest.wt_nonneg s f, fun s H f => ChanceTest.wt_le_one s f, ?_⟩
  · have e : (Fintype.card (Fin n) : ℝ) = n := by rw [Fintype.card_fin]
    calc _ ≤ Real.exp (Real.log (4 * m + 4) * (Fintype.card (Fin n) : ℝ)) :=
          card_names m b' (by rw [Fintype.card_fin]; exact n1)
      _ = _ := by rw [e]
  · intro s H P seen u v free f _
    obtain ⟨h1, h2⟩ := seen_lost seen
    have h3 : (take P (u, v)).free ≤ P.free := SimpleGraph.deleteEdges_le _
    refine ChanceTest.wt_slow hb ν0 q1 (by rw [Fintype.card_fin]; exact high) s (.inr ⟨(u, v), rfl⟩) (h3.trans h1) ?_ f
    have h4 := lost_card h3
    have h5 := lost_card h1
    have h6 := lost_card (h3.trans h1)
    have h7 := pairs_take (P := P) (m := (u, v)) free
    have h8 := pairs_pos free
    omega

/-! ### A run as a play of the plain game -/

variable {V S : Type} [Fintype V] [Fintype S] {p : Params V S} {N : ℕ} {St : ℕ → State V S} {u v : ℕ → V}

/-- Maker's pair in turn `t`. -/
def edge (u v : ℕ → V) (t : ℕ) : V × V := (u t, v t)

section run
variable (h : Run p N St u v)
include h

lemma plays (sh : Share p) : ChanceTest.Plays p.q N (fun t => (St t).toPos) (edge u v) := by
  intro t ht
  have hT := h.turn t ht
  have A := hT.answer
  have nf : ¬ (St (t + 1)).free.Adj (u t) (v t) := fun hf => (RuleR.freeAfter_adj (A.le hf)).2.1 (ends_left _ _)
  refine ⟨A.free_uv, A.maker_eq, A.free_le, nf, ?_⟩
  have h1 := hT.pairs_eq sh
  have h2 := lost_card A.free_le
  have h3 := pairs_pos A.free_uv
  have h4 : breakerClaims (St t).toPos (St (t + 1)).toPos (u t) (v t) ⊆
      (ChanceTest.lost (St t).free (St (t + 1)).free).erase s(u t, v t) := fun f hf => by
    simp only [breakerClaims, mem_filter, mem_univ, true_and] at hf
    exact mem_erase.2 ⟨hf.2.2, mem_filter.2 ⟨mem_univ _, hf.1, hf.2.1⟩⟩
  have h5 : s(u t, v t) ∈ ChanceTest.lost (St t).free (St (t + 1)).free :=
    mem_filter.2 ⟨mem_univ _, A.free_uv, nf⟩
  have h6 := card_le_card h4
  rw [card_erase_of_mem h5] at h6
  change (breakerClaims (St t).toPos (St (t + 1)).toPos (u t) (v t)).card ≤ p.q
  omega

lemma hist_eq {t : ℕ} (tN : t ≤ N) : (St t).hist.map Prod.fst = ChanceTest.hist (edge u v) t := by
  induction t with
  | zero => rw [h.start]; rfl
  | succ t ih => rw [(h.turn t tN).hist_eq, ChanceTest.hist, ← ih (by omega)]; rfl

lemma start_bot : (St 0).maker = ⊥ := by rw [h.start]; rfl

lemma nbrs_eq (sh : Share p) {t : ℕ} (tN : t ≤ N) (z : V) :
    ChanceTest.nbrs (ChanceTest.hist (edge u v) t) z = nbr (St t).maker z := by
  rw [ChanceTest.nbrs_hist (plays h sh) (start_bot h) tN]; rfl

lemma first_eq (sh : Share p) {t : ℕ} (tN : t ≤ N) (z : V) (small : deg (St t).toPos z ≤ p.q) :
    ChanceTest.first p.q (ChanceTest.hist (edge u v) t) z = nbr (St t).maker z := by
  rw [ChanceTest.first_hist (plays h sh) (start_bot h) tN small]; rfl

/-- (Sparse) in the form of `Chance.lean`. -/
lemma sparse_eq (sh : Share p) {η ε₁ ε c₀ a : ℝ} (Fm : Frame p.q η ε₁ (ε * (Fintype.card V : ℝ) ^ 2) c₀ a N St u v) :
    Chance.Sparse (ChanceTest.nbrs (ChanceTest.hist (edge u v) N)) (2 / c₀ / p.q)
      (2 * ε * (Fintype.card V : ℝ) ^ 2) := by
  intro X Y
  have h1 := Fm.sparse X Y
  have h2 : ((Chance.edges (ChanceTest.nbrs (ChanceTest.hist (edge u v) N)) X Y : ℕ) : ℝ) =
      (((X ×ˢ Y).filter fun e => (St N).maker.Adj e.1 e.2).card : ℝ) := by
    unfold Chance.edges
    rw [card_filter, sum_product]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, nbrs_eq h sh le_rfl]
    congr 2
    ext y; rw [mem_inter, mem_nbr, mem_filter]; tauto
  rw [h2]
  refine h1.trans (le_of_eq ?_)
  rw [div_div, div_mul_eq_mul_div]
  ring

end run

/-! ### The weights in a run of the full rule -/

section full
variable {n m q : ℕ} {b' ν η ε A L : ℝ}

/-- The rule with all rectangles and the chance tests. -/
noncomputable abbrev theRule (m : ℕ) (b' ν η ε A L : ℝ) (n q : ℕ) :=
  full η ε A L n q (fun τ : ChanceTest.Name (Fin n) m b' × Bool => chance q ν τ)

variable {St : ℕ → State (Fin n) ((Finset (Fin n) × Finset (Fin n)) ⊕ (ChanceTest.Name (Fin n) m b' × Bool))}
  {u v : ℕ → Fin n}

/-- The weights of the rule are `ChanceTest.used`. -/
lemma weight_eq (h : Run (theRule m b' ν η ε A L n q) N St u v) (τ : ChanceTest.Name (Fin n) m b' × Bool) {t : ℕ}
    (tN : t ≤ N) (f : Sym2 (Fin n)) : weight (theRule m b' ν η ε A L n q) (St t).hist (.inr (.inr τ)) f =
      ChanceTest.used q ν (fun t => (St t).toPos) (edge u v) t τ f := by
  have e : weight (theRule m b' ν η ε A L n q) (St t).hist (.inr (.inr τ)) f =
      if f ∈ (lastFree (St t).hist).edgeSet then
        ChanceTest.wt q ν τ (ChanceTest.hist (edge u v) t) (lastFree (St t).hist) f else 0 := by
    rw [← hist_eq h tN]; rfl
  rw [e]
  have z : ∀ F : SimpleGraph (Fin n), (if f ∈ F.edgeSet then
      ChanceTest.wt q ν τ (ChanceTest.hist (edge u v) t) F f else 0) =
        ChanceTest.wt q ν τ (ChanceTest.hist (edge u v) t) F f := fun F => by
    split_ifs with hf
    · rfl
    · refine le_antisymm (ChanceTest.wt_nonneg τ f) (not_lt.1 fun pos => hf ?_)
      rcases ChanceTest.pair_cases τ f with ⟨x, y, rfl, hx, hy⟩ | z
      · rw [ChanceTest.wt_in τ hx hy] at pos
        by_contra nadj
        rw [ite_eq_right (by simpa using nadj)] at pos
        exact lt_irrefl _ pos
      · exact absurd pos (z _ _ _ _).le.not_gt
  rw [z]
  cases t with
  | zero =>
    change _ = ChanceTest.wt q ν τ [] (St 0).free f
    rw [h.start]; rfl
  | succ t => rw [(h.turn t tN).hist_eq]; rfl

/-- **Counting lemma for the chance tests, in the form of `ChanceTest.joins_both`.** -/
lemma chance_pays (h : Run (theRule m b' ν η ε A L n q) N St u v)
    (C : Counted (q := q) η ε (theRule m b' ν η ε A L n q) N St u v) (τ : ChanceTest.Name (Fin n) m b' × Bool) :
    (1 - η) * ∑ t ∈ range N, (cl q St u v t : ℝ) * ChanceTest.used q ν (fun t => (St t).toPos) (edge u v) t τ
      (ChanceTest.pair (edge u v) t) - ε * (n : ℝ) ^ 2 ≤
        ∑ t ∈ range N, ∑ f ∈ claims St u v t, ChanceTest.used q ν (fun t => (St t).toPos) (edge u v) (t + 1) τ f := by
  have h1 := C.test τ 0 N (Nat.zero_le _) le_rfl
  unfold dues paid at h1
  rw [← range_eq_Ico] at h1
  rw [sum_congr rfl fun t ht => by rw [weight_eq h τ (mem_range.1 ht).le],
    sum_congr rfl fun t ht => sum_congr rfl fun f _ => weight_eq h τ (mem_range.1 ht) f] at h1
  change (1 - η) * ∑ t ∈ range N, (cl q St u v t : ℝ) * ChanceTest.used q ν (fun t => (St t).toPos) (edge u v) t τ
      (ChanceTest.pair (edge u v) t) ≤ _ at h1
  linarith

/-- The claims lie on pairs that were free right after Maker's edge. -/
lemma claims_lost {V S : Type} [Fintype V] [Fintype S] {p : Params V S} {St : ℕ → State V S} {u v : ℕ → V}
    (h : Run p N St u v) {t : ℕ} (ht : t < N) : claims St u v t ⊆
      ChanceTest.lost (ChanceTest.mid (fun t => (St t).toPos) (edge u v) t) (St (t + 1)).free := by
  intro f hf
  obtain ⟨h1, h2⟩ := mem_closed.1 hf
  refine mem_filter.2 ⟨mem_univ _, ChanceTest.mem_mid.2 ?_, h2⟩
  have _ := h.turn t ht
  induction f using Sym2.ind with
  | _ a b =>
  obtain ⟨x1, x2, -⟩ := RuleR.freeAfter_adj h1
  refine ⟨x1, fun e => x2 ?_⟩
  exact Sym2.eq_iff.1 e

end full

/-! ### Bad joins and leaves -/

section leaves
variable {m : ℕ} {b' ν : ℝ}

/-- The classes that count: `k ≥ 1`, not empty, not inside `W`. -/
abbrev Main {V : Type} [Fintype V] {m : ℕ} (cut : V → Fin (m + 1)) (W : Finset V) : Type :=
  {k : Fin (m + 1) // k ≠ 0 ∧ (ChanceTest.cls cut k).Nonempty ∧ Disjoint W (ChanceTest.cls cut k)}

/-- The vertex set of such a class. -/
noncomputable def part {V : Type} [Fintype V] {m : ℕ} (cut : V → Fin (m + 1)) (W : Finset V) (k : Main cut W) :
    Finset V := ChanceTest.cls cut k.1

lemma pair_leaf {w : V} {t : ℕ} (e : w = u t ∨ w = v t) :
    ChanceTest.pair (edge u v) t = s(w, leaf u v w t) := by
  unfold ChanceTest.pair edge
  rcases ends_leaf e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, h2]
  · rw [h2, ← h1]; exact Sym2.eq_swap

lemma mem_cls {V : Type} [Fintype V] {m : ℕ} {cut : V → Fin (m + 1)} {k : Fin (m + 1)} {y : V} :
    y ∈ ChanceTest.cls cut k ↔ cut y = k := by simp [ChanceTest.cls]

/-- `X` of section 4 counts at least the classes outside `W`. -/
lemma above_le (h : Run p N St u v) (sh : Share p) (cut : V → Fin (m + 1)) (W : Finset V) {t : ℕ}
    (tN : t ≤ N) (q0 : 0 < p.q) (w z : V) (small : deg (St t).toPos z ≤ p.q) :
    above St (part cut W) t w z ≤
      ChanceTest.X p.q cut (ChanceTest.hist (edge u v) t) (St t).free w z * p.q := by
  have q0' : (p.q : ℝ) ≠ 0 := by exact_mod_cast q0.ne'
  unfold ChanceTest.X
  rw [div_mul_cancel₀ _ q0']
  unfold above Chance.exc
  refine le_trans (le_of_eq (sum_map (univ : Finset (Main cut W)) ⟨Subtype.val, Subtype.val_injective⟩
    (fun k => Chance.exc1 (fun y => nbr (St t).maker y) (Fr St t w) (ChanceTest.cls cut k) z)).symm) ?_
  refine (sum_le_sum_of_subset_of_nonneg (t := univ.erase 0) (fun k hk => ?_)
    fun k _ _ => le_max_left _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
  · obtain ⟨k', -, rfl⟩ := mem_map.1 hk
    exact mem_erase.2 ⟨k'.2.1, mem_univ _⟩
  · unfold Chance.exc1
    rw [first_eq h sh tN z small]
    rfl

/-- The bad joins of `w ∈ W` are among those of section 4. -/
lemma bad_sub (h : Run p N St u v) (sh : Share p) (name : ChanceTest.Name (V) m b') (q0 : 0 < p.q)
    (deg_le : ∀ t ≤ N, ∀ x, deg (St t).toPos x ≤ p.q) {w : V} (hw : w ∈ name.1.1) :
    badJoins St u v N (part name.1.2 name.1.1) p.q ν w ⊆
      (ChanceTest.bad p.q ν (fun t => (St t).toPos) (edge u v) N name).filter
        fun t => w ∈ ChanceTest.pair (edge u v) t := by
  intro t ht
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  obtain ⟨h3, k, hk⟩ := mem_filter.1 h1
  obtain ⟨tN, e⟩ := mem_joins.1 h3
  have out : leaf u v w t ∉ name.1.1 := fun a => disjoint_left.1 k.2.2.2 a hk
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  refine mem_filter.2 ⟨?_, by rw [pair_leaf e]; exact Sym2.mem_mk_left _ _⟩
  unfold ChanceTest.bad
  rcases h2 with h2 | h2
  · refine mem_union_left _ (mem_filter.2 ⟨mem_range.2 tN, w, _, pair_leaf e, hw, out, ?_⟩)
    have := h2.trans_le (above_le h sh name.1.2 name.1.1 tN.le q0 w _ (deg_le t tN.le _))
    exact (lt_of_mul_lt_mul_right this q0'.le).le
  · refine mem_union_right _ (mem_filter.2 ⟨mem_range.2 tN, w, _, pair_leaf e, hw, out, ?_⟩)
    have := h2.trans_le (above_le h sh name.1.2 name.1.1 tN.le q0 _ w (deg_le t tN.le _))
    exact (lt_of_mul_lt_mul_right this q0'.le).le

/-- `asym` from the leaves as `LeafPairs.lean` lists them. -/
lemma asym_le (cut : V → Fin (m + 1)) (W : Finset V) (w : V) {K : ℝ}
    (all : ∀ (l : ℕ) (z : Fin l → V) (t : Fin l → ℕ),
      ChanceTest.Leaves (fun t => (St t).toPos) (edge u v) N cut w z t →
        ∑ j, ∑ i ∈ univ.filter (fun i => j ≤ i),
          max 0 (ChanceTest.opn (fun t => (St t).toPos) cut (t i) (z i) (cut (z j)) -
            ChanceTest.opn (fun t => (St t).toPos) cut (t j) (z j) (cut (z i))) ≤ K) :
    asym St u v N (part cut W) w ≤ K := by
  set e : Fin (kept u v N (part cut W) w).card ≃o kept u v N (part cut W) w :=
    (kept u v N (part cut W) w).orderIsoOfFin rfl
  have cl : ∀ i : kept u v N (part cut W) w, cut (leaf u v w i) = (classOf i).1 := fun i => mem_cls.1 (classOf_mem i)
  refine le_trans (le_of_eq ?_) (all _ (fun i => leaf u v w (e i)) (fun i => (e i).1)
    ⟨fun i j ij => e.strictMono ij, fun i => kept_lt (e i),
      fun i => pair_leaf (mem_joins.1 (kept_joins (e i))).2, fun i => by rw [cl]; exact (classOf (e i)).2.1⟩)
  unfold asym
  rw [← e.toEquiv.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  rw [← e.toEquiv.sum_comp, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  change (if e j ≤ e i then _ else _) = _
  simp only [e.le_iff_le, cl]
  rfl

end leaves

end StarGame
