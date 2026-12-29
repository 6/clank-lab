import StarHot

/-!
# Theorem SW2 and the plain game

First the rule as a strategy, then the choice of the constants, then the theorem for large `n`.
-/

namespace StarTwins

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open RuleR (Answer freeAfter freeAfter_adj oth ends_oth)
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {p : Params} {κ : ℝ}

/-! ### The rule as a strategy -/

lemma freePairs_card (P : Pos V) : (freePairs P).card = pairs P.free := by
  unfold freePairs pairs; congr!

lemma pairs_take {P : Pos V} {m : V × V} (h : P.free.Adj m.1 m.2) :
    pairs (take P m).free = pairs P.free - 1 := by
  have := pairs_delete P.free m.1 m.2
  rw [ite_eq_left h] at this
  change pairs (P.free.deleteEdges {s(m.1, m.2)}) = _
  omega

lemma exists_next (hp : Fits p κ) (S : State V) (m : V × V) : ∃ S', Next p S m S' := by
  by_cases H : S.free.Adj m.1 m.2 ∧ numThreats S.toPos m.1 m.2 ≤ p.q
  · obtain ⟨S', h⟩ := exists_turn p S H.1 H.2
    refine ⟨S', h.maker_eq, fun x y hxy => ?_, ?_, fun _ _ => h⟩
    · have h1 := freeAfter_adj (h.answer.le hxy)
      simp only [take, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨h1.1, fun he => h1.2.1 ?_⟩
      rcases Sym2.eq_iff.1 he with a | a
      · exact .inl a
      · exact .inr a
    · rw [freePairs_card, freePairs_card, pairs_take H.1, h.pairs_eq hp]
      omega
  · obtain ⟨B, hB⟩ := Greedy.exist p p.q ⟨(take S.toPos m).free, S.queue⟩
    refine ⟨⟨⟨(take S.toPos m).maker, B.free⟩, B.queue⟩, rfl, hB.free_le, ?_, fun a b => absurd ⟨a, b⟩ H⟩
    rw [freePairs_card, freePairs_card]
    exact hB.pairs_eq

lemma track_next (hp : Fits p κ) (m : V × V) (h : List (V × V)) : Next p (track p h) m (track p (m :: h)) := by
  have H := exists_next hp (track p h) m
  rw [track, dite_eq_left H]
  exact H.choose_spec

/-- The strategy leads to the tracked positions. -/
theorem after_rule (hp : Fits p κ) (h : List (V × V)) : after (rule p) h = (track p h).toPos := by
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

/-- The strategy obeys the rules of the plain game, in every position. -/
theorem rule_obeys (hp : Fits p κ) : Obeys p.q (rule (V := V) p) := by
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

namespace Run

variable {N : ℕ} {S : ℕ → State V} {u v : ℕ → V}

lemma snoc (h : Run p N S u v) {S' : State V} {x y : V} (hT : Turn p (S N) S' x y) :
    ∃ S₁ u₁ v₁, Run p (N + 1) S₁ u₁ v₁ ∧ (∀ t ≤ N, S₁ t = S t) ∧ (∀ t < N, u₁ t = u t ∧ v₁ t = v t) ∧
      S₁ (N + 1) = S' ∧ u₁ N = x ∧ v₁ N = y := by
  refine ⟨fun t => if t = N + 1 then S' else S t, fun t => if t = N then x else u t,
    fun t => if t = N then y else v t, ⟨?_, ?_⟩, ?_, ?_, by simp, by simp, by simp⟩
  · simpa using h.start
  · intro t ht
    by_cases htN : t = N
    · subst htN; simpa using hT
    · have h1 : t ≠ N + 1 := by omega
      have h2 : t + 1 ≠ N + 1 := by omega
      simpa only [htN, h1, h2, ite_false] using h.turn t (by omega)
  · intro t ht
    have h1 : t ≠ N + 1 := by omega
    simp [h1]
  · intro t ht
    have h1 : t ≠ N := by omega
    simp [h1]

lemma threatFree (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) : ThreatFree (S t).toPos := by
  induction t with
  | zero => intro x w y hx; rw [h.start] at hx; exact absurd hx (by simp)
  | succ t ih => exact (h.turn t ht).answer.threatFree (ih (by omega))

lemma noTriangle (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) : NoTriangle (S t).toPos := by
  induction t with
  | zero => intro x w y hx; rw [h.start] at hx; exact absurd hx (by simp)
  | succ t ih =>
    have hT := (h.turn t ht).answer
    have hP : PlainTurn (breakerClaims (S t).toPos (S (t + 1)).toPos (u t) (v t)).card (S t).toPos
        (S (t + 1)).toPos (u t) (v t) := ⟨hT.free_uv, hT.maker_eq, hT.free_le,
      fun hf => (freeAfter_adj (hT.le hf)).2.1 (ends_left _ _), le_rfl⟩
    exact hP.noTriangle (h.threatFree (by omega)) (ih (by omega))

/-- `Tame` for a run. -/
def RTame (S : ℕ → State V) (u v : ℕ → V) (L K κ B D : ℝ) (p : Params) (s : ℕ) : Prop :=
  ∀ x, K ≤ (partners (S s).toPos x L).card →
    (((partners (S s).toPos x L ×ˢ univ).filter fun e => (S s).maker.Adj e.1 e.2 ∧
        (S s).free.Adj x e.2 ∧ B < Bz p S u v s x e.2).card : ℝ) ≤
      κ * ((partners (S s).toPos x L ×ˢ univ).filter fun e => (S s).maker.Adj e.1 e.2 ∧
        (S s).free.Adj x e.2).card ∧
    (((partners (S s).toPos x L).filter fun w => D < outer (S s).toPos x w).card : ℝ) ≤
      κ * (partners (S s).toPos x L).card

end Run

/-- As long as there is room, the play against the strategy is a run of rule R+D. -/
theorem follows [Nonempty V] (hp : Fits p κ) {L K κ' B D : ℝ}
    (room : ∀ (N : ℕ) (S : ℕ → State V) (u v : ℕ → V), Run p N S u v →
      (∀ t ≤ N, Run.RTame S u v L K κ' B D p t) →
      ∀ x y, (S N).free.Adj x y → numThreats (S N).toPos x y ≤ p.q)
    (h : List (V × V)) (hl : Legal (rule p) h) (ht : ∀ h', h' <:+ h → Tame (rule p) p.q L K κ' B D h') :
    ∃ S u v, Run p h.length S u v ∧ S h.length = track p h ∧
      (∀ t ≤ h.length, Run.RTame S u v L K κ' B D p t) ∧
      ∀ F x z, spent (rule p) p.q F x z h =
        atTurns u v h.length z fun t y => cost p.q F x z (S t).toPos y := by
  have tame : ∀ {N : ℕ} {S : ℕ → State V} {u v : ℕ → V} {h : List (V × V)}, S N = track p h →
      Tame (rule p) p.q L K κ' B D h → (∀ F x z, spent (rule p) p.q F x z h =
        atTurns u v N z fun t y => cost p.q F x z (S t).toPos y) → Run.RTame S u v L K κ' B D p N := by
    intro N S u v h hS hT hB x hK
    have := hT x
    rw [after_rule hp, ← hS] at this
    simp only [hB] at this
    exact this hK
  induction h with
  | nil =>
    obtain ⟨x⟩ := ‹Nonempty V›
    have hB : ∀ F x z, spent (rule p) p.q F x z [] =
        atTurns (fun _ => x) (fun _ => x) 0 z fun t y => cost p.q F x z (track p ([] : List (V × V))).toPos y := by
      intro F x z; simp [spent, atTurns]
    refine ⟨fun _ => track p [], fun _ => x, fun _ => x,
      ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩, rfl, fun t h0 => ?_, fun F x z => by simp [spent, atTurns]⟩
    have h0 : t = 0 := by simpa using h0
    subst h0
    exact tame rfl (ht [] List.suffix_rfl) fun F x z => by simp [spent, atTurns]
  | cons m h ih =>
    obtain ⟨S, u, v, hrun, hS, hA, hB⟩ := ih hl.2 fun h' hh => ht h' (hh.trans (List.suffix_cons m h))
    have hfree : (track p h).free.Adj m.1 m.2 := by
      have := hl.1
      rwa [after_rule hp] at this
    have hT : numThreats (track p h).toPos m.1 m.2 ≤ p.q := by
      have := room _ S u v hrun hA m.1 m.2
      rw [hS] at this
      exact this hfree
    have hturn := (track_next hp m h).rule hfree hT
    rw [← hS] at hturn
    obtain ⟨S₁, u₁, v₁, hrun₁, e1, e2, e3, e4, e5⟩ := hrun.snoc hturn
    have eq : ∀ N ≤ h.length, ∀ F x z, (atTurns u₁ v₁ N z fun t y => cost p.q F x z (S₁ t).toPos y) =
        atTurns u v N z fun t y => cost p.q F x z (S t).toPos y := by
      intro N hN F x z
      unfold atTurns
      refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.1 ht
      beta_reduce
      rw [e1 t (by omega), (e2 t (by omega)).1, (e2 t (by omega)).2]
    have hB₁ : ∀ F x z, spent (rule p) p.q F x z (m :: h) =
        atTurns u₁ v₁ (h.length + 1) z fun t y => cost p.q F x z (S₁ t).toPos y := by
      intro F x z
      rw [atTurns_succ, eq _ le_rfl, ← hB, spent, e1 _ le_rfl, e4, e5, hS, after_rule hp]
      congr 1
      by_cases a : z = m.1
      · rw [ite_eq_left a, ite_eq_left (.inl a)]; simp [oth, a]
      · by_cases b : z = m.2
        · rw [ite_eq_right a, ite_eq_left b, ite_eq_left (.inr b)]; simp [oth, a]
        · rw [ite_eq_right a, ite_eq_right b, ite_eq_right (fun c => c.elim a b)]
    refine ⟨S₁, u₁, v₁, hrun₁, e3, fun t ht' => ?_, hB₁⟩
    rcases Nat.lt_or_ge h.length t with h1 | h1
    · have : t = h.length + 1 := le_antisymm (by simpa using ht') h1
      subst this
      exact tame e3 (ht _ List.suffix_rfl) hB₁
    · have h2 := hA t h1
      unfold Run.RTame Run.Bz at h2 ⊢
      rw [e1 t h1]
      simpa only [eq t h1] using h2

/-- If the rule leaves at most `q` threats on every free pair in all tame runs, then Breaker wins the plain
game against all tame plays. -/
theorem wins [Nonempty V] (hp : Fits p κ) {L K κ' B D : ℝ}
    (room : ∀ (N : ℕ) (S : ℕ → State V) (u v : ℕ → V), Run p N S u v →
      (∀ t ≤ N, Run.RTame S u v L K κ' B D p t) →
      ∀ x y, (S N).free.Adj x y → numThreats (S N).toPos x y ≤ p.q)
    (h : List (V × V)) (hl : Legal (rule p) h) (ht : ∀ h', h' <:+ h → Tame (rule p) p.q L K κ' B D h') :
    (after (rule p) h).maker.CliqueFree 3 := by
  obtain ⟨S, u, v, hrun, hS, -, -⟩ := follows hp room h hl ht
  have := (noTriangle_iff _).1 (hrun.noTriangle le_rfl)
  rwa [hS, ← after_rule hp] at this

/-! ### Theorem SW2 -/

namespace Run

variable {N : ℕ} {S : ℕ → State V} {u v : ℕ → V}

/-- `T(x, w)` counts the leaves of `w` in `F(x)` and at most `d(x)` more. -/
lemma T_le_leaves (s : ℕ) (x w : V) :
    T S s x w ≤ leaves (S s).toPos w (nbr (S s).free x) + deg (S s).toPos x := by
  refine Nat.add_le_add (card_le_card fun z hz => ?_) (card_le_card fun z hz => ?_)
  · obtain ⟨h1, h2⟩ := mem_threats.1 hz
    exact mem_filter.2 ⟨mem_nbr.2 h2, h1⟩
  · simp only [mem_filter, mem_univ, true_and]
    exact (mem_threats.1 hz).1

/-- What is used of the parameters and of `n`, in units of `q`, for the proof of SW2: `a q² ≤ q² - 2 n`; the
queues of the rows are at most `y q²`, those of the rectangles at most `z K q²` and `z q⁴`. -/
structure Small (p : Params) (n : ℕ) (a K Y Z : ℝ) : Prop where
  a0 : 0 < a
  a1 : a < 1
  K0 : 0 < K
  q0 : (1 : ℝ) ≤ p.q
  hn : a * (p.q : ℝ) ^ 2 ≤ (p.q : ℝ) ^ 2 - 2 * n
  he : (p.e : ℝ) ≤ a ^ 2 / 2 ^ 16 * p.q
  hY : Y ≤ a ^ 2 / 2 ^ 12 * (p.q : ℝ) ^ 2
  hq : 8 ≤ a * (p.q : ℝ) ^ 2
  Z0 : 0 ≤ Z
  hZ : Z ≤ a ^ 2 / 2 ^ 16 * (K * (p.q : ℝ) ^ 2)
  hZ' : Z ≤ a ^ 4 / 2 ^ 31 * (p.q : ℝ) ^ 4

/-- A share `κ` of the edges from `W` to `F(x)`, summed over `W`. -/
lemma share_sum {M F : SimpleGraph V} {W : Finset V} {x : V} {G : V → Prop} {κ q : ℝ} (hκ : 0 ≤ κ)
    (hd : ∀ w ∈ W, ((univ.filter fun z => M.Adj w z).card : ℝ) ≤ q)
    (h : (((W ×ˢ univ).filter fun e : V × V => M.Adj e.1 e.2 ∧ F.Adj x e.2 ∧ G e.2).card : ℝ) ≤
      κ * ((W ×ˢ univ).filter fun e : V × V => M.Adj e.1 e.2 ∧ F.Adj x e.2).card) :
    ∑ w ∈ W, ((((nbr F x).filter G).filter fun z => M.Adj w z).card : ℝ) ≤ κ * (W.card * q) := by
  have fib : ∀ A : V → Prop, ((W ×ˢ univ).filter fun e : V × V => M.Adj e.1 e.2 ∧ A e.2).card =
      ∑ w ∈ W, (univ.filter fun z => M.Adj w z ∧ A z).card := by
    intro A
    rw [card_filter, sum_product]
    exact sum_congr rfl fun w _ => (card_filter _ _).symm
  have e2 : ∑ w ∈ W, (((nbr F x).filter G).filter fun z => M.Adj w z).card =
      ((W ×ˢ univ).filter fun e : V × V => M.Adj e.1 e.2 ∧ F.Adj x e.2 ∧ G e.2).card := by
    have e1 := fib fun z => F.Adj x z ∧ G z
    refine Eq.trans ?_ (Eq.trans e1.symm (by congr!))
    refine sum_congr rfl fun w _ => ?_
    congr 1; ext z; simp only [mem_filter, mem_univ, true_and, mem_nbr]; tauto
  have e3 : (((W ×ˢ univ).filter fun e : V × V => M.Adj e.1 e.2 ∧ F.Adj x e.2).card : ℝ) ≤ W.card * q := by
    refine (congrArg Nat.cast (fib fun z => F.Adj x z)).trans_le ?_
    push_cast
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun w hw => le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_)) (hd w hw)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact hz.1
  rw [← Nat.cast_sum, e2]
  exact h.trans (mul_le_mul_of_nonneg_left e3 hκ)

/-- The numbers of SW2 (ii): the errors are too small. -/
lemma sw2_num {a q F n e Z U K R : ℝ} (a0 : 0 < a) (a1 : a < 1) (q0 : 0 < q) (hU0 : 0 < U)
    (heq : e * q ≤ a ^ 2 / 2 ^ 16 * q ^ 2) (hK : K ≤ 2 * U) (hZ1 : Z ≤ a ^ 2 / 2 ^ 16 * (K * q ^ 2))
    (hZ2 : Z ≤ a ^ 4 / 2 ^ 31 * q ^ 4) (hn : a * q ^ 2 ≤ q ^ 2 - 2 * n)
    (hS : R ^ 2 = 2 * F + q ^ 2 - 2 * n - 2 * (a / 8 * q ^ 2)) (hSq : R ≤ q)
    (key : (R - a / 4 * q) ^ 2 ≤ 2 * F + (a / 8 * q) ^ 2 + 2 * (a / 128 * q) * q + 2 * (e + a / 128 * q) * q +
      4 * Z / U + 4 * q / (a / 128 * q) * (Z / ((a / 128 * q) ^ 2 / 2 - e * q) + Z / U)) : False := by
  have haa : a ^ 2 * q ^ 2 ≤ a * q ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hω : a ^ 2 / 2 ^ 16 * q ^ 2 ≤ (a / 128 * q) ^ 2 / 2 - e * q := by
    have : (a / 128 * q) ^ 2 / 2 = a ^ 2 / 2 ^ 16 * q ^ 2 + a ^ 2 / 2 ^ 16 * q ^ 2 := by ring
    linarith
  have hω0 : 0 < a ^ 2 / 2 ^ 16 * q ^ 2 := by positivity
  have z1 : Z / U ≤ a ^ 2 / 2 ^ 15 * q ^ 2 := by
    rw [div_le_iff₀ hU0]
    refine hZ1.trans ?_
    calc a ^ 2 / 2 ^ 16 * (K * q ^ 2) ≤ a ^ 2 / 2 ^ 16 * (2 * U * q ^ 2) := by gcongr
      _ = _ := by ring
  have z2 : Z / ((a / 128 * q) ^ 2 / 2 - e * q) ≤ a ^ 2 / 2 ^ 15 * q ^ 2 := by
    rw [div_le_iff₀ (hω0.trans_le hω)]
    refine hZ2.trans ?_
    calc a ^ 4 / 2 ^ 31 * q ^ 4 = a ^ 2 / 2 ^ 15 * q ^ 2 * (a ^ 2 / 2 ^ 16 * q ^ 2) := by ring
      _ ≤ _ := by gcongr
  have z3 : 4 * q / (a / 128 * q) = 512 / a := by field_simp; norm_num
  have z4 : 4 * q / (a / 128 * q) * (Z / ((a / 128 * q) ^ 2 / 2 - e * q) + Z / U) ≤ a / 32 * q ^ 2 := by
    rw [z3]
    calc _ ≤ 512 / a * (a ^ 2 / 2 ^ 15 * q ^ 2 + a ^ 2 / 2 ^ 15 * q ^ 2) := by gcongr
      _ = _ := by field_simp; norm_num
  have z5 : 4 * Z / U = 4 * (Z / U) := mul_div_assoc _ _ _
  have z6 : (a / 8 * q) ^ 2 = a ^ 2 * q ^ 2 / 64 := by ring
  have z7 : 2 * (e + a / 128 * q) * q = 2 * (e * q) + a * q ^ 2 / 64 := by ring
  have z8 : 2 * (a / 128 * q) * q = a * q ^ 2 / 64 := by ring
  have z9 : a / 4 * q * R ≤ a / 4 * q * q := mul_le_mul_of_nonneg_left hSq (by positivity)
  have z10 : 0 < a * q ^ 2 := by positivity
  have z11 : (R - a / 4 * q) ^ 2 = R ^ 2 - 2 * (a / 4 * q * R) + (a / 4 * q) ^ 2 := by ring
  have z12 := sq_nonneg (a / 4 * q)
  rw [z11, hS, z5, z6, z7, z8] at key
  linarith

set_option maxHeartbeats 400000 in
/-- **Theorem SW2 (ii).** With `c ≥ (a / 64) q` before time `s`, a centre with at least `K` partners with
`T ≥ (1 - a / 16) q` isn't tame. -/
theorem sw2_large (h : Run p N S u v) {s : ℕ} (hs : s ≤ N) {a K Y Z : ℝ} (hsm : Small p (Fintype.card V) a K Y Z)
    (hc : ∀ t < s, a / 64 * p.q ≤ cl p S u v t) (hY : ∀ t ≤ N, ∀ r, ((S t).queue (.inl r) : ℝ) ≤ Y)
    (hZ : ∀ t ≤ N, ∀ R, ((S t).queue (.inr R) : ℝ) ≤ Z) (x : V)
    (hK : K ≤ (partners (S s).toPos x ((1 - a / 16) * p.q)).card)
    (ht : RTame S u v ((1 - a / 16) * p.q) K (a / 256) (a / 8 * (p.q : ℝ) ^ 2) (a / 4 * p.q) p s) :
    False := by
  obtain ⟨a0, a1, K0, q0, hn, he, hY', hq, Z0, hZ1, hZ2⟩ := hsm
  obtain ⟨t1, t2⟩ := ht x hK
  set W := partners (S s).toPos x ((1 - a / 16) * p.q) with hW
  set F := nbr (S s).free x with hF
  set q : ℝ := (p.q : ℝ) with hqdef
  have q0' : 0 < q := by linarith
  have hWF : W ⊆ F := fun w hw => mem_nbr.2 (mem_filter.1 hw).2.1
  have hW0 : (0 : ℝ) < W.card := by linarith
  have hY0 : 0 ≤ Y := (Nat.cast_nonneg _).trans (hY 0 (Nat.zero_le _) (x, none))
  have e0 : (0 : ℝ) ≤ p.e := Nat.cast_nonneg _
  have haa : a ^ 2 ≤ a := by nlinarith
  have hqq : q ≤ q ^ 2 := by nlinarith
  have heq : p.e * q ≤ a ^ 2 / 2 ^ 16 * q ^ 2 := by nlinarith
  have hdeg : ∀ t ≤ s, ∀ z ∈ F, deg (S t).toPos z ≤ p.q := by
    intro t ht z hz
    refine (h.prefix_run hs).deg_le (fun t ht r => hY t (by omega) r) ?_ ht
      (h.free_le ht hs (mem_nbr.1 hz).symm)
    rw [← hqdef]
    have : (p.e : ℝ) ≤ p.e * q := by nlinarith
    have : a ^ 2 * q ^ 2 ≤ a * q ^ 2 := mul_le_mul_of_nonneg_right haa (by positivity)
    nlinarith
  -- the good partners
  set U := W.filter fun w => ¬ a / 4 * q < outer (S s).toPos x w with hU
  have hUW : U ⊆ W := filter_subset _ _
  have hcard : ((W.filter fun w => a / 4 * q < outer (S s).toPos x w).card : ℝ) + U.card = W.card := by
    exact_mod_cast card_filter_add_card_filter_not _
  have hU2 : (W.card : ℝ) ≤ 2 * U.card := by nlinarith
  have hU0 : (0 : ℝ) < U.card := by linarith
  -- the row of the centre
  have hrow := h.deficit_le hs x
  rw [← hF, ← hqdef] at hrow
  have hYs := hY s hs (x, none)
  obtain ⟨w₀, hw₀⟩ : U.Nonempty := card_pos.1 (by exact_mod_cast hU0)
  have hdx : (deg (S s).toPos x : ℝ) ≤ q := by
    have hx := mem_nbr.1 (hWF (hUW hw₀))
    refine Nat.cast_le.2 ((h.prefix_run hs).deg_le (fun t ht r => hY t (by omega) r) ?_ le_rfl hx)
    rw [← hqdef]
    have : (p.e : ℝ) ≤ p.e * q := by nlinarith
    have : a ^ 2 * q ^ 2 ≤ a * q ^ 2 := mul_le_mul_of_nonneg_right haa (by positivity)
    nlinarith
  set d : ℝ := (deg (S s).toPos x : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hS0q : S0 p S s x (a / 8 * q ^ 2) ≤ q - d + a / 16 * q := by
    refine Real.sqrt_le_iff.2 ⟨add_nonneg (by linarith) (by positivity), ?_⟩
    rw [← hF, ← hqdef]
    have e1 : d * p.e ≤ p.e * q := by nlinarith
    have e2 : 0 ≤ (q - d) * (a / 16 * q) := mul_nonneg (by linarith) (by positivity)
    have e3 : 0 ≤ a / 8 * q ^ 2 := by positivity
    have e4 : (q - d + a / 16 * q) ^ 2 =
      q ^ 2 - 2 * (q * d) + d ^ 2 + 2 * ((q - d) * (a / 16 * q)) + a ^ 2 / 256 * q ^ 2 := by ring
    have e5 : 0 < a ^ 2 * q ^ 2 := by positivity
    rw [e4]
    linarith
  have hFn : (F.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have hS0q' : S0 p S s x (a / 8 * q ^ 2) ≤ q := by
    refine Real.sqrt_le_iff.2 ⟨q0'.le, ?_⟩
    rw [← hF, ← hqdef]
    have e3 : 0 ≤ a / 8 * q ^ 2 := by positivity
    linarith
  have hin : 3 / 4 * a * q ^ 2 ≤ 2 * F.card + q ^ 2 - 2 * Fintype.card V - 2 * (a / 8 * q ^ 2) := by
    have := Nat.cast_nonneg (α := ℝ) F.card
    linarith
  have hS0sq : S0 p S s x (a / 8 * q ^ 2) ^ 2 =
      2 * F.card + q ^ 2 - 2 * Fintype.card V - 2 * (a / 8 * q ^ 2) :=
    Real.sq_sqrt (le_trans (by positivity) hin)
  have hR : a / 4 * q ≤ S0 p S s x (a / 8 * q ^ 2) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hin)
    have : a ^ 2 * q ^ 2 ≤ a * q ^ 2 := mul_le_mul_of_nonneg_right haa (by positivity)
    nlinarith
  -- the dear leaves
  have hdear : ∑ w ∈ U, (leaves (S s).toPos w (dear p S u v s x (a / 8 * q ^ 2)) : ℝ) ≤
      (a / 128 * q) * U.card := by
    have e1 : ∑ w ∈ U, (leaves (S s).toPos w (dear p S u v s x (a / 8 * q ^ 2)) : ℝ) ≤
        ∑ w ∈ W, (leaves (S s).toPos w (dear p S u v s x (a / 8 * q ^ 2)) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hUW fun _ _ _ => Nat.cast_nonneg _
    have e4 : ∑ w ∈ W, (leaves (S s).toPos w (dear p S u v s x (a / 8 * q ^ 2)) : ℝ) ≤
        a / 256 * (W.card * q) :=
      share_sum (by positivity) (fun w hw => Nat.cast_le.2 (hdeg s le_rfl w (hWF hw))) t1
    have e5 : a / 256 * (W.card * q) ≤ a / 256 * (2 * U.card * q) := by gcongr
    linarith
  have hG : 0 < a / 128 * q := by positivity
  have hω : a ^ 2 / 2 ^ 16 * q ^ 2 ≤ (a / 128 * q) ^ 2 / 2 - p.e * q := by
    have : (a / 128 * q) ^ 2 / 2 = a ^ 2 / 2 ^ 15 * q ^ 2 := by ring
    rw [this]
    have : a ^ 2 / 2 ^ 15 * q ^ 2 = a ^ 2 / 2 ^ 16 * q ^ 2 + a ^ 2 / 2 ^ 16 * q ^ 2 := by ring
    linarith
  have hω0 : 0 < a ^ 2 / 2 ^ 16 * q ^ 2 := by positivity
  have hea : (p.e : ℝ) ≤ a / 128 * q := by
    have : a ^ 2 / 2 ^ 16 * q ≤ a / 128 * q := by
      refine mul_le_mul_of_nonneg_right ?_ q0'.le
      linarith
    linarith
  have key := h.sw2 hs (G := a / 128 * q) hG
    (fun t ht => by have := hc t ht; linarith)
    (hZ s hs) x (ω := a / 128 * q) (by positivity) (hω0.trans_le hω) hdeg (hUW.trans hWF) ⟨w₀, hw₀⟩
    (B := a / 8 * q ^ 2) (D := a / 4 * q) (ρ := a / 8 * q) (β := a / 128 * q) (by positivity) (by positivity)
    (by positivity) (fun w hw => not_lt.1 (mem_filter.1 hw).2) hdear (fun w hw => ?_) (by linarith)
  swap
  · have e1 := (mem_filter.1 (hUW hw)).2.2
    have e2 := (Nat.cast_le (α := ℝ)).2 (T_le_leaves (S := S) s x w)
    unfold T at e2
    push_cast at e2
    have : 0 ≤ a / 4 * q := by positivity
    linarith
  rw [← hF, ← hqdef] at key
  exact sw2_num a0 a1 q0' hU0 heq (hK.trans hU2) hZ1 hZ2 hn hS0sq hS0q' key

end Run

end StarTwins
