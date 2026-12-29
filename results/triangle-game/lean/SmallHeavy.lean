import SmallHeavyDefs

/-!
# Few heavy vertices: proofs

* `Run.triangle_free` (stage a): Maker never completes a triangle in a run of the rule.
* `Run.level_bound` (stage c, step 3): `P(b) ≤ K log |Q| + (1 + ε) e^{q/K} |Q|`.
* `Run.totalLoss_le` (stage b, step 2): `Λ(b) ≤ d (g₀ + 1) + (Y + 1) q + |Q| + P(b)` for every `b`,
  where `d` is the degree of `b`.
* `exists_turn`: whatever pair Maker takes, the rule can be followed while there is room.

Steps 1 and 4 and the induction (stage d) and the final statement (stage e) aren't proved here. So
the theorems on levels and losses assume room in every turn.
-/

namespace SmallHeavy

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {p : Params}

/-! ### One turn -/

lemma Ends.symm {u v x y : V} (h : Ends u v x y) : Ends u v y x := by
  unfold Ends at *; tauto

lemma ends_left (u v : V) : Ends u v u v := Or.inl ⟨rfl, rfl⟩

lemma ends_right (u v : V) : Ends u v v u := Or.inr ⟨rfl, rfl⟩

lemma mem_threats {P : Pos V} {x y w : V} :
    w ∈ threats P x y ↔ P.maker.Adj y w ∧ P.free.Adj x w := by simp [threats]

lemma mem_partners {P : Pos V} {x y w : V} :
    w ∈ partners P x y ↔ P.free.Adj x w ∧ w ≠ y ∧ ¬ P.maker.Adj y w := by simp [partners]

lemma numThreats_comm (P : Pos V) (x y : V) : numThreats P x y = numThreats P y x := by
  unfold numThreats; omega

lemma PlainTurn.maker_adj {q : ℕ} {P P' : Pos V} {u v : V} (h : PlainTurn q P P' u v) (a b : V) :
    P'.maker.Adj a b ↔ P.maker.Adj a b ∨ Ends u v a b := by
  have hne := h.free_uv.ne
  rw [h.maker_eq, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  unfold Ends
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm

namespace Turn

variable {S S' : State V} {u v : V} {k : V → ℕ} {C : V → Finset V}

lemma ne (h : Turn p S S' u v k C) : u ≠ v := h.plain.free_uv.ne

lemma not_free (h : Turn p S S' u v k C) {x y : V} (e : Ends u v x y) : ¬ S'.free.Adj x y := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.plain.taken
  · exact fun hh => h.plain.taken hh.symm

lemma free (h : Turn p S S' u v k C) {x y : V} (e : Ends u v x y) : S.free.Adj x y := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.plain.free_uv
  · exact h.plain.free_uv.symm

lemma heavy_mono (h : Turn p S S' u v k C) {x : V} (hx : Heavy p S x) : Heavy p S' x := by
  refine le_trans hx (card_le_card fun w hw => ?_)
  simp only [mem_filter, mem_univ, true_and] at hw ⊢
  exact (h.plain.maker_adj _ _).2 (Or.inl hw)

lemma heavy_other (h : Turn p S S' u v k C) {x : V} (hu : x ≠ u) (hv : x ≠ v) :
    Heavy p S' x ↔ Heavy p S x := by
  have : deg S'.toPos x = deg S.toPos x := by
    unfold deg
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rw [h.plain.maker_adj]
    unfold Ends
    tauto
  unfold Heavy
  rw [this]

/-- A vertex that enters is an end of Maker's pair. -/
lemma entering (h : Turn p S S' u v k C) {x : V} (hx : ¬ Heavy p S x) (hx' : Heavy p S' x) :
    ∃ y, Ends u v x y := by
  by_cases hu : x = u
  · exact ⟨v, Or.inl ⟨hu, rfl⟩⟩
  by_cases hv : x = v
  · exact ⟨u, Or.inr ⟨hv, rfl⟩⟩
  exact absurd ((h.heavy_other hu hv).1 hx') hx

lemma swept_mono (h : Turn p S S' u v k C) {x : V} (hx : S.swept x) : S'.swept x := by
  by_cases hu : x = u
  · subst hu; exact (h.swept_end _ _ (ends_left _ _)).2 (Or.inl hx)
  by_cases hv : x = v
  · subst hv; exact (h.swept_end _ _ (ends_right _ _)).2 (Or.inl hx)
  exact (h.other x hu hv).2.1.2 hx

/-- After a turn, a vertex that still has a free heavy partner had no sweep in it: its sweep mark and
its level are as before. -/
lemma unchanged (h : Turn p S S' u v k C) {b z : V} (hz : Heavy p S' z) (hbz : S'.free.Adj b z) :
    (S'.swept b ↔ S.swept b) ∧ S'.level b = S.level b := by
  have key : ∀ y, Ends u v b y → (S'.swept b ↔ S.swept b) ∧ S'.level b = S.level b := by
    intro y e
    have hs : ¬ Sweep p S S' b y := fun hs => hs.2.2 z hbz hz
    refine ⟨by rw [h.swept_end _ _ e]; tauto, ?_⟩
    rw [h.level_end _ _ e, ite_eq_right fun hr => hs hr.1, add_zero]
  by_cases hu : b = u
  · exact key v (Or.inl ⟨hu, rfl⟩)
  by_cases hv : b = v
  · exact key u (Or.inr ⟨hv, rfl⟩)
  exact (h.other b hu hv).2

/-- If `b` is heavy and still a free partner of the end `z` after the turn, then all claims given to
`z` were made, and they hit heavy vertices of level at least that of `b`. -/
lemma claims_heavy (h : Turn p S S' u v k C) {b z y : V} (e : Ends u v z y) (hb : Heavy p S' b)
    (hbz : S'.free.Adj z b) :
    (C z).card = k z ∧ ∀ w ∈ C z, Heavy p S' w ∧ S.level b ≤ S.level w := by
  have hc := h.claims z y e
  have hmem : b ∈ partners S.toPos z y := by
    refine mem_partners.2 ⟨h.plain.free_le hbz, ?_, fun hm => ?_⟩
    · rintro rfl; exact h.not_free e hbz
    · exact h.answered z y e b (mem_threats.2 ⟨hm, h.plain.free_le hbz⟩) hbz
  have hnot : b ∉ C z := fun hm => h.closed z y e b hm hbz
  refine ⟨hc.all_made.resolve_right fun heq => hnot (heq ▸ hmem), fun w hw => ?_⟩
  exact hc.first w hw b hmem hnot hb

/-- The two threat sets give different pairs, all closed by Breaker. -/
lemma numThreats_le (h : Turn p S S' u v k C) : numThreats S.toPos u v ≤ p.q := by
  refine le_trans ?_ h.plain.budget
  have h1 : (threats S.toPos u v).image (fun w => s(u, w)) ∪
      (threats S.toPos v u).image (fun w => s(v, w)) ⊆ breakerClaims S.toPos S'.toPos u v := by
    intro e he
    simp only [mem_union, mem_image] at he
    simp only [breakerClaims, mem_filter, mem_univ, true_and]
    rcases he with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have := mem_threats.1 hw
      refine ⟨this.2, h.answered _ _ (ends_left _ _) w hw, fun hh => ?_⟩
      have : w = v := by
        rcases Sym2.eq_iff.1 hh with h' | h'
        · exact h'.2
        · exact absurd h'.1 h.ne
      subst this
      exact (S.maker.loopless.irrefl _) (mem_threats.1 hw).1
    · have := mem_threats.1 hw
      refine ⟨this.2, h.answered _ _ (ends_right _ _) w hw, fun hh => ?_⟩
      have : w = u := by
        rcases Sym2.eq_iff.1 hh with h' | h'
        · exact absurd h'.1.symm h.ne
        · exact h'.2
      subst this
      exact (S.maker.loopless.irrefl _) (mem_threats.1 hw).1
  refine le_trans (le_of_eq ?_) (card_le_card h1)
  rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · rfl
  · intro a b hab; exact (Sym2.congr_right.1 hab)
  · intro a b hab; exact (Sym2.congr_right.1 hab)
  · rw [disjoint_left]
    intro e he he'
    simp only [mem_image] at he he'
    obtain ⟨w, hw, rfl⟩ := he
    obtain ⟨w', hw', hh⟩ := he'
    rcases Sym2.eq_iff.1 hh with h' | h'
    · exact h.ne h'.1.symm
    · have h1 : w = v := h'.1.symm
      subst h1
      exact (S.maker.loopless.irrefl _) (mem_threats.1 hw).1

end Turn

/-! ### Stage (a): no triangle -/

/-- No free pair would complete a triangle for Maker. -/
def ThreatFree (P : Pos V) : Prop := ∀ x w y, P.maker.Adj x w → P.maker.Adj w y → ¬ P.free.Adj x y

/-- Maker has no triangle. -/
def NoTriangle (P : Pos V) : Prop := ∀ x w y, P.maker.Adj x w → P.maker.Adj w y → ¬ P.maker.Adj x y

lemma noTriangle_iff (P : Pos V) : NoTriangle P ↔ P.maker.CliqueFree 3 := by
  constructor
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    exact h a b c hab hbc hac
  · intro h x w y hxw hwy hxy
    exact h {x, w, y} (SimpleGraph.is3Clique_iff.2 ⟨x, w, y, hxw, hxy, hwy, rfl⟩)

/-- From a position without threats, Maker's next pair completes no triangle, whatever it is and
whatever Breaker answers. -/
lemma PlainTurn.noTriangle {q : ℕ} {P P' : Pos V} {u v : V} (h : PlainTurn q P P' u v)
    (h1 : ThreatFree P) (h2 : NoTriangle P) : NoTriangle P' := by
  have key : ∀ x y, Ends u v x y → ∀ w, P.maker.Adj x w → ¬ P.maker.Adj w y := by
    intro x y e w hxw hwy
    refine h1 x w y hxw hwy ?_
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.free_uv
    · exact h.free_uv.symm
  intro x w y hxw hwy hxy
  rw [h.maker_adj] at hxw hwy hxy
  have loop : ∀ a, ¬ P.maker.Adj a a := fun a => P.maker.loopless.irrefl a
  have hne := h.free_uv.ne
  rcases hxw with a | a <;> rcases hwy with b | b <;> rcases hxy with c | c
  · exact h2 x w y a b c
  · exact key x y c w a b
  · exact key w y b x a.symm c
  · unfold Ends at b c
    rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c with ⟨rfl, c⟩ | ⟨rfl, c⟩ <;>
      first | exact loop _ a | exact hne c | exact hne c.symm
  · exact key x w a y c b.symm
  · unfold Ends at a c
    rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
      first | exact loop _ b | exact hne c | exact hne c.symm
  · unfold Ends at a b
    rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      first | exact loop _ c | exact hne b | exact hne b.symm
  · unfold Ends at a b c
    rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases c with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      first | exact hne b | exact hne b.symm | exact hne c | exact hne c.symm | exact hne c' | exact hne c'.symm

lemma Turn.threatFree {S S' : State V} {u v : V} {k : V → ℕ} {C : V → Finset V}
    (h : Turn p S S' u v k C) (h1 : ThreatFree S.toPos) : ThreatFree S'.toPos := by
  have key : ∀ x y, Ends u v x y → ∀ w, S.maker.Adj y w → ¬ S'.free.Adj x w := fun x y e w hw hf =>
    h.answered x y e w (mem_threats.2 ⟨hw, h.plain.free_le hf⟩) hf
  intro x w y hxw hwy hxy
  rw [h.plain.maker_adj] at hxw hwy
  rcases hxw with a | a <;> rcases hwy with b | b
  · exact h1 x w y a b (h.plain.free_le hxy)
  · exact key y w b.symm x a.symm hxy.symm
  · exact key x w a y b hxy
  · have : x = y := by
      have := h.ne
      unfold Ends at a b
      rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp_all
    exact hxy.ne this

/-! ### Runs -/

namespace Run

variable {N : ℕ} {S : ℕ → State V} {u v : ℕ → V} {k : ℕ → V → ℕ} {C : ℕ → V → Finset V}

lemma threatFree (h : Run p N S u v k C) {t : ℕ} (ht : t ≤ N) : ThreatFree (S t).toPos := by
  induction t with
  | zero => intro x w y hx; rw [h.maker_start] at hx; exact absurd hx (by simp)
  | succ t ih => exact (h.turn t ht).threatFree (ih (by omega))

lemma noTriangle (h : Run p N S u v k C) {t : ℕ} (ht : t ≤ N) : NoTriangle (S t).toPos := by
  induction t with
  | zero => intro x w y hx; rw [h.maker_start] at hx; exact absurd hx (by simp)
  | succ t ih => exact (h.turn t ht).plain.noTriangle (h.threatFree (by omega)) (ih (by omega))

/-- **Stage (a).** In a run of the rule Maker's graph has no triangle, and also not after the next
pair he takes, whatever Breaker answers. -/
theorem triangle_free (h : Run p N S u v k C) :
    (S N).maker.CliqueFree 3 ∧ (∀ q (P' : Pos V) x y, PlainTurn q (S N).toPos P' x y →
      P'.maker.CliqueFree 3) :=
  ⟨(noTriangle_iff _).1 (h.noTriangle le_rfl), fun _ P' _ _ hP => (noTriangle_iff P').1
    (hP.noTriangle (h.threatFree le_rfl) (h.noTriangle le_rfl))⟩

/-! ### Stage (c): levels -/

lemma heavy_mono (h : Run p N S u v k C) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) {x : V}
    (hx : Heavy p (S s) x) : Heavy p (S t) x := by
  induction t, hst using Nat.le_induction with
  | base => exact hx
  | succ t _ ih => exact (h.turn t ht).heavy_mono (ih (by omega))

lemma free_anti (h : Run p N S u v k C) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) :
    (S t).free ≤ (S s).free := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact (h.turn t ht).plain.free_le.trans (ih (by omega))

lemma not_heavy_start (h : Run p N S u v k C) (hD : 0 < p.D) (x : V) : ¬ Heavy p (S 0) x := by
  have : deg (S 0).toPos x = 0 := by simp [deg, h.maker_start]
  unfold Heavy; omega

lemma swept_heavy (h : Run p N S u v k C) {t : ℕ} (ht : t ≤ N) {x : V} (hx : (S t).swept x) :
    Heavy p (S t) x := by
  induction t with
  | zero => exact absurd hx (h.swept_start x)
  | succ t ih =>
    have hT := h.turn t ht
    apply hT.heavy_mono
    by_cases hu : x = u t
    · subst hu
      exact ((hT.swept_end _ _ (ends_left _ _)).1 hx).elim (ih (by omega)) fun hs => hs.1
    by_cases hv : x = v t
    · subst hv
      exact ((hT.swept_end _ _ (ends_right _ _)).1 hx).elim (ih (by omega)) fun hs => hs.1
    exact ih (by omega) ((hT.other x hu hv).2.1.1 hx)

/-- If `b` had a sweep and `z` is now a free heavy partner of `b`, then all claims given to `z` since
it became heavy were made, and they hit heavy vertices that had at least the present level of `b`
when `z` claimed them. -/
lemma claims_above (h : Run p N S u v k C) {t : ℕ} (ht : t ≤ N) {b z : V}
    (hz : Heavy p (S t) z) (hsw : (S t).swept b) (hbz : (S t).free.Adj b z) :
    ∀ s < t, ∀ y, Ends (u s) (v s) z y → Heavy p (S (s + 1)) z →
      (C s z).card = k s z ∧ ∀ w ∈ C s z, Heavy p (S (s + 1)) w ∧ (S t).level b ≤ (S s).level w := by
  induction t with
  | zero => intro s hs; omega
  | succ t ih =>
    have hT := h.turn t ht
    obtain ⟨h1, h2⟩ := hT.unchanged hz hbz
    have hsw' := h1.1 hsw
    intro s hs y e hzs
    rw [h2]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | rfl
    · exact ih (by omega) (h.heavy_mono hlt (by omega) hzs) hsw' (hT.plain.free_le hbz) s hlt y e hzs
    · exact hT.claims_heavy e (h.swept_heavy ht hsw) hbz.symm

/-- While `x` is a free partner of `z`, its level is what it was just before the turn after which `z`
is heavy for the first time (or before any later turn). -/
lemma level_const (h : Run p N S u v k C) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) {x z : V}
    (hz : Heavy p (S (s + 1)) z) (hxz : (S t).free.Adj x z) :
    (S t).level x = (S s).level x := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    have hT := h.turn t ht
    rw [(hT.unchanged (h.heavy_mono (by omega) ht hz) hxz).2]
    exact ih (by omega) (hT.plain.free_le hxz)

/-- The turn `s` is played at `z` and `z` is heavy after it. -/
def At (p : Params) (S : ℕ → State V) (u v : ℕ → V) (s : ℕ) (z : V) : Prop :=
  (z = u s ∨ z = v s) ∧ Heavy p (S (s + 1)) z

/-- The other end of the turn `s`. -/
noncomputable def oth (u v : ℕ → V) (s : ℕ) (z : V) : V := if z = u s then v s else u s

lemma ends_oth {s : ℕ} {z : V} (hz : z = u s ∨ z = v s) : Ends (u s) (v s) z (oth u v s z) := by
  unfold oth Ends
  split_ifs with h1
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr ⟨hz.resolve_left h1, rfl⟩

lemma oth_eq (h : Run p N S u v k C) {s : ℕ} (hs : s < N) {z y : V} (e : Ends (u s) (v s) z y) :
    oth u v s z = y := by
  have hne := (h.turn s hs).ne
  unfold oth
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · simp [hne.symm]

/-- Claims given to `z` in turn `s`, if `z` is heavy after it. -/
noncomputable def given (p : Params) (S : ℕ → State V) (u v : ℕ → V) (k : ℕ → V → ℕ)
    (s : ℕ) (z : V) : ℝ := if At p S u v s z then k s z else 0

/-- The rise charged to `z` in turn `s`. -/
noncomputable def rise (p : Params) (S : ℕ → State V) (u v : ℕ → V) (k : ℕ → V → ℕ)
    (s : ℕ) (z : V) : ℝ :=
  if (z = u s ∨ z = v s) ∧ Rises p (S s) (S (s + 1)) (oth u v s z) z then k s z else 0

/-- The heavy vertices that `z` claims in turn `s`, if `z` is heavy after it. -/
noncomputable def hits (p : Params) (S : ℕ → State V) (u v : ℕ → V) (C : ℕ → V → Finset V)
    (s : ℕ) (z : V) : Finset V :=
  if At p S u v s z then (C s z).filter fun w => Heavy p (S (s + 1)) w else ∅

lemma given_nonneg (s : ℕ) (z : V) : 0 ≤ given p S u v k s z := by
  unfold given; split_ifs <;> positivity

lemma rise_nonneg (s : ℕ) (z : V) : 0 ≤ rise p S u v k s z := by
  unfold rise; split_ifs <;> positivity

/-- What a rise charged to `z` means. -/
lemma rise_ne {s : ℕ} {z : V}
    (hr : rise p S u v k s z ≠ 0) :
    Ends (u s) (v s) z (oth u v s z) ∧ Heavy p (S s) z ∧ Heavy p (S s) (oth u v s z) ∧
      (S s).swept (oth u v s z) ∧ ¬ Young p (S s) (oth u v s z) ∧ rise p S u v k s z = k s z := by
  unfold rise at hr ⊢
  split_ifs at hr ⊢ with h1
  · exact ⟨ends_oth h1.1, h1.2.1.2.1, h1.2.1.1, h1.2.2.1, h1.2.2.2, rfl⟩
  · exact absurd rfl hr

lemma rise_le_given (h : Run p N S u v k C) {s : ℕ} (hs : s < N) (z : V) :
    rise p S u v k s z ≤ given p S u v k s z := by
  by_cases hr : rise p S u v k s z = 0
  · rw [hr]; exact given_nonneg _ _
  obtain ⟨e, h1, -, -, -, h2⟩ := rise_ne hr
  rw [h2]
  unfold given
  rw [ite_eq_left]
  exact ⟨e.elim (fun a => Or.inl a.1) fun a => Or.inr a.1, (h.turn s hs).heavy_mono h1⟩

/-- Every heavy vertex was given `g₀` claims when it entered. -/
lemma given_enter (h : Run p N S u v k C) (hD : 0 < p.D) {t : ℕ} (ht : t ≤ N) {z : V}
    (hz : Heavy p (S t) z) : (p.g₀ : ℝ) ≤ ∑ s ∈ range t, given p S u v k s z := by
  induction t with
  | zero => exact absurd hz (h.not_heavy_start hD z)
  | succ t ih =>
    rw [sum_range_succ]
    by_cases h0 : Heavy p (S t) z
    · linarith [ih (by omega) h0, given_nonneg (p := p) (S := S) (u := u) (v := v) (k := k) t z]
    · obtain ⟨y, e⟩ := (h.turn t ht).entering h0 hz
      have hk := ((h.turn t ht).share z y e).light h0
      rw [ite_eq_left hz] at hk
      have : given p S u v k t z = p.g₀ := by
        unfold given
        rw [ite_eq_left ⟨e.elim (fun a => Or.inl a.1) fun a => Or.inr a.1, hz⟩, hk]
      rw [this]
      linarith [sum_nonneg fun s (_ : s ∈ range t) =>
        given_nonneg (p := p) (S := S) (u := u) (v := v) (k := k) s z]

/-- In an HH turn with room each end is given at least `g₁` claims. -/
lemma g₁_le (h : Run p N S u v k C) (hg : p.g₁ ≤ p.g₀) {t : ℕ} (ht : t < N)
    (hroom : Room p (S t) (u t) (v t)) {x y : V} (e : Ends (u t) (v t) x y)
    (hx : Heavy p (S t) x) (hy : Heavy p (S t) y) : p.g₁ ≤ k t x := by
  have h1 := (h.turn t ht).share x y e
  have h2 := (h.turn t ht).share y x e.symm
  have hT : numThreats (S t).toPos x y + 2 * p.g₀ ≤ p.q := by
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hroom
    · rw [numThreats_comm]; exact hroom
  have a := h1.total hx hy
  have b := h1.young hx hy
  have c := h1.half hx hy
  have d := h2.young hy hx
  by_cases yx : Young p (S t) x <;> by_cases yy : Young p (S t) y
  · have := c (by tauto); omega
  · rw [b yx yy]
  · have := d yy yx; omega
  · have := c (by tauto); omega

/-- Each HH turn gave at least `g₁` claims. -/
lemma given_hh (h : Run p N S u v k C) (hg : p.g₁ ≤ p.g₀)
    (hroom : ∀ t < N, Room p (S t) (u t) (v t)) {t : ℕ} (ht : t ≤ N) (z : V) :
    ((S t).hh z : ℝ) * p.g₁ ≤ ∑ s ∈ range t, given p S u v k s z := by
  induction t with
  | zero => simp [h.hh_start]
  | succ t ih =>
    rw [sum_range_succ]
    have ih := ih (by omega)
    have hn := given_nonneg (p := p) (S := S) (u := u) (v := v) (k := k) t z
    by_cases he : z = u t ∨ z = v t
    · have e := ends_oth he
      rw [(h.turn t ht).hh_end _ _ e]
      split_ifs with hh
      · have : (p.g₁ : ℝ) ≤ given p S u v k t z := by
          unfold given
          rw [ite_eq_left ⟨he, (h.turn t ht).heavy_mono hh.1⟩]
          exact_mod_cast h.g₁_le hg ht (hroom t ht) e hh.1 hh.2
        push_cast; linarith
      · simpa using by linarith
    · push Not at he
      rw [((h.turn t ht).other z he.1 he.2).1]
      linarith

lemma k_le (h : Run p N S u v k C) {t : ℕ} (ht : t < N) {x y : V} (e : Ends (u t) (v t) x y)
    (hx : Heavy p (S t) x) (hy : Heavy p (S t) y) : k t x ≤ p.q := by
  have := ((h.turn t ht).share x y e).total hx hy
  omega

/-- Inequality (2) of the note: the rises charged to `z` up to turn `t`, this one included, are at
most `1 + ε` times the claims given to `z` before turn `t`. -/
lemma rises_le (h : Run p N S u v k C) (hD : 0 < p.D) (hg : p.g₁ ≤ p.g₀)
    (hroom : ∀ t < N, Room p (S t) (u t) (v t)) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : (p.g₁ : ℝ) ≤ ε * p.g₀) (h2 : (p.q : ℝ) ≤ ε * (p.Y * p.g₁)) {t : ℕ} (ht : t < N) {z : V}
    (hr : rise p S u v k t z ≠ 0) :
    ∑ s ∈ range (t + 1), rise p S u v k s z ≤ (1 + ε) * ∑ s ∈ range t, given p S u v k s z := by
  obtain ⟨e, hz, hb, -, hyb, hrk⟩ := rise_ne hr
  rw [sum_range_succ, add_mul, one_mul]
  refine add_le_add (sum_le_sum fun s hs => h.rise_le_given (by simp at hs; omega) z) ?_
  rw [hrk]
  by_cases hy : Young p (S t) z
  · rw [((h.turn t ht).share _ _ e).young hz hb hy hyb]
    exact h1.trans (mul_le_mul_of_nonneg_left (h.given_enter hD ht.le hz) hε)
  · have a : (k t z : ℝ) ≤ p.q := by exact_mod_cast h.k_le ht e hz hb
    refine a.trans (h2.trans (mul_le_mul_of_nonneg_left ?_ hε))
    refine le_trans ?_ (h.given_hh hg hroom ht.le z)
    have : (p.Y : ℝ) ≤ (S t).hh z := by unfold Young at hy; exact_mod_cast not_lt.1 hy
    gcongr

end Run

/-- The spreading step before (3), for sequences: `r t` is the rise in turn `t` with weight `a t`,
`g t` the number of claims given and `w t` their total weight. -/
lemma spread {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (r a g w : ℕ → ℝ) (hr : ∀ t, 0 ≤ r t)
    (hbig : ∀ t < n, r t ≠ 0 → ∑ s ∈ range (t + 1), r s ≤ B * ∑ s ∈ range t, g s)
    (hhit : ∀ t < n, r t ≠ 0 → ∀ s < t, g s * a t ≤ w s) (m : ℝ)
    (hm : ∀ s < n, g s * m ≤ w s) :
    ∑ t ∈ range n, r t * a t + (B * ∑ t ∈ range n, g t - ∑ t ∈ range n, r t) * m ≤
      B * ∑ t ∈ range n, w t := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have ih := fun m hm => ih (fun t ht => hbig t (by omega)) (fun t ht => hhit t (by omega)) m hm
    rw [sum_range_succ, sum_range_succ g, sum_range_succ w, sum_range_succ r]
    have hw := mul_le_mul_of_nonneg_left (hm n (by omega)) hB
    by_cases h0 : r n = 0
    · rw [h0]
      linarith [ih m fun s hs => hm s (by omega)]
    · have hX := hbig n (by omega) h0
      rw [sum_range_succ] at hX
      have ih := ih (max m (a n)) fun s hs => by
        rcases max_choice m (a n) with h | h <;> rw [h]
        · exact hm s (by omega)
        · exact hhit n (by omega) h0 s hs
      have e1 := mul_le_mul_of_nonneg_left (le_max_right m (a n)) (hr n)
      have e2 := mul_le_mul_of_nonneg_left (le_max_left m (a n)) (sub_nonneg.2 hX)
      nlinarith

namespace Run

variable {N : ℕ} {S : ℕ → State V} {u v : ℕ → V} {k : ℕ → V → ℕ} {C : ℕ → V → Finset V}

/-- `Φ` before turn `t`: the sum of `e^{P/K}` over the vertices of `Q`. -/
noncomputable def pot (K : ℝ) (Q : Finset V) (S : ℕ → State V) (t : ℕ) : ℝ :=
  ∑ x ∈ Q, Real.exp ((S t).level x / K)

lemma pot_nonneg (K : ℝ) (Q : Finset V) (t : ℕ) : 0 ≤ pot K Q S t :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- The partners that `z` closes in different turns are different. -/
lemma claims_disjoint (h : Run p N S u v k C) {s t : ℕ} (hst : s < t) (ht : t < N) {z y y' : V}
    (e : Ends (u s) (v s) z y) (e' : Ends (u t) (v t) z y') : Disjoint (C s z) (C t z) := by
  rw [disjoint_left]
  intro w hw hw'
  have h1 := (mem_partners.1 (((h.turn t ht).claims z y' e').sub hw')).1
  exact (h.turn s (by omega)).closed z y e w hw (h.free_anti hst ht.le h1)

/-- The right side of (3): the weights of the heavy vertices claimed by `z`, at the moments of the
claims, add up to at most `Φ` just before the turn in which `z` entered. -/
lemma hits_le (h : Run p N S u v k C) {n : ℕ} (hn : n ≤ N) (K : ℝ) {Q : Finset V}
    (hQ : ∀ x, Heavy p (S N) x → x ∈ Q) {z : V} {s₀ : ℕ} (hs₀ : s₀ ≤ N)
    (hs : Heavy p (S (s₀ + 1)) z) (hs' : ¬ Heavy p (S s₀) z) :
    ∑ s ∈ range n, ∑ w ∈ hits p S u v C s z, Real.exp ((S s).level w / K) ≤ pot K Q S s₀ := by
  have hle : ∀ s < n, ∀ w ∈ hits p S u v C s z, s₀ ≤ s ∧ (z = u s ∨ z = v s) ∧ w ∈ C s z ∧
      Heavy p (S (s + 1)) w := by
    intro s hsn w hw
    unfold hits at hw
    split_ifs at hw with hA
    · refine ⟨?_, hA.1, (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩
      by_contra hlt
      exact hs' (h.heavy_mono (by omega) hs₀ hA.2)
    · simp at hw
  have h1 : ∑ s ∈ range n, ∑ w ∈ hits p S u v C s z, Real.exp ((S s).level w / K) =
      ∑ s ∈ range n, ∑ w ∈ hits p S u v C s z, Real.exp ((S s₀).level w / K) := by
    refine sum_congr rfl fun s hsn => sum_congr rfl fun w hw => ?_
    rw [mem_range] at hsn
    obtain ⟨a, b, c, -⟩ := hle s hsn w hw
    have hf := (mem_partners.1 (((h.turn s (by omega)).claims _ _ (ends_oth b)).sub c)).1
    rw [h.level_const a (by omega) hs hf.symm]
  rw [h1, ← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => (Real.exp_pos _).le
    simp only [mem_biUnion, mem_range] at hw
    obtain ⟨s, hsn, hw⟩ := hw
    exact hQ w (h.heavy_mono (by omega) le_rfl (hle s hsn w hw).2.2.2)
  · intro s hsn t htn hst
    simp only [coe_range, Set.mem_Iio] at hsn htn
    rw [Function.onFun, disjoint_left]
    intro w hw hw'
    have a := hle s hsn w hw
    have b := hle t htn w hw'
    rcases lt_or_gt_of_ne hst with hlt | hlt
    · exact disjoint_left.1 (h.claims_disjoint hlt (by omega) (ends_oth a.2.1) (ends_oth b.2.1))
        a.2.2.1 b.2.2.1
    · exact disjoint_left.1 (h.claims_disjoint hlt (by omega) (ends_oth b.2.1) (ends_oth a.2.1))
        b.2.2.1 a.2.2.1

/-- Inequality (3), with `Φ` on the right. -/
lemma charged_le (h : Run p N S u v k C) (hD : 0 < p.D) (hg : p.g₁ ≤ p.g₀)
    (hroom : ∀ t < N, Room p (S t) (u t) (v t)) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : (p.g₁ : ℝ) ≤ ε * p.g₀) (h2 : (p.q : ℝ) ≤ ε * (p.Y * p.g₁)) {K : ℝ} (hK : 0 < K)
    {Q : Finset V} (hQ : ∀ x, Heavy p (S N) x → x ∈ Q) {n : ℕ} (hn : n ≤ N) {z : V} {s₀ : ℕ}
    (hs₀ : s₀ ≤ N) (hs : Heavy p (S (s₀ + 1)) z) (hs' : ¬ Heavy p (S s₀) z) :
    ∑ t ∈ range n, rise p S u v k t z * Real.exp ((S t).level (oth u v t z) / K) ≤
      (1 + ε) * pot K Q S s₀ := by
  have key := spread (n := n) (B := 1 + ε) (by linarith) (fun t => rise p S u v k t z)
    (fun t => Real.exp ((S t).level (oth u v t z) / K)) (fun t => given p S u v k t z)
    (fun t => ∑ w ∈ hits p S u v C t z, Real.exp ((S t).level w / K))
    (fun t => rise_nonneg t z)
    (fun t ht hr => h.rises_le hD hg hroom hε h1 h2 (by omega) hr) ?_ 0 ?_
  · rw [mul_zero, add_zero] at key
    exact key.trans (mul_le_mul_of_nonneg_left (h.hits_le hn K hQ hs₀ hs hs') (by linarith))
  · intro t ht hr s hst
    obtain ⟨e, hz, -, hsw, -, -⟩ := rise_ne hr
    unfold given hits
    split_ifs with hA
    · obtain ⟨hc, hw⟩ := h.claims_above (by omega) hz hsw ((h.turn t (by omega)).free e).symm s hst _
        (ends_oth hA.1) hA.2
      rw [filter_true_of_mem fun w hw' => (hw w hw').1, ← hc, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun w hw' => Real.exp_le_exp.2 ?_
      have := (hw w hw').2
      gcongr
    · simp
  · intro s _
    rw [mul_zero]
    exact sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- One turn raises `Φ` by at most `(e^{q/K} / K)` times the weighted rises. -/
lemma pot_succ (h : Run p N S u v k C) {K : ℝ} (hK : 0 < K)
    {Q : Finset V} (hQ : ∀ x, Heavy p (S N) x → x ∈ Q) {t : ℕ} (ht : t < N) :
    pot K Q S (t + 1) ≤ pot K Q S t + Real.exp (p.q / K) / K *
      ∑ z ∈ Q, rise p S u v k t z * Real.exp ((S t).level (oth u v t z) / K) := by
  have hT := h.turn t ht
  set β := Real.exp (p.q / K) / K with hβ
  have hβ0 : 0 ≤ β := by positivity
  set R : V → ℝ := fun z => rise p S u v k t z * Real.exp ((S t).level (oth u v t z) / K) with hR
  have hR0 : ∀ z, 0 ≤ R z := fun z => mul_nonneg (rise_nonneg _ _) (Real.exp_pos _).le
  -- one end
  have key : ∀ x y, Ends (u t) (v t) x y →
      Real.exp ((S (t + 1)).level x / K) ≤ Real.exp ((S t).level x / K) + β * R y := by
    intro x y e
    have ho : oth u v t y = x := h.oth_eq ht e.symm
    have hy : y = u t ∨ y = v t := e.elim (fun a => Or.inr a.2) fun a => Or.inl a.2
    rw [hT.level_end x y e]
    simp only [hR, rise, ho]
    split_ifs with h1 h2 h2
    · have hk : (k t y : ℝ) ≤ p.q := by exact_mod_cast h.k_le ht e.symm h1.1.2.1 h1.1.1
      push_cast
      rw [add_div, Real.exp_add]
      have a : Real.exp (k t y / K) ≤ 1 + k t y / K * Real.exp (k t y / K) := by
        have := Real.add_one_le_exp (-(k t y / K : ℝ))
        have hp := Real.exp_pos (k t y / K : ℝ)
        have : (1 - k t y / K : ℝ) * Real.exp (k t y / K) ≤ 1 := by
          calc (1 - k t y / K : ℝ) * Real.exp (k t y / K)
              ≤ Real.exp (-(k t y / K : ℝ)) * Real.exp (k t y / K) := by gcongr; linarith
            _ = 1 := by rw [← Real.exp_add]; simp
        linarith
      have b : (k t y / K : ℝ) * Real.exp (k t y / K) ≤ k t y * β := by
        rw [hβ, div_mul_eq_mul_div, mul_div_assoc]
        gcongr
      have hp := (Real.exp_pos ((S t).level x / K : ℝ)).le
      nlinarith [mul_le_mul_of_nonneg_left (a.trans (add_le_add_right b 1)) hp]
    · exact absurd ⟨hy, h1⟩ h2
    · exact absurd h2.2 h1
    · simp
  have hsum : ∀ x ∈ Q, Real.exp ((S (t + 1)).level x / K) ≤ Real.exp ((S t).level x / K) +
      ((if x = u t then β * R (v t) else 0) + if x = v t then β * R (u t) else 0) := by
    intro x _
    by_cases hu : x = u t
    · have hv : x ≠ v t := by rw [hu]; exact hT.ne
      rw [ite_eq_left hu, ite_eq_right hv, add_zero]
      exact key x _ (Or.inl ⟨hu, rfl⟩)
    by_cases hv : x = v t
    · rw [ite_eq_right hu, ite_eq_left hv, zero_add]
      exact key x _ (Or.inr ⟨hv, rfl⟩)
    rw [(hT.other x hu hv).2.2]
    simp [hu, hv]
  refine (sum_le_sum hsum).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  refine add_le_add le_rfl ?_
  have hRQ : ∀ z, z ∉ Q → R z = 0 := by
    intro z hz
    by_contra hne
    have : rise p S u v k t z ≠ 0 := fun h0 => hne (by simp [hR, h0])
    exact hz (hQ z (h.heavy_mono ht.le le_rfl (rise_ne this).2.1))
  have h2 : R (u t) + R (v t) ≤ ∑ z ∈ Q, R z := by
    rw [← sum_pair hT.ne]
    calc ∑ z ∈ {u t, v t}, R z = ∑ z ∈ ({u t, v t} : Finset V) ∩ Q, R z := by
          refine (sum_subset inter_subset_left fun z hz hz' => hRQ z fun hq => hz' ?_).symm
          exact mem_inter.2 ⟨hz, hq⟩
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun z _ _ => hR0 z
  have h3 : ∀ (c : Prop) [Decidable c] (a : ℝ), 0 ≤ a → (if c then a else 0) ≤ a := by
    intro c _ a ha; split_ifs <;> simp [ha]
  calc _ ≤ β * R (v t) + β * R (u t) :=
        add_le_add (h3 _ _ (mul_nonneg hβ0 (hR0 _))) (h3 _ _ (mul_nonneg hβ0 (hR0 _)))
    _ = β * (R (u t) + R (v t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hβ0

/-- The turn in which `z` enters (`0` if it never does). -/
noncomputable def entry (p : Params) (S : ℕ → State V) (z : V) : ℕ :=
  if h : ∃ s, ¬ Heavy p (S s) z ∧ Heavy p (S (s + 1)) z then Nat.find h else 0

lemma entry_spec (h : Run p N S u v k C) (hD : 0 < p.D) {t : ℕ} {z : V}
    (hz : Heavy p (S t) z) :
    ¬ Heavy p (S (entry p S z)) z ∧ Heavy p (S (entry p S z + 1)) z := by
  have hex : ∃ s, ¬ Heavy p (S s) z ∧ Heavy p (S (s + 1)) z := by
    by_contra hc
    push Not at hc
    have : ∀ s, ¬ Heavy p (S s) z := by
      intro s
      induction s with
      | zero => exact h.not_heavy_start hD z
      | succ s ih => exact hc s ih
    exact this t hz
  unfold entry
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

lemma entry_le (h : Run p N S u v k C) (hD : 0 < p.D) {t : ℕ} (ht : t ≤ N) {z : V}
    (hz : Heavy p (S t) z) : entry p S z ≤ N := by
  by_contra hc
  exact (h.entry_spec hD hz).1 (by
    have hex : ∃ s < t, ¬ Heavy p (S s) z ∧ Heavy p (S (s + 1)) z := by
      by_contra hn
      push Not at hn
      have : ∀ s ≤ t, ¬ Heavy p (S s) z := by
        intro s
        induction s with
        | zero => exact fun _ => h.not_heavy_start hD z
        | succ s ih => exact fun hs => hn s (by omega) (ih (by omega))
      exact this t le_rfl hz
    obtain ⟨s, hs, hs'⟩ := hex
    have hex' : ∃ s, ¬ Heavy p (S s) z ∧ Heavy p (S (s + 1)) z := ⟨s, hs'⟩
    have : entry p S z ≤ s := by
      unfold entry
      rw [dite_eq_left hex']
      exact Nat.find_min' hex' hs'
    omega)

lemma entry_eq (h : Run p N S u v k C) {t : ℕ} (ht : t < N) {z : V} (h1 : ¬ Heavy p (S t) z)
    (h2 : Heavy p (S (t + 1)) z) : entry p S z = t := by
  have hex : ∃ s, ¬ Heavy p (S s) z ∧ Heavy p (S (s + 1)) z := ⟨t, h1, h2⟩
  unfold entry
  rw [dite_eq_left hex]
  have a := Nat.find_min' hex ⟨h1, h2⟩
  have b := (Nat.find_spec hex).2
  by_contra hne
  exact h1 (h.heavy_mono (s := Nat.find hex + 1) (by omega) ht.le b)

/-- The recursion for `Φ`: with `x = (1 + ε) e^{q/K} / K` it is at most `|Q| (1 + x)^j`, where `j`
vertices have entered. -/
lemma pot_le (h : Run p N S u v k C) (hD : 0 < p.D) (hg : p.g₁ ≤ p.g₀)
    (hroom : ∀ t < N, Room p (S t) (u t) (v t)) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : (p.g₁ : ℝ) ≤ ε * p.g₀) (h2 : (p.q : ℝ) ≤ ε * (p.Y * p.g₁)) {K : ℝ} (hK : 0 < K)
    {Q : Finset V} (hQ : ∀ x, Heavy p (S N) x → x ∈ Q) :
    pot K Q S N ≤ Q.card * (1 + (1 + ε) * (Real.exp (p.q / K) / K)) ^ (heavySet p (S N)).card := by
  set β := Real.exp (p.q / K) / K with hβ
  have hβ0 : 0 ≤ β := by positivity
  set x := (1 + ε) * β with hx
  have hx0 : 0 ≤ x := by positivity
  let G : ℕ → ℝ := fun n => Q.card + x * ∑ z ∈ heavySet p (S n), pot K Q S (entry p S z)
  -- `Φ ≤ G`
  have hΦ : ∀ n ≤ N, pot K Q S n ≤ G n := by
    intro n hn
    have a : ∀ m ≤ n, pot K Q S m ≤ Q.card + β * ∑ z ∈ Q, ∑ t ∈ range m,
        rise p S u v k t z * Real.exp ((S t).level (oth u v t z) / K) := by
      intro m
      induction m with
      | zero => intro _; simp [pot, h.level_start]
      | succ m ih =>
        intro hm
        have := h.pot_succ hK hQ (t := m) (by omega)
        simp_rw [sum_range_succ, sum_add_distrib, mul_add]
        linarith [ih (by omega)]
    refine (a n le_rfl).trans (add_le_add le_rfl ?_)
    rw [hx, mul_comm (1 + ε), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ0
    rw [mul_sum]
    have hsub : heavySet p (S n) ⊆ Q := fun z hz =>
      hQ z (h.heavy_mono hn le_rfl (mem_filter.1 hz).2)
    rw [← sum_subset hsub]
    · refine sum_le_sum fun z hz => ?_
      obtain ⟨e1, e2⟩ := h.entry_spec hD (mem_filter.1 hz).2
      exact h.charged_le hD hg hroom hε h1 h2 hK hQ hn (h.entry_le hD hn (mem_filter.1 hz).2) e2 e1
    · intro z _ hz
      refine sum_eq_zero fun t ht => ?_
      rw [mem_range] at ht
      by_contra hne
      have : rise p S u v k t z ≠ 0 := fun h0 => hne (by simp [h0])
      exact hz (mem_filter.2 ⟨mem_univ _,
        h.heavy_mono ht.le hn (rise_ne this).2.1⟩)
  -- growth of `G`
  have hG : ∀ n ≤ N, G n ≤ Q.card * (1 + x) ^ (heavySet p (S n)).card := by
    intro n
    induction n with
    | zero =>
      intro _
      have : heavySet p (S 0) = ∅ := by
        ext z; simp [heavySet, h.not_heavy_start hD z]
      simp [G, this]
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have hsub : heavySet p (S n) ⊆ heavySet p (S (n + 1)) := fun z hz =>
        mem_filter.2 ⟨mem_univ _, (h.turn n hn).heavy_mono (mem_filter.1 hz).2⟩
      set new := heavySet p (S (n + 1)) \ heavySet p (S n) with hnew
      have hcard : (heavySet p (S (n + 1))).card = new.card + (heavySet p (S n)).card := by
        rw [hnew, card_sdiff_add_card_eq_card hsub]
      have hstep : G (n + 1) = G n + x * (new.card * pot K Q S n) := by
        simp only [G]
        rw [← sum_sdiff hsub, ← hnew]
        have : ∑ z ∈ new, pot K Q S (entry p S z) = new.card * pot K Q S n := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun z hz => ?_
          rw [hnew, mem_sdiff] at hz
          rw [h.entry_eq (t := n) hn (fun hh => hz.2 (mem_filter.2 ⟨mem_univ _, hh⟩))
            (mem_filter.1 hz.1).2]
        rw [this]; ring
      have hG0 : 0 ≤ G n := (pot_nonneg K Q n).trans (hΦ n (by omega))
      have hb := one_add_mul_le_pow (a := x) (by linarith) new.card
      calc G (n + 1) ≤ G n + x * (new.card * G n) := by
            rw [hstep]; gcongr; exact hΦ n (by omega)
        _ = G n * (1 + new.card * x) := by ring
        _ ≤ G n * (1 + x) ^ new.card := mul_le_mul_of_nonneg_left hb hG0
        _ ≤ Q.card * (1 + x) ^ (heavySet p (S n)).card * (1 + x) ^ new.card := by gcongr
        _ = _ := by rw [hcard, pow_add]; ring
  exact (hΦ N le_rfl).trans (hG N le_rfl)

lemma level_light (h : Run p N S u v k C) {t : ℕ} (ht : t ≤ N) {x : V}
    (hx : ¬ (S t).swept x) : (S t).level x = 0 := by
  induction t with
  | zero => exact h.level_start x
  | succ t ih =>
    have hT := h.turn t ht
    have h0 : ¬ (S t).swept x := fun hh => hx (hT.swept_mono hh)
    have ih := ih (by omega) h0
    by_cases he : x = u t ∨ x = v t
    · rw [hT.level_end _ _ (ends_oth he), ih, ite_eq_right fun hr => h0 hr.2.1]
    · push Not at he
      rw [(hT.other x he.1 he.2).2.2, ih]

/-- **Stage (c), step 3 of the note.** In a run with room in every turn, every level is at most
`K log |Q| + (1 + ε) e^{q/K} |Q|`, where `Q` is the set of vertices that are heavy at the end. -/
theorem level_bound (h : Run p N S u v k C) (hD : 0 < p.D) (hg : p.g₁ ≤ p.g₀)
    (hroom : ∀ t < N, Room p (S t) (u t) (v t)) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : (p.g₁ : ℝ) ≤ ε * p.g₀) (h2 : (p.q : ℝ) ≤ ε * (p.Y * p.g₁)) {K : ℝ} (hK : 0 < K) (b : V) :
    ((S N).level b : ℝ) ≤ K * Real.log (heavySet p (S N)).card +
      (1 + ε) * Real.exp (p.q / K) * (heavySet p (S N)).card := by
  set Q := heavySet p (S N) with hQdef
  have hQ : ∀ x, Heavy p (S N) x → x ∈ Q := fun x hx => mem_filter.2 ⟨mem_univ _, hx⟩
  have hlog : 0 ≤ Real.log Q.card := Real.log_natCast_nonneg _
  by_cases hsw : (S N).swept b
  swap
  · rw [h.level_light le_rfl hsw]
    push_cast; positivity
  have hb : b ∈ Q := hQ b (h.swept_heavy le_rfl hsw)
  have hpos : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.2 ⟨b, hb⟩
  have a : Real.exp ((S N).level b / K) ≤ pot K Q S N :=
    single_le_sum (f := fun x => Real.exp ((S N).level x / K)) (fun _ _ => (Real.exp_pos _).le) hb
  have c := a.trans (h.pot_le hD hg hroom hε h1 h2 hK hQ)
  set x := (1 + ε) * (Real.exp (p.q / K) / K) with hx
  have hx0 : 0 ≤ x := by positivity
  have d := Real.log_le_log (Real.exp_pos _) c
  rw [Real.log_exp, Real.log_mul hpos.ne' (by positivity), Real.log_pow] at d
  have e : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  have f : ((S N).level b : ℝ) / K ≤ Real.log Q.card + Q.card * x := d.trans (by gcongr)
  rw [div_le_iff₀ hK] at f
  refine f.trans (le_of_eq ?_)
  rw [hx]; field_simp

/-! ### Stage (b): the loss count -/

lemma deg_end (h : Run p N S u v k C) {t : ℕ} (ht : t < N) {x y : V} (e : Ends (u t) (v t) x y) :
    deg (S (t + 1)).toPos x = deg (S t).toPos x + 1 := by
  have hT := h.turn t ht
  have hny : ¬ (S t).maker.Adj x y := by
    intro hm
    have : ∀ s ≤ N, ∀ a b, (S s).maker.Adj a b → ¬ (S s).free.Adj a b := by
      intro s
      induction s with
      | zero => intro _ a b hab; rw [h.maker_start] at hab; exact absurd hab (by simp)
      | succ s ih =>
        intro hs a b hab hf
        have hs' := h.turn s hs
        rcases (hs'.plain.maker_adj a b).1 hab with h1 | h1
        · exact ih (by omega) a b h1 (hs'.plain.free_le hf)
        · exact hs'.not_free h1 hf
    exact this t ht.le x y hm (hT.free e)
  unfold deg
  rw [← card_insert_of_notMem (a := y) (by simpa using hny)]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  rw [hT.plain.maker_adj]
  have hne := hT.ne
  unfold Ends at *
  constructor
  · rintro (h1 | h1)
    · exact Or.inr h1
    · left; rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
  · rintro (h1 | h1)
    · right; rw [h1]; exact e
    · exact Or.inl h1

/-- The heavy vertices whose pair with `b` is no longer free. -/
noncomputable def met (p : Params) (S : State V) (b : V) : Finset V :=
  univ.filter fun w => Heavy p S w ∧ ¬ S.free.Adj b w

/-- The loss of one turn at the heavy vertex `b`, against the growth of the five terms of step 2. -/
lemma loss_step (h : Run p N S u v k C) (hg : p.g₁ ≤ p.g₀) {t : ℕ} (ht : t < N)
    (hroom : Room p (S t) (u t) (v t)) {b y : V} (e : Ends (u t) (v t) b y)
    (hb : Heavy p (S t) b) :
    loss p (S t) (k t) b y + min ((S t).hh b) p.Y * p.q + (if (S t).swept b then p.q else 0) +
        (met p (S t) b).card + (S t).level b ≤
      p.g₀ + 1 + min ((S (t + 1)).hh b) p.Y * p.q + (if (S (t + 1)).swept b then p.q else 0) +
        (met p (S (t + 1)) b).card + (S (t + 1)).level b := by
  have hT := h.turn t ht
  have hs := hT.share b y e
  have hs' := hT.share y b e.symm
  have hmet : met p (S t) b ⊆ met p (S (t + 1)) b := fun w hw => by
    simp only [met, mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨hT.heavy_mono hw.1, fun hf => hw.2 (hT.plain.free_le hf)⟩
  have hmc := card_le_card hmet
  have hlq : loss p (S t) (k t) b y ≤ p.q := by unfold loss; omega
  have hlev := hT.level_end b y e
  have hhh := hT.hh_end b y e
  have hsw := hT.swept_end b y e
  have hswle : (if (S t).swept b then p.q else 0) ≤ (if (S (t + 1)).swept b then p.q else 0) := by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hT.swept_mono h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  have hhle : min ((S t).hh b) p.Y * p.q ≤ min ((S (t + 1)).hh b) p.Y * p.q := by
    refine Nat.mul_le_mul_right _ (min_le_min ?_ le_rfl)
    rw [hhh]; exact Nat.le_add_right _ _
  have hle : (S t).level b ≤ (S (t + 1)).level b := by rw [hlev]; exact Nat.le_add_right _ _
  by_cases hy : Heavy p (S t) y
  swap
  · -- case 2
    have := hs.one hb hy
    have : loss p (S t) (k t) b y ≤ p.g₀ := by
      unfold loss; rw [this]; split_ifs <;> omega
    omega
  by_cases yb : Young p (S t) b
  · -- `b` is young
    have : min ((S (t + 1)).hh b) p.Y * p.q = min ((S t).hh b) p.Y * p.q + p.q := by
      rw [hhh, ite_eq_left ⟨hb, hy⟩]
      unfold Young at yb
      rw [min_eq_left (by omega), min_eq_left (by omega)]; ring
    omega
  have htot := hs.total hb hy
  by_cases hsweep : Sweep p (S t) (S (t + 1)) b y
  · by_cases h1 : (S t).swept b
    · -- a later sweep
      rw [ite_eq_left ⟨hsweep, h1, yb⟩] at hlev
      have : loss p (S t) (k t) b y ≤ k t y := by unfold loss; omega
      omega
    · -- the first sweep
      have h2 : (S (t + 1)).swept b := hsw.2 (Or.inr hsweep)
      rw [ite_eq_right h1, ite_eq_left h2]
      omega
  · -- not a sweep: all claims at `b` hit heavy vertices
    have : ∃ w, (S (t + 1)).free.Adj b w ∧ Heavy p (S (t + 1)) w := by
      by_contra hc
      push Not at hc
      exact hsweep ⟨hb, hy, hc⟩
    obtain ⟨w, hw, hw'⟩ := this
    obtain ⟨hc, hall⟩ := hT.claims_heavy e hw' hw
    have hsub : met p (S t) b ∪ C t b ⊆ met p (S (t + 1)) b := by
      refine union_subset hmet fun a ha => ?_
      simp only [met, mem_filter, mem_univ, true_and]
      exact ⟨(hall a ha).1, hT.closed b y e a ha⟩
    have hdis : Disjoint (met p (S t) b) (C t b) := by
      rw [disjoint_left]
      intro a ha ha'
      simp only [met, mem_filter, mem_univ, true_and] at ha
      exact ha.2 (mem_partners.1 ((hT.claims b y e).sub ha')).1
    have := card_le_card hsub
    rw [card_union_of_disjoint hdis, hc] at this
    have hl : loss p (S t) (k t) b y ≤ k t b + 1 := by
      by_cases yy : Young p (S t) y
      · have a := hs'.young hy hb yy yb
        have b' := h.g₁_le hg ht hroom e hb hy
        unfold loss; omega
      · have := hs.half hb hy (by tauto)
        unfold loss; omega
    omega

/-- **Stage (b), step 2 of the note.** The losses of `b` over its heavy turns add up to at most
`d (g₀ + 1) + (Y + 1) q + |Q| + P(b)`, where `d` is the degree of `b` at the end and `Q` the set of
vertices that are heavy at the end. -/
theorem totalLoss_le (h : Run p N S u v k C) (hg : p.g₁ ≤ p.g₀)
    (hroom : ∀ t < N, Room p (S t) (u t) (v t)) (b : V) :
    totalLoss p N S u v k b ≤ deg (S N).toPos b * (p.g₀ + 1) + (p.Y + 1) * p.q +
      (heavySet p (S N)).card + (S N).level b := by
  have key : ∀ n ≤ N, totalLoss p n S u v k b ≤ deg (S n).toPos b * (p.g₀ + 1) +
      min ((S n).hh b) p.Y * p.q + (if (S n).swept b then p.q else 0) + (met p (S n) b).card +
      (S n).level b := by
    intro n
    induction n with
    | zero => intro _; simp [totalLoss]
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have hT := h.turn n hn
      have hmc : (met p (S n) b).card ≤ (met p (S (n + 1)) b).card := by
        refine card_le_card fun w hw => ?_
        simp only [met, mem_filter, mem_univ, true_and] at hw ⊢
        exact ⟨hT.heavy_mono hw.1, fun hf => hw.2 (hT.plain.free_le hf)⟩
      unfold totalLoss at ih ⊢
      rw [sum_range_succ]
      by_cases he : b = u n ∨ b = v n
      · have e := ends_oth he
        have hd := h.deg_end hn e
        rw [hd, add_mul, one_mul]
        by_cases hb : Heavy p (S n) b
        · have st := h.loss_step hg hn (hroom n hn) e hb
          have : ((if b = u n then loss p (S n) (k n) b (v n) else 0) +
              if b = v n then loss p (S n) (k n) b (u n) else 0) =
              loss p (S n) (k n) b (oth u v n b) := by
            have := hT.ne
            unfold oth
            by_cases h1 : b = u n
            · have h2 : b ≠ v n := by rw [h1]; exact this
              rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
            · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left (he.resolve_left h1), zero_add]
          rw [ite_eq_left hb, this]
          omega
        · rw [ite_eq_right hb]
          have h1 : ¬ (S n).swept b := fun hh => hb (h.swept_heavy (by omega) hh)
          have h2 := hT.hh_end _ _ e
          rw [ite_eq_right fun hh => hb hh.1, add_zero] at h2
          have h3 : (S n).level b ≤ (S (n + 1)).level b := by
            rw [hT.level_end _ _ e]; exact Nat.le_add_right _ _
          rw [ite_eq_right h1] at ih
          rw [h2, add_zero]
          omega
      · push Not at he
        obtain ⟨h1, h2, h3⟩ := hT.other b he.1 he.2
        have hd : deg (S (n + 1)).toPos b = deg (S n).toPos b := by
          unfold deg
          congr 1
          ext w
          simp only [mem_filter, mem_univ, true_and]
          rw [hT.plain.maker_adj]
          unfold Ends
          tauto
        rw [ite_eq_right he.1, ite_eq_right he.2, hd, h1, h3, if_congr h2 rfl rfl]
        split_ifs at ih ⊢ <;> omega
  refine (key N le_rfl).trans ?_
  have h1 : (met p (S N) b).card ≤ (heavySet p (S N)).card := by
    refine card_le_card fun w hw => ?_
    simp only [met, heavySet, mem_filter, mem_univ, true_and] at hw ⊢
    exact hw.1
  have h2 : min ((S N).hh b) p.Y * p.q ≤ p.Y * p.q := Nat.mul_le_mul_right _ (min_le_right _ _)
  have h3 : (if (S N).swept b then p.q else 0) ≤ p.q := by split_ifs <;> omega
  rw [add_mul p.Y 1, one_mul]
  omega

end Run

/-! ### The rule can be followed -/

/-- The `k` members of `R` with the largest keys, or all of `R` if it has fewer. -/
lemma exists_top (R : Finset V) (key : V → ℕ) (k : ℕ) :
    ∃ C ⊆ R, C.card ≤ k ∧ (C.card = k ∨ C = R) ∧ ∀ w ∈ C, ∀ w' ∈ R, w' ∉ C → key w' ≤ key w := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨C, hC, h1, h2, h3⟩ := ih
    by_cases hR : C = R
    · exact ⟨C, hC, by omega, Or.inr hR, h3⟩
    have hne : (R \ C).Nonempty := by
      rw [sdiff_nonempty]; exact fun h => hR (hC.antisymm h)
    obtain ⟨m, hm, hmax⟩ := exists_max_image (R \ C) key hne
    rw [mem_sdiff] at hm
    have hcard : (insert m C).card = k + 1 := by
      rw [card_insert_of_notMem hm.2, h2.resolve_right hR]
    refine ⟨insert m C, insert_subset hm.1 hC, hcard.le, Or.inl hcard, ?_⟩
    intro w hw w' hw' hn
    rw [mem_insert, not_or] at hn
    rcases mem_insert.1 hw with rfl | hw
    · exact hmax w' (mem_sdiff.2 ⟨hw', hn.2⟩)
    · exact h3 w hw w' hw' hn.2

/-- Shares as the rule asks for exist, and they add up to at most `c`. -/
lemma exists_shares (S S' : State V) {c : ℕ} (hg : p.g₁ ≤ p.g₀) (hc : 2 * p.g₀ ≤ c) (u v : V) :
    ∃ a b, a + b ≤ c ∧ Share p S S' c u v a b ∧ Share p S S' c v u b a := by
  by_cases hu : Heavy p S u <;> by_cases hv : Heavy p S v
  · by_cases yu : Young p S u <;> by_cases yv : Young p S v
    · refine ⟨c / 2, c - c / 2, by omega, ?_, ?_⟩ <;> constructor <;> intros <;>
        first | omega | tauto
    · refine ⟨p.g₁, c - p.g₁, by omega, ?_, ?_⟩ <;> constructor <;> intros <;>
        first | omega | tauto
    · refine ⟨c - p.g₁, p.g₁, by omega, ?_, ?_⟩ <;> constructor <;> intros <;>
        first | omega | tauto
    · refine ⟨c / 2, c - c / 2, by omega, ?_, ?_⟩ <;> constructor <;> intros <;>
        first | omega | tauto
  · refine ⟨c - if Heavy p S' v then p.g₀ else 0, if Heavy p S' v then p.g₀ else 0,
      by split_ifs <;> omega, ?_, ?_⟩ <;> constructor <;> intros <;> first | rfl | tauto
  · refine ⟨if Heavy p S' u then p.g₀ else 0, c - if Heavy p S' u then p.g₀ else 0,
      by split_ifs <;> omega, ?_, ?_⟩ <;> constructor <;> intros <;> first | rfl | tauto
  · refine ⟨if Heavy p S' u then p.g₀ else 0, if Heavy p S' v then p.g₀ else 0,
      by split_ifs <;> omega, ?_, ?_⟩ <;> constructor <;> intros <;> first | rfl | tauto

/-- **The rule can always be followed while there is room:** for every free pair `uv` that Maker takes
there is a legal turn. So the theorems about runs aren't empty. -/
theorem exists_turn (S : State V) {u v : V} (huv : S.free.Adj u v) (hg : p.g₁ ≤ p.g₀)
    (hroom : Room p S u v) : ∃ S' k C, Turn p S S' u v k C := by
  have hne : u ≠ v := huv.ne
  let M := S.maker ⊔ SimpleGraph.edge u v
  let H' : V → Prop := fun x => p.D ≤ deg (⟨M, S.free⟩ : Pos V) x
  let c := p.q - numThreats S.toPos u v
  have hc : 2 * p.g₀ ≤ c := by unfold Room at hroom; simp only [c]; omega
  let S₁ : State V := { S with maker := M }
  obtain ⟨a, b, hk, hsu, hsv⟩ := exists_shares S S₁ hg hc u v
  obtain ⟨k, ku, kv⟩ : ∃ k : V → ℕ, k u = a ∧ k v = b :=
    ⟨fun x => if x = u then a else b, by simp, by simp [hne.symm]⟩
  rw [← ku, ← kv] at hk hsu hsv
  let key : V → ℕ := fun w => if H' w then S.level w + 1 else 0
  choose top t1 t2 t3 t4 using fun (R : Finset V) (j : ℕ) => exists_top R key j
  let C : V → Finset V := fun x =>
    if x = u then top (partners S.toPos u v) (k u) else top (partners S.toPos v u) (k v)
  have hC : ∀ x y, Ends u v x y → C x = top (partners S.toPos x y) (k x) := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [C]
    · simp [C, hne.symm]
  let closedAt : V → V → Finset V := fun x y => threats S.toPos x y ∪ C x
  let E : Set (Sym2 V) := {s(u, v)} ∪ ((closedAt u v).image (fun w => s(u, w)) : Finset (Sym2 V)) ∪
    ((closedAt v u).image (fun w => s(v, w)) : Finset (Sym2 V))
  let F := S.free.deleteEdges E
  have hF : ∀ x y, Ends u v x y → ∀ w ∈ closedAt x y, ¬ F.Adj x w := by
    intro x y e w hw hf
    refine (SimpleGraph.deleteEdges_adj.1 hf).2 ?_
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inr (mem_coe.2 (mem_image_of_mem _ hw)))
    · exact Or.inr (mem_coe.2 (mem_image_of_mem _ hw))
  let S₀ : State V := { maker := M, free := F, level := S.level, hh := S.hh, swept := S.swept }
  let Sw : V → V → Prop := fun x y => Sweep p S S₀ x y
  let o : V → V := fun x => if x = u then v else u
  let isE : V → Prop := fun x => x = u ∨ x = v
  let S' : State V :=
    { maker := M
      free := F
      level := fun x => S.level x + if isE x ∧ Rises p S S₀ x (o x) then k (o x) else 0
      hh := fun x => S.hh x + if isE x ∧ Heavy p S u ∧ Heavy p S v then 1 else 0
      swept := fun x => S.swept x ∨ (isE x ∧ Sw x (o x)) }
  have ho : ∀ x y, Ends u v x y → o x = y ∧ isE x := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [o, isE]
    · simp [o, isE, hne.symm]
  have hT : ∀ x y, Ends u v x y → numThreats S.toPos x y = numThreats S.toPos u v := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact numThreats_comm _ _ _
  refine ⟨S', k, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the plain turn
    refine ⟨huv, rfl, SimpleGraph.deleteEdges_le _, ?_, ?_⟩
    · intro hf
      exact (SimpleGraph.deleteEdges_adj.1 hf).2 (Or.inl (Or.inl rfl))
    · have hsub : breakerClaims S.toPos S'.toPos u v ⊆
          (closedAt u v).image (fun w => s(u, w)) ∪ (closedAt v u).image (fun w => s(v, w)) := by
        intro e he
        simp only [breakerClaims, mem_filter, mem_univ, true_and] at he
        obtain ⟨h1, h2, h3⟩ := he
        have h2 : ¬ (e ∈ S.free.edgeSet ∧ e ∉ E) := by
          intro hh; apply h2
          change e ∈ (S.free.deleteEdges E).edgeSet
          rw [SimpleGraph.edgeSet_deleteEdges]; exact hh
        have h4 : e ∈ E := by by_contra hh; exact h2 ⟨h1, hh⟩
        rw [mem_union]
        rcases h4 with (h4 | h4) | h4
        · exact absurd h4 h3
        · exact Or.inl (by exact_mod_cast h4)
        · exact Or.inr (by exact_mod_cast h4)
      have hcl : ∀ x y, Ends u v x y → (closedAt x y).card ≤ (threats S.toPos x y).card + k x := by
        intro x y e
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        rw [hC x y e]; exact t2 _ _
      have a := hcl u v (ends_left _ _)
      have b := hcl v u (ends_right _ _)
      have hq : numThreats S.toPos u v ≤ p.q := by unfold Room at hroom; omega
      calc _ ≤ _ := card_le_card hsub
        _ ≤ _ := card_union_le _ _
        _ ≤ (closedAt u v).card + (closedAt v u).card := add_le_add card_image_le card_image_le
        _ ≤ numThreats S.toPos u v + (k u + k v) := by unfold numThreats; omega
        _ ≤ p.q := by simp only [c] at hk; omega
  · intro x y e w hw
    exact hF x y e w (mem_union_left _ hw)
  · -- shares
    intro x y e
    rw [hT x y e]
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hsu.total, hsu.young, hsu.half, hsu.one, hsu.light⟩
    · exact ⟨hsv.total, hsv.young, hsv.half, hsv.one, hsv.light⟩
  · -- claims
    intro x y e
    rw [hC x y e]
    refine ⟨t1 _ _, t2 _ _, t3 _ _, ?_⟩
    intro w hw w' hw' hn hh
    have := t4 _ _ w hw w' hw' hn
    have hh : H' w' := hh
    simp only [key, ite_eq_left hh] at this
    by_cases h1 : H' w
    · rw [ite_eq_left h1] at this
      exact ⟨h1, by omega⟩
    · rw [ite_eq_right h1] at this; omega
  · intro x y e w hw
    exact hF x y e w (mem_union_right _ hw)
  · intro x y e
    have : (Heavy p S u ∧ Heavy p S v) ↔ (Heavy p S x ∧ Heavy p S y) := by
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact and_comm
    simp only [S', (ho x y e).2, true_and, this]
  · intro x y e
    simp only [S', (ho x y e).2, (ho x y e).1, true_and]
    exact Iff.rfl
  · intro x y e
    simp only [S', (ho x y e).2, (ho x y e).1, true_and]
    rfl
  · intro w h1 h2
    simp [S', isE, h1, h2]

/-- The parameters of the note, `g₀ = ⌊q/L⌋`, `g₁ = ⌊q/L²⌋`, `Y = L³`, meet the numerical conditions
of `Run.level_bound` with `ε = 2/L`, as soon as `q ≥ L²`. -/
theorem note_params {q L : ℕ} (hL : 0 < L) (hq : L ^ 2 ≤ q) :
    q / L ^ 2 ≤ q / L ∧ ((q / L ^ 2 : ℕ) : ℝ) ≤ 2 / L * (q / L : ℕ) ∧
      (q : ℝ) ≤ 2 / L * ((L ^ 3 : ℕ) * (q / L ^ 2 : ℕ)) := by
  have h0 : q / L ^ 2 = q / L / L := by rw [pow_two, Nat.div_div_eq_div_mul]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨by rw [h0]; exact Nat.div_le_self _ _, ?_, ?_⟩
  · have : q / L ^ 2 * L ≤ q / L := by rw [h0]; exact Nat.div_mul_le_self _ _
    have : ((q / L ^ 2 : ℕ) : ℝ) * L ≤ (q / L : ℕ) := by exact_mod_cast this
    rw [div_mul_eq_mul_div, le_div_iff₀ hL']
    linarith [Nat.cast_nonneg (α := ℝ) (q / L)]
  · have h1 : 1 ≤ q / L ^ 2 := (Nat.one_le_div_iff (by positivity)).2 hq
    have h2 : q < L ^ 2 * (q / L ^ 2 + 1) := by
      have := Nat.lt_mul_div_succ q (show 0 < L ^ 2 by positivity)
      simpa using this
    have h3 : q ≤ 2 * (L ^ 2 * (q / L ^ 2)) := by nlinarith [Nat.mul_le_mul_left (L ^ 2) h1]
    have h4 : (q : ℝ) ≤ 2 * (L ^ 2 * (q / L ^ 2 : ℕ)) := by exact_mod_cast h3
    refine h4.trans (le_of_eq ?_)
    push_cast
    field_simp

end SmallHeavy
