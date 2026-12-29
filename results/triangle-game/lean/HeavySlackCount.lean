import HeavySlack

/-!
# Counting claims and heavy vertices
(section 1, step 4), in finite form

* `Run.star`: step 2, the star bound in summed form.
* `Run.untidy_spend`: step 3, what an untidy vertex can spend.
* `Run.threats_tidy`: inequality (5).
* `Run.good`: step 4, the induction. Under two numerical conditions on the parameters, `Good` holds
  after every turn.
* `Good.threats_le`: then `T ≤ q` on every free pair.
-/

namespace HeavySlack

open Finset SmallHeavy
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {p : Params}

/-- The partners that `w` loses to claims in a turn: free after the threats, not free at the end. -/
noncomputable def lost (F F' : SimpleGraph V) (w : V) : Finset V :=
  univ.filter fun x => F.Adj w x ∧ ¬ F'.Adj w x

lemma mem_lost {F F' : SimpleGraph V} {w x : V} : x ∈ lost F F' w ↔ F.Adj w x ∧ ¬ F'.Adj w x := by
  simp [lost]

namespace Greedy

variable {l : ℝ} {H : V → Prop} {c : ℕ} {B B' : Board V}

/-- Each claim at `w` lowers its level by `1`. -/
lemma level_eq (h : Greedy l H c B B') (w : V) :
    B'.level w = B.level w - (lost B.free B'.free w).card := by
  induction h with
  | done => simp [lost]
  | skip => simp [lost]
  | @step c B B' x y hxy hx _ rest ih =>
    rw [ih]
    have hle := rest.free_le
    by_cases hw : w = x ∨ w = y
    · obtain ⟨z, hz, hwz⟩ : ∃ z, s(w, z) = s(x, y) ∧ B.free.Adj w z := by
        rcases hw with rfl | rfl
        · exact ⟨y, rfl, hxy⟩
        · exact ⟨x, Sym2.eq_swap, hxy.symm⟩
      have : lost B.free B'.free w = insert z (lost (B.claim x y).free B'.free w) := by
        ext a
        rw [mem_insert, mem_lost, mem_lost, claim_adj, ← hz]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases ha : a = z
          · exact Or.inl ha
          · exact Or.inr ⟨⟨h1, fun h => ha (Sym2.congr_right.1 h)⟩, h2⟩
        · rintro (rfl | ⟨⟨h1, -⟩, h2⟩)
          · exact ⟨hwz, fun hf => ((claim_adj _ x y _ _).1 (hle hf)).2 hz⟩
          · exact ⟨h1, h2⟩
      rw [this, card_insert_of_notMem]
      · simp only [Board.claim, ite_eq_left hw]; push_cast; ring
      · rw [mem_lost, claim_adj]; exact fun h => h.1.2 hz
    · have : lost B.free B'.free w = lost (B.claim x y).free B'.free w := by
        ext a
        rw [mem_lost, mem_lost, claim_adj]
        have : s(w, a) ≠ s(x, y) := by
          intro h
          rcases Sym2.eq_iff.1 h with h | h
          · exact hw (Or.inl h.1)
          · exact hw (Or.inr h.1)
        tauto
      rw [this]
      simp only [Board.claim, ite_eq_right hw]

/-- A claim at a light vertex hits a heavy one, and so does a claim at a vertex that still has a free
heavy partner in the end. -/
lemma lost_heavy (h : Greedy l H c B B') {w x : V} (hx : x ∈ lost B.free B'.free w)
    (hw : H w → ∃ z, B'.free.Adj w z ∧ H z) : H x := by
  induction h with
  | done => rw [mem_lost] at hx; exact absurd hx.1 hx.2
  | skip => rw [mem_lost] at hx; exact absurd hx.1 hx.2
  | @step c B B' a b hab ha hmax rest ih =>
    by_cases he : s(w, x) = s(a, b)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨z, hz, hHz⟩ := hw ha
        by_contra hc
        have h1 := hmax w z ((claim_adj _ w x w z).1 (rest.free_le hz)).1
        unfold weight at h1
        rw [ite_eq_left ha, ite_eq_left hHz, ite_eq_right hc] at h1
        have := Real.exp_pos (l * B.level z)
        linarith
      · exact ha
    · refine ih ?_ hw
      rw [mem_lost] at hx ⊢
      exact ⟨(claim_adj _ a b w x).2 ⟨hx.1, he⟩, hx.2⟩

end Greedy

/-! ### One turn at one vertex -/

/-- The vertices that aren't free partners of `w` (`w` itself is one of them). -/
noncomputable def shut (S : State V) (w : V) : Finset V := univ.filter fun x => ¬ S.free.Adj w x

/-- The heavy ones among them. -/
noncomputable def met (p : Params) (S : State V) (w : V) : Finset V :=
  univ.filter fun x => Heavy p S x ∧ ¬ S.free.Adj w x

namespace Turn

variable {S S' : State V} {u v : V}

lemma deg_other (h : Turn p S S' u v) {w : V} (hu : w ≠ u) (hv : w ≠ v) :
    deg S'.toPos w = deg S.toPos w := by
  unfold deg
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  rw [h.plain.maker_adj]
  unfold Ends
  tauto

/-- The levels fall by no more than the claims at the vertex, unless both ends are heavy and `w` is
an end. -/
lemma level_ge (h : Turn p S S' u v) {w : V}
    (hw : ¬ ((w = u ∨ w = v) ∧ Heavy p S u ∧ Heavy p S v)) :
    S.level w ≤ S'.level w + (lost (afterThreats S u v) S'.free w).card := by
  have hone : ∀ b z, Ends u v b z → Heavy p S b → ¬ Heavy p S z →
      S.level w ≤ S'.level w + (lost (afterThreats S u v) S'.free w).card := by
    intro b z e hb hz
    obtain ⟨C, h1, -, -, -, h5, h6⟩ := h.hl b z e hb hz
    rw [h6]
    split_ifs with hc
    · have : b ∈ lost (afterThreats S u v) S'.free w := by
        rw [mem_lost, h5]
        exact ⟨(h1 w hc.1).symm, fun hh => hh.2.2 ⟨rfl, hc.1⟩⟩
      have := card_pos.2 ⟨b, this⟩
      omega
    · omega
  by_cases hu : Heavy p S u <;> by_cases hv : Heavy p S v
  · have := (h.hh hu hv).level_eq w
    simp only at this
    rw [ite_eq_right fun hh => hw ⟨hh, hu, hv⟩] at this
    omega
  · exact hone u v (ends_left _ _) hu hv
  · exact hone v u (ends_right _ _) hv hu
  · rw [(h.ll hu hv).2]; omega

/-- Both ends heavy: the level of an end changes by `c - e` minus the claims at it. -/
lemma level_hh (h : Turn p S S' u v) {w z : V} (e : Ends u v w z) (hw : Heavy p S w)
    (hz : Heavy p S z) : S'.level w = S.level w + (left p S u v - p.e : ℤ) -
      (lost (afterThreats S u v) S'.free w).card := by
  have huv : Heavy p S u ∧ Heavy p S v := by
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hw, hz⟩
    · exact ⟨hz, hw⟩
  have := (h.hh huv.1 huv.2).level_eq w
  simp only at this
  rw [ite_eq_left (e.elim (fun a => Or.inl a.1) fun a => Or.inr a.1)] at this
  exact this

/-- Only the end `w` heavy, and `w` alive after the turn: all `c` claims are at `w`, and its level
doesn't change. -/
lemma level_hl (h : Turn p S S' u v) {w z : V} (e : Ends u v w z) (hw : Heavy p S w)
    (hz : ¬ Heavy p S z) {x : V} (hx : S'.free.Adj w x) :
    S'.level w = S.level w ∧ (lost (afterThreats S u v) S'.free w).card = left p S u v := by
  obtain ⟨C, h1, -, h3, -, h5, h6⟩ := h.hl w z e hw hz
  have hwC : w ∉ C := fun hc => (h1 w hc).ne rfl
  refine ⟨by rw [h6, ite_eq_right fun hh => hwC hh.1], ?_⟩
  have hC : lost (afterThreats S u v) S'.free w = C := by
    ext a
    rw [mem_lost, h5]
    constructor
    · intro hh
      by_contra hc
      exact hh.2 ⟨hh.1, fun h => hc h.2, fun h => hwC h.2⟩
    · exact fun hh => ⟨h1 a hh, fun hc => hc.2.1 ⟨rfl, hh⟩⟩
  rw [hC]
  refine h3.resolve_right fun hall => ?_
  have := (h5 w x).1 hx
  exact this.2.1 ⟨rfl, hall x this.1⟩

/-- All claims at `w` hit heavy vertices, if `w` is light or still has a free heavy partner. -/
lemma lost_heavy (h : Turn p S S' u v) {w x : V}
    (hx : x ∈ lost (afterThreats S u v) S'.free w)
    (hw : Heavy p S w → ∃ z, S'.free.Adj w z ∧ Heavy p S z) : Heavy p S x := by
  have hone : ∀ b z, Ends u v b z → Heavy p S b → ¬ Heavy p S z → Heavy p S x := by
    intro b z e hb hz
    obtain ⟨C, h1, -, -, h4, h5, -⟩ := h.hl b z e hb hz
    rw [mem_lost, h5] at hx
    have hc : (w = b ∧ x ∈ C) ∨ (x = b ∧ w ∈ C) := by
      by_contra hc
      exact hx.2 ⟨hx.1, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
    rcases hc with ⟨rfl, hxC⟩ | ⟨rfl, -⟩
    · obtain ⟨y, hy, hHy⟩ := hw hb
      have hy' := (h5 w y).1 hy
      exact h4 x hxC y hy'.1 (fun hyC => hy'.2.1 ⟨rfl, hyC⟩) hHy
    · exact hb
  by_cases hu : Heavy p S u <;> by_cases hv : Heavy p S v
  · exact (h.hh hu hv).lost_heavy hx hw
  · exact hone u v (ends_left _ _) hu hv
  · exact hone v u (ends_right _ _) hv hu
  · rw [(h.ll hu hv).1, mem_lost] at hx
    exact absurd hx.1 hx.2

/-- The same if the free heavy partner became heavy only by this turn. -/
lemma lost_heavy' (h : Turn p S S' u v) {w x : V}
    (hx : x ∈ lost (afterThreats S u v) S'.free w)
    (hw : Heavy p S w → ∃ z, S'.free.Adj w z ∧ Heavy p S' z) : Heavy p S x := by
  by_cases h0 : Heavy p S w → ∃ z, S'.free.Adj w z ∧ Heavy p S z
  · exact h.lost_heavy hx h0
  push Not at h0
  obtain ⟨hHw, hno⟩ := h0
  obtain ⟨z, hz, hz'⟩ := hw hHw
  have hzl := hno z hz
  have hzend : z = u ∨ z = v := by
    by_contra hc
    push Not at hc
    apply hzl
    unfold Heavy at hz' ⊢
    rwa [h.deg_other hc.1 hc.2] at hz'
  have hadj := afterThreats_adj (h.closes.1 hz)
  have hwend : ¬ (w = u ∨ w = v) := by
    intro hc
    apply hadj.2.1
    have hne := hz.ne
    rcases hc with rfl | rfl <;> rcases hzend with rfl | rfl
    · exact absurd rfl hne
    · exact ends_left _ _
    · exact ends_right _ _
    · exact absurd rfl hne
  push Not at hwend
  have hone : ∀ b z, Ends u v b z → Heavy p S b → ¬ Heavy p S z → Heavy p S x := by
    intro b z e hb hz
    obtain ⟨C, h1, -, -, h4, h5, -⟩ := h.hl b z e hb hz
    rw [mem_lost, h5] at hx
    have hwb : w ≠ b := by
      rcases e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hwend.1
      · exact hwend.2
    by_contra hc
    exact hx.2 ⟨hx.1, fun h => hwb h.1, fun h => hc (h.1 ▸ hb)⟩
  by_cases hu : Heavy p S u <;> by_cases hv : Heavy p S v
  · exact absurd (hzend.elim (fun e => e ▸ hu) fun e => e ▸ hv) hzl
  · exact hone u v (ends_left _ _) hu hv
  · exact hone v u (ends_right _ _) hv hu
  · rw [(h.ll hu hv).1, mem_lost] at hx
    exact absurd hx.1 hx.2

/-- The pairs closed at `w` in a turn by claims. -/
lemma shut_other (h : Turn p S S' u v) (w : V) :
    (shut S w).card + (lost (afterThreats S u v) S'.free w).card ≤ (shut S' w).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card fun x hx => ?_
    simp only [shut, mem_union, mem_filter, mem_univ, true_and, mem_lost] at hx ⊢
    exact hx.elim (fun a b => a (h.plain.free_le b)) fun a => a.2
  · rw [disjoint_left]
    intro x hx hx'
    simp only [shut, mem_filter, mem_univ, true_and, mem_lost] at hx hx'
    exact hx hx'.1.1

/-- The pairs closed at an end `w`: Maker's pair, the threats at `w`, the claims at `w`. -/
lemma shut_end (h : Turn p S S' u v) {w z : V} (e : Ends u v w z) :
    (shut S w).card + 1 + (threats S.toPos w z).card +
      (lost (afterThreats S u v) S'.free w).card ≤ (shut S' w).card := by
  have hfree : S.free.Adj w z := by
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.free_uv
    · exact h.free_uv.symm
  have h1 : (shut S w ∪ {z} ∪ threats S.toPos w z ∪ lost (afterThreats S u v) S'.free w).card =
      (shut S w).card + 1 + (threats S.toPos w z).card +
        (lost (afterThreats S u v) S'.free w).card := by
    rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, card_singleton]
    · rw [disjoint_singleton_right]
      simp [shut, hfree]
    · rw [disjoint_left]
      intro x hx hx'
      rw [mem_threats] at hx'
      simp only [shut, mem_union, mem_filter, mem_univ, true_and, mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hx hx'.2
      · exact hx'.1.ne rfl
    · rw [disjoint_left]
      intro x hx hx'
      have hl := afterThreats_adj (mem_lost.1 hx').1
      simp only [shut, mem_union, mem_filter, mem_univ, true_and, mem_singleton] at hx
      rcases hx with (hx | rfl) | hx
      · exact hx hl.1
      · exact hl.2.1 e
      · exact hl.2.2 z e hx
  rw [← h1]
  refine card_le_card fun x hx => ?_
  simp only [mem_union, mem_singleton, mem_lost] at hx
  simp only [shut, mem_filter, mem_univ, true_and] at hx ⊢
  rcases hx with ((hx | rfl) | hx) | hx
  · exact fun hf => hx (h.plain.free_le hf)
  · exact fun hf => (afterThreats_adj (h.closes.1 hf)).2.1 e
  · exact h.answered w z e x hx
  · exact hx.2

lemma met_le (h : Turn p S S' u v) {w : V}
    (hw : Heavy p S w → ∃ z, S'.free.Adj w z ∧ Heavy p S' z) :
    (met p S w).card + (lost (afterThreats S u v) S'.free w).card ≤ (met p S' w).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card fun x hx => ?_
    rw [mem_union] at hx
    simp only [met, mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with hx | hx
    · exact ⟨h.heavy_mono hx.1, fun hf => hx.2 (h.plain.free_le hf)⟩
    · exact ⟨h.heavy_mono (h.lost_heavy' hx hw), (mem_lost.1 hx).2⟩
  · rw [disjoint_left]
    intro x hx hx'
    simp only [met, mem_filter, mem_univ, true_and] at hx
    exact hx.2 (mem_lost.1 hx').1.1

lemma free_end (h : Turn p S S' u v) {w z : V} (e : Ends u v w z) : S.free.Adj w z := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.free_uv
  · exact h.free_uv.symm

lemma numThreats_end (_ : Turn p S S' u v) {w z : V} (e : Ends u v w z) :
    numThreats S.toPos u v = (threats S.toPos w z).card + (threats S.toPos z w).card := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [numThreats_comm]; rfl

/-- After the threats, `c` claims are left; with the threats at `w` they are at least `q - d_w`. -/
lemma left_ge (h : Turn p S S' u v) {w z : V} (e : Ends u v w z) :
    p.q ≤ left p S u v + (threats S.toPos w z).card + deg S.toPos w := by
  have hT : numThreats S.toPos u v = (threats S.toPos w z).card + (threats S.toPos z w).card := by
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [numThreats_comm]; rfl
  have h1 : (threats S.toPos z w).card ≤ deg S.toPos w := by
    refine card_le_card fun x hx => ?_
    simpa using (mem_threats.1 hx).1
  have := h.enough
  unfold left
  omega

end Turn

/-! ### Runs -/

/-- `w` is tidy before turn `t`: at some time up to then it was heavy and had no free heavy
partner. -/
def Tidy (p : Params) (S : ℕ → State V) (t : ℕ) (w : V) : Prop :=
  ∃ s ≤ t, Heavy p (S s) w ∧ ∀ x, (S s).free.Adj w x → ¬ Heavy p (S s) x

/-- The other end of turn `s`. -/
noncomputable def oth (u v : ℕ → V) (s : ℕ) (w : V) : V := if w = u s then v s else u s

/-- `w` is an end of turn `s` and was heavy before it. -/
def At (p : Params) (S : ℕ → State V) (u v : ℕ → V) (s : ℕ) (w : V) : Prop :=
  (w = u s ∨ w = v s) ∧ Heavy p (S s) w

/-- The sum of `c` over the turns of `w` before `t` in which it was heavy. -/
noncomputable def spend (p : Params) (S : ℕ → State V) (u v : ℕ → V) (t : ℕ) (w : V) : ℕ :=
  ∑ s ∈ range t, if At p S u v s w then left p (S s) (u s) (v s) else 0

/-- Type A: turns of the heavy `w` before `t` with a partner that was light or untidy. -/
noncomputable def numA (p : Params) (S : ℕ → State V) (u v : ℕ → V) (t : ℕ) (w : V) : ℕ :=
  ∑ s ∈ range t, if At p S u v s w ∧ ¬ Tidy p S s (oth u v s w) then 1 else 0

/-- Type B: turns of the heavy `w` before `t` with a tidy partner. -/
noncomputable def numB (p : Params) (S : ℕ → State V) (u v : ℕ → V) (t : ℕ) (w : V) : ℕ :=
  ∑ s ∈ range t, if At p S u v s w ∧ Tidy p S s (oth u v s w) then 1 else 0

lemma ends_oth {u v : ℕ → V} {s : ℕ} {w : V} (hw : w = u s ∨ w = v s) :
    Ends (u s) (v s) w (oth u v s w) := by
  unfold oth Ends
  split_ifs with h1
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr ⟨hw.resolve_left h1, rfl⟩

namespace Run

variable {N : ℕ} {S : ℕ → State V} {u v : ℕ → V}

lemma heavy_mono (h : Run p N S u v) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) {x : V}
    (hx : Heavy p (S s) x) : Heavy p (S t) x := by
  induction t, hst using Nat.le_induction with
  | base => exact hx
  | succ t _ ih => exact (h.turn t ht).heavy_mono (ih (by omega))

lemma free_anti (h : Run p N S u v) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) :
    (S t).free ≤ (S s).free := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact (h.turn t ht).plain.free_le.trans (ih (by omega))

/-- Maker's pairs aren't free. -/
lemma maker_not_free (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) (a b : V)
    (hab : (S t).maker.Adj a b) : ¬ (S t).free.Adj a b := by
  induction t with
  | zero => rw [h.maker_start] at hab; exact absurd hab (by simp)
  | succ t ih =>
    have hT := h.turn t ht
    intro hf
    rcases (hT.plain.maker_adj a b).1 hab with h1 | h1
    · exact ih (by omega) h1 (hT.plain.free_le hf)
    · exact (afterThreats_adj (hT.closes.1 hf)).2.1 h1

lemma nbr_end (h : Run p N S u v) {t : ℕ} (ht : t < N) {w z : V} (e : Ends (u t) (v t) w z) :
    (univ.filter fun x => (S (t + 1)).maker.Adj w x) =
      insert z (univ.filter fun x => (S t).maker.Adj w x) ∧ ¬ (S t).maker.Adj w z := by
  have hT := h.turn t ht
  have hfree : (S t).free.Adj w z := by
    rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hT.free_uv
    · exact hT.free_uv.symm
  refine ⟨?_, fun hm => h.maker_not_free ht.le w z hm hfree⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  rw [hT.plain.maker_adj]
  have hne := hT.free_uv.ne
  constructor
  · rintro (h1 | h1)
    · exact Or.inr h1
    · left
      unfold Ends at e h1
      rcases e with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h1 with ⟨c, d⟩ | ⟨c, d⟩
      · rw [d, b]
      · exact absurd (a.symm.trans c) hne
      · exact absurd (c.symm.trans a) hne
      · rw [d, b]
  · rintro (h1 | h1)
    · right; rw [h1]; exact e
    · exact Or.inl h1

lemma deg_end (h : Run p N S u v) {t : ℕ} (ht : t < N) {w z : V} (e : Ends (u t) (v t) w z) :
    deg (S (t + 1)).toPos w = deg (S t).toPos w + 1 := by
  obtain ⟨h1, h2⟩ := h.nbr_end ht e
  unfold deg
  rw [h1, card_insert_of_notMem (by simpa using h2)]

lemma deg_start (h : Run p N S u v) (w : V) : deg (S 0).toPos w = 0 := by
  simp [deg, h.maker_start]

/-- **Two tidy vertices are closed to each other.** -/
lemma tidy_closed (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) {x y : V} (hx : Tidy p S t x)
    (hy : Tidy p S t y) : ¬ (S t).free.Adj x y := by
  obtain ⟨s, hs, h1, h2⟩ := hx
  obtain ⟨r, hr, h3, h4⟩ := hy
  intro hf
  rcases le_total s r with hsr | hsr
  · exact h4 x (h.free_anti hr ht hf).symm (h.heavy_mono hsr (by omega) h1)
  · exact h2 y (h.free_anti hs ht hf) (h.heavy_mono hsr (by omega) h3)

lemma Tidy.mono {s t : ℕ} (hst : s ≤ t) {w : V} (hw : Tidy p S s w) : Tidy p S t w := by
  obtain ⟨r, hr, h1⟩ := hw
  exact ⟨r, by omega, h1⟩

lemma tidy_heavy (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) {w : V} (hw : Tidy p S t w) :
    Heavy p (S t) w := by
  obtain ⟨s, hs, h1, -⟩ := hw
  exact h.heavy_mono hs ht h1

/-- The degree of a heavy vertex is `D` plus the numbers of its turns of the two types. -/
lemma deg_eq (h : Run p N S u v) (hD : 0 < p.D) {t : ℕ} (ht : t ≤ N) (w : V) :
    (Heavy p (S t) w → deg (S t).toPos w = p.D + numA p S u v t w + numB p S u v t w) ∧
    (¬ Heavy p (S t) w → numA p S u v t w = 0 ∧ numB p S u v t w = 0) := by
  induction t with
  | zero =>
    refine ⟨fun hh => ?_, fun _ => by simp [numA, numB]⟩
    unfold Heavy at hh; rw [h.deg_start] at hh; omega
  | succ t ih =>
    have hT := h.turn t ht
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hA : numA p S u v (t + 1) w = numA p S u v t w +
        if At p S u v t w ∧ ¬ Tidy p S t (oth u v t w) then 1 else 0 := sum_range_succ _ _
    have hB : numB p S u v (t + 1) w = numB p S u v t w +
        if At p S u v t w ∧ Tidy p S t (oth u v t w) then 1 else 0 := sum_range_succ _ _
    rw [hA, hB]
    by_cases he : w = u t ∨ w = v t
    · have hd := h.deg_end ht (ends_oth he)
      by_cases hw : Heavy p (S t) w
      · have hAt : At p S u v t w := ⟨he, hw⟩
        refine ⟨fun _ => ?_, fun hn => absurd (hT.heavy_mono hw) hn⟩
        rw [hd, i1 hw]
        by_cases ht : Tidy p S t (oth u v t w) <;> simp [hAt, ht] <;> ring
      · have hAt : ¬ At p S u v t w := fun hh => hw hh.2
        obtain ⟨j1, j2⟩ := i2 hw
        simp only [hAt, false_and, ite_false, j1, j2, add_zero, and_self, implies_true, and_true]
        intro hh
        unfold Heavy at hw hh
        omega
    · have hAt : ¬ At p S u v t w := fun hh => he hh.1
      push Not at he
      have hd := hT.deg_other he.1 he.2
      simp only [hAt, false_and, ite_false, add_zero]
      unfold Heavy at i1 i2 ⊢
      rw [hd]
      exact ⟨i1, i2⟩

/-- `d_w - D`, the number of turns of `w` since it is heavy (`0` if it is light). -/
noncomputable def life (p : Params) (S : ℕ → State V) (t : ℕ) (w : V) : ℕ := deg (S t).toPos w - p.D

/-- **Step 2 of the note, summed.** For an alive `w` of degree `d` after `t` turns, the sum of
`q - j` over `D ≤ j < d` is at most `n + P(w) + (d - D) e`. -/
theorem star (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) {w x : V} (hx : (S t).free.Adj w x) :
    ∑ j ∈ Ico p.D (deg (S t).toPos w), ((p.q : ℤ) - j) ≤
      Fintype.card V + (S t).level w + (life p S t w : ℤ) * p.e := by
  have key : ∀ s ≤ t, ∑ j ∈ Ico p.D (deg (S s).toPos w), ((p.q : ℤ) - j) ≤
      (shut (S s) w).card + (S s).level w + (life p S s w : ℤ) * p.e := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [h.deg_start, h.level_start]
      simp [life, h.deg_start]
    | succ s ih =>
      intro hs
      have ih := ih (by omega)
      have hT := h.turn s (by omega)
      have hsh := hT.shut_other w
      by_cases he : w = u s ∨ w = v s
      · have e := ends_oth he
        have hd := h.deg_end (by omega) e
        have hsh' := hT.shut_end e
        by_cases hw : Heavy p (S s) w
        · have hl := hT.left_ge e
          have hlife : life p S (s + 1) w = life p S s w + 1 := by
            unfold life Heavy at *; omega
          rw [hd, sum_Ico_succ_top hw, hlife]
          have halive := h.free_anti hs ht hx
          push_cast
          by_cases hz : Heavy p (S s) (oth u v s w)
          · have := hT.level_hh e hw hz
            zify at hl hsh'
            linarith
          · have := hT.level_hl e hw hz halive
            zify at hl hsh' this
            nlinarith
        · have hge := hT.level_ge (w := w) (by
            rintro ⟨-, h1, h2⟩
            rcases he with rfl | rfl
            · exact hw h1
            · exact hw h2)
          have h1 : deg (S (s + 1)).toPos w ≤ p.D := by unfold Heavy at hw; omega
          rw [Ico_eq_empty (by omega), sum_empty] at ih ⊢
          have h2 : life p S (s + 1) w = 0 := by unfold life; omega
          have h3 : life p S s w = 0 := by unfold life; omega
          rw [h3] at ih; rw [h2]
          push_cast at ih ⊢
          zify at hsh
          linarith
      · have hge := hT.level_ge (w := w) fun hh => he hh.1
        push Not at he
        have hd := hT.deg_other he.1 he.2
        have : life p S (s + 1) w = life p S s w := by unfold life; rw [hd]
        rw [hd, this]
        zify at hsh
        linarith
  have h1 := key t le_rfl
  have : (shut (S t) w).card ≤ Fintype.card V := card_le_univ _
  zify at this
  linarith

/-- **Step 3 of the note.** An untidy `w` has spent at most `|Q| + P(w) + (d - D) e` in its turns
since it is heavy, where `Q` is the set of heavy vertices. -/
theorem untidy_spend (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) {w : V} (hw : ¬ Tidy p S t w) :
    (spend p S u v t w : ℤ) ≤ (met p (S t) w).card + (S t).level w + (life p S t w : ℤ) * p.e := by
  induction t with
  | zero => simp [spend, h.level_start, life, h.deg_start]
  | succ t ih =>
    have hT := h.turn t ht
    have ih := ih (by omega) fun hh => hw (Tidy.mono (Nat.le_succ t) hh)
    have hpart : Heavy p (S t) w → ∃ z, (S (t + 1)).free.Adj w z ∧ Heavy p (S (t + 1)) z := by
      intro hh
      by_contra hc
      push Not at hc
      exact hw ⟨t + 1, le_rfl, hT.heavy_mono hh, hc⟩
    have hm := hT.met_le hpart
    have hsp : spend p S u v (t + 1) w = spend p S u v t w +
        if At p S u v t w then left p (S t) (u t) (v t) else 0 := sum_range_succ _ _
    rw [hsp]
    by_cases hAt : At p S u v t w
    · obtain ⟨he, hH⟩ := hAt
      have e := ends_oth he
      have hd := h.deg_end ht e
      have hlife : life p S (t + 1) w = life p S t w + 1 := by
        unfold life Heavy at *; omega
      rw [ite_eq_left ⟨he, hH⟩, hlife]
      push_cast
      by_cases hz : Heavy p (S t) (oth u v t w)
      · have := hT.level_hh e hH hz
        zify at hm
        linarith
      · obtain ⟨z, hz', -⟩ := hpart hH
        have := hT.level_hl e hH hz hz'
        zify at hm this
        have he0 : (0 : ℤ) ≤ p.e := Int.natCast_nonneg _
        linarith
    · rw [ite_eq_right hAt]
      have hge := hT.level_ge (w := w) (by
        rintro ⟨he, h1, h2⟩
        exact hAt ⟨he, he.elim (fun a => a ▸ h1) fun a => a ▸ h2⟩)
      have hlife : life p S (t + 1) w = life p S t w := by
        by_cases he : w = u t ∨ w = v t
        · have hd := h.deg_end ht (ends_oth he)
          have hl : ¬ Heavy p (S t) w := fun hh => hAt ⟨he, hh⟩
          unfold life Heavy at *; omega
        · push Not at he
          unfold life; rw [hT.deg_other he.1 he.2]
      rw [hlife]
      push_cast
      zify at hm
      linarith

/-- **Inequality (5) of the note.** Of Maker's pairs at `w` those of type B lead to tidy vertices, and
these are closed to the tidy `y`. -/
theorem threats_tidy (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) {w y : V} (hy : Tidy p S t y) :
    (threats (S t).toPos y w).card ≤ p.D + numA p S u v t w := by
  have key : ∀ s ≤ t, (univ.filter fun x => (S s).maker.Adj w x ∧ (S t).free.Adj y x).card ≤
      p.D + numA p S u v s w := by
    intro s
    induction s with
    | zero => intro _; simp [h.maker_start]
    | succ s ih =>
      intro hs
      have ih := ih (by omega)
      have hA : numA p S u v (s + 1) w = numA p S u v s w +
          if At p S u v s w ∧ ¬ Tidy p S s (oth u v s w) then 1 else 0 := sum_range_succ _ _
      by_cases he : w = u s ∨ w = v s
      · by_cases hH : Heavy p (S s) w
        · have hn := (h.nbr_end (by omega) (ends_oth he)).1
          have hmem : ∀ x, (S (s + 1)).maker.Adj w x ↔
              x = oth u v s w ∨ (S s).maker.Adj w x := by
            intro x
            have := congrArg (x ∈ ·) hn
            simpa using this
          by_cases hz : Tidy p S s (oth u v s w)
          · refine le_trans (card_le_card fun x hx => ?_) (ih.trans (by omega))
            simp only [mem_filter, mem_univ, true_and, hmem] at hx ⊢
            refine ⟨hx.1.resolve_left ?_, hx.2⟩
            rintro rfl
            exact h.tidy_closed ht hy (Tidy.mono (by omega) hz) hx.2
          · rw [hA, ite_eq_left ⟨⟨he, hH⟩, hz⟩]
            refine le_trans (card_le_card (t := insert (oth u v s w)
              (univ.filter fun x => (S s).maker.Adj w x ∧ (S t).free.Adj y x)) fun x hx => ?_)
              ((card_insert_le _ _).trans (by omega))
            simp only [mem_filter, mem_univ, true_and, hmem, mem_insert] at hx ⊢
            tauto
        · have hd := h.deg_end (by omega) (ends_oth he)
          have : deg (S (s + 1)).toPos w ≤ p.D := by unfold Heavy at hH; omega
          refine le_trans (card_le_card fun x hx => ?_) (this.trans (by omega))
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          exact hx.1
      · push Not at he
        refine le_trans (card_le_card fun x hx => ?_) (ih.trans (by omega))
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        refine ⟨((h.turn s (by omega)).plain.maker_adj w x).1 hx.1 |>.resolve_right ?_, hx.2⟩
        rintro (hh | hh)
        · exact he.1 hh.1
        · exact he.2 hh.1
  refine le_trans (card_le_card fun x hx => ?_) (key t le_rfl)
  rw [mem_threats] at hx
  simpa using hx

lemma threats_le_deg (P : Pos V) (y w : V) : (threats P y w).card ≤ deg P w := by
  refine card_le_card fun x hx => ?_
  simpa using (mem_threats.1 hx).1

/-- The function `S(a, b)`, times `2q²`, with `a`, `b` counted in turns. -/
def cost (p : Params) (J X : ℕ) (a b : ℤ) : ℤ :=
  2 * (p.q - J - p.D) * a - a ^ 2 + 2 * (p.q - X - p.D) * b - 2 * a * b

lemma cost_a (p : Params) (J X : ℕ) (a b : ℤ) :
    cost p J X (a + 1) b = cost p J X a b + 2 * (p.q - J - p.D - a - b) - 1 := by
  unfold cost; ring

lemma cost_b (p : Params) (J X : ℕ) (a b : ℤ) :
    cost p J X a (b + 1) = cost p J X a b + 2 * (p.q - X - p.D - a) := by
  unfold cost; ring

/-- Step 4, the two exits: with this little spent, an untidy vertex reaches neither degree `J + 1` nor
`q - X - D + 1` turns of type A. -/
lemma exits {p : Params} {J X a b : ℕ} (hJ : 2 * J + 2 ≤ p.q) (hab : p.D + a + b ≤ J + 1)
    (ha : a + X + p.D ≤ p.q + 1)
    (hlt : cost p J X a b + (p.q - X - p.D) ^ 2 < 2 * (p.q - X - p.D) * (J + 1 - p.D)) :
    p.D + a + b ≤ J ∧ a + X + p.D ≤ p.q := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p.q = 2 * J + 2 + k := ⟨p.q - (2 * J + 2), by omega⟩
  have hk' : (p.q : ℤ) = 2 * J + 2 + k := by exact_mod_cast hk
  have hak : (0 : ℤ) ≤ a * k := by positivity
  unfold cost at hlt
  generalize hg : (p.q : ℤ) - X - p.D = g at hlt
  by_contra hc
  by_cases hc1 : p.D + a + b ≤ J
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, J = p.D + a + b + r := ⟨J - (p.D + a + b), by omega⟩
    have hr' : (J : ℤ) = p.D + a + b + r := by exact_mod_cast hr
    have hg' : g = a - 1 := by omega
    have hq : (p.q : ℤ) - J - p.D = a + b + r + 2 + k := by linarith
    have hj : (J : ℤ) + 1 - p.D = a + b + r + 1 := by linarith
    rw [hq, hj, hg'] at hlt
    have : 2 * ((a : ℤ) + b + r + 2 + k) * a - a ^ 2 + 2 * (a - 1) * b - 2 * a * b + (a - 1) ^ 2 -
        2 * (a - 1) * (a + b + r + 1) = 2 * a + 2 * (a * k) + 2 * r + 3 := by ring
    linarith [Int.natCast_nonneg a, Int.natCast_nonneg r]
  · have hj : (J : ℤ) + 1 - p.D = a + b := by omega
    have hq : (p.q : ℤ) - J - p.D = a + b + 1 + k := by linarith
    rw [hq, hj] at hlt
    have : 2 * ((a : ℤ) + b + 1 + k) * a - a ^ 2 + 2 * g * b - 2 * a * b + g ^ 2 -
        2 * g * (a + b) = (a - g) ^ 2 + 2 * a + 2 * (a * k) := by ring
    linarith [Int.natCast_nonneg a, sq_nonneg ((a : ℤ) - g)]

/-- What holds after `t` turns: alive vertices have degree at most `X`; an untidy vertex has degree at
most `J`, at most `q - X - D` turns of type A, and has spent at least `cost / 2`. -/
structure Good (p : Params) (S : ℕ → State V) (u v : ℕ → V) (J X t : ℕ) : Prop where
  alive : ∀ w x, (S t).free.Adj w x → deg (S t).toPos w ≤ X
  untidy : ∀ w, ¬ Tidy p S t w → deg (S t).toPos w ≤ J
  typeA : ∀ w, ¬ Tidy p S t w → numA p S u v t w + X + p.D ≤ p.q
  spent : ∀ w, ¬ Tidy p S t w →
    cost p J X (numA p S u v t w) (numB p S u v t w) ≤ 2 * spend p S u v t w

/-- After `t` turns with the bounds above, no free pair has more than `q` threats. -/
theorem Good.threats_le {J X t : ℕ} (hg : Good p S u v J X t) (h : Run p N S u v) (ht : t ≤ N)
    (hJ : 2 * J + 2 ≤ p.q) {x y : V} (hxy : (S t).free.Adj x y) :
    numThreats (S t).toPos x y ≤ p.q := by
  have hone : ∀ x y, (S t).free.Adj x y → Tidy p S t x → numThreats (S t).toPos x y ≤ p.q := by
    intro x y hxy hx
    have hy : ¬ Tidy p S t y := fun hy => h.tidy_closed ht hx hy hxy
    have h1 := h.threats_tidy (w := y) ht hx
    have h2 := threats_le_deg (S t).toPos y x
    have h3 := hg.alive x y hxy
    have h4 := hg.typeA y hy
    change (threats (S t).toPos x y).card + (threats (S t).toPos y x).card ≤ p.q
    omega
  by_cases hx : Tidy p S t x
  · exact hone x y hxy hx
  by_cases hy : Tidy p S t y
  · rw [numThreats_comm]; exact hone y x hxy.symm hy
  have h1 := threats_le_deg (S t).toPos x y
  have h2 := threats_le_deg (S t).toPos y x
  have h3 := hg.untidy x hx
  have h4 := hg.untidy y hy
  change (threats (S t).toPos x y).card + (threats (S t).toPos y x).card ≤ p.q
  omega

/-- One turn raises `cost` by at most twice what the untidy vertex spends in it. -/
lemma Good.spent_step {J X t : ℕ} (ih : Good p S u v J X t) (h : Run p N S u v) (hD : 0 < p.D)
    (ht : t + 1 ≤ N) (w : V) (hw : ¬ Tidy p S (t + 1) w) :
    cost p J X (numA p S u v (t + 1) w) (numB p S u v (t + 1) w) ≤
      2 * spend p S u v (t + 1) w := by
  have hT := h.turn t ht
  have hw0 : ¬ Tidy p S t w := fun hh => hw (Tidy.mono (Nat.le_succ t) hh)
  have i4 := ih.spent w hw0
  have hsp : spend p S u v (t + 1) w = spend p S u v t w +
      if At p S u v t w then left p (S t) (u t) (v t) else 0 := sum_range_succ _ _
  have hA : numA p S u v (t + 1) w = numA p S u v t w +
      if At p S u v t w ∧ ¬ Tidy p S t (oth u v t w) then 1 else 0 := sum_range_succ _ _
  have hB : numB p S u v (t + 1) w = numB p S u v t w +
      if At p S u v t w ∧ Tidy p S t (oth u v t w) then 1 else 0 := sum_range_succ _ _
  rw [hsp, hA, hB]
  by_cases hAt : At p S u v t w
  · have e := ends_oth hAt.1
    have hdw := (h.deg_eq hD (Nat.le_of_succ_le ht) w).1 hAt.2
    have hfree : (S t).free.Adj w (oth u v t w) := hT.free_end e
    have hnT := hT.numThreats_end e
    have hen := hT.enough
    have h1 := threats_le_deg (S t).toPos w (oth u v t w)
    have h2 := threats_le_deg (S t).toPos (oth u v t w) w
    by_cases hz : Tidy p S t (oth u v t w)
    · have h3 := h.threats_tidy (w := w) (Nat.le_of_succ_le ht) hz
      have h4 := ih.alive _ _ hfree.symm
      have hc : p.q ≤ left p (S t) (u t) (v t) + X + p.D + numA p S u v t w := by
        unfold left; omega
      simp only [hAt, hz, not_true_eq_false, and_false, and_true, ite_true, ite_false, add_zero]
      zify at hc
      push_cast
      rw [cost_b]
      linarith
    · have h4 := ih.untidy _ hz
      have hc : p.q ≤ left p (S t) (u t) (v t) + J + p.D + numA p S u v t w +
          numB p S u v t w := by
        unfold left; omega
      simp only [hAt, hz, not_false_eq_true, and_false, and_true, ite_true, ite_false, add_zero]
      zify at hc
      push_cast
      rw [cost_a]
      linarith
  · simpa [hAt] using i4

/-- **Step 4.** `P` bounds the levels of the alive vertices, `m` the number of
heavy vertices. -/
theorem good (h : Run p N S u v) {J X m : ℕ} {P : ℤ} (hD : 0 < p.D) (hDJ : p.D ≤ J) (hDX : p.D ≤ X)
    (hXq : X + p.D ≤ p.q) (hJ : 2 * J + 2 ≤ p.q)
    (hP : ∀ t ≤ N, ∀ x y, (S t).free.Adj x y → (S t).level x ≤ P)
    (hm : (univ.filter fun x => Heavy p (S N) x).card ≤ m)
    (hstar : (Fintype.card V : ℤ) + P + (X + 1 - p.D) * p.e <
      ∑ j ∈ Ico p.D (X + 1), ((p.q : ℤ) - j))
    (hcost : 2 * ((m : ℤ) + P + (J + 1 - p.D) * p.e) + (p.q - X - p.D) ^ 2 <
      2 * (p.q - X - p.D) * (J + 1 - p.D))
    {t : ℕ} (ht : t ≤ N) : Good p S u v J X t := by
  induction t with
  | zero =>
    refine ⟨fun w x _ => ?_, fun w _ => ?_, fun w _ => ?_, fun w _ => ?_⟩
    · rw [h.deg_start]; omega
    · rw [h.deg_start]; omega
    · simpa [numA, Nat.add_comm] using hXq
    · simp [cost, numA, numB]
  | succ t ih =>
    have ih := ih (by omega)
    have hT := h.turn t ht
    have hdeg : ∀ w, deg (S (t + 1)).toPos w ≤ deg (S t).toPos w + 1 := by
      intro w
      by_cases he : w = u t ∨ w = v t
      · exact (h.deg_end ht (ends_oth he)).le
      · push Not at he
        rw [hT.deg_other he.1 he.2]; omega
    have hspent := ih.spent_step h hD ht
    -- the main point: an untidy vertex can't have degree `J + 1` or too many turns of type A
    have hmain : ∀ w, ¬ Tidy p S (t + 1) w → deg (S (t + 1)).toPos w ≤ J ∧
        numA p S u v (t + 1) w + X + p.D ≤ p.q := by
      intro w hw
      have hw0 : ¬ Tidy p S t w := fun hh => hw (Tidy.mono (Nat.le_succ t) hh)
      have hde := h.deg_eq hD ht w
      by_cases hH : Heavy p (S (t + 1)) w
      swap
      · obtain ⟨h1, -⟩ := hde.2 hH
        unfold Heavy at hH
        rw [h1]; omega
      have hd := hde.1 hH
      have hd1 : deg (S (t + 1)).toPos w ≤ J + 1 := (hdeg w).trans (by have := ih.untidy w hw0; omega)
      have hA1 : numA p S u v (t + 1) w ≤ numA p S u v t w + 1 := by
        have hA : numA p S u v (t + 1) w = numA p S u v t w +
          if At p S u v t w ∧ ¬ Tidy p S t (oth u v t w) then 1 else 0 := sum_range_succ _ _
        rw [hA]; split_ifs <;> omega
      have hA2 := ih.typeA w hw0
      obtain ⟨z, hz, -⟩ : ∃ z, (S (t + 1)).free.Adj w z ∧ Heavy p (S (t + 1)) z := by
        by_contra hc
        push Not at hc
        exact hw ⟨t + 1, le_rfl, hH, hc⟩
      have hup := h.untidy_spend ht hw
      have hlo := hspent w hw
      have hlev := hP (t + 1) ht w z hz
      have hmet : (met p (S (t + 1)) w).card ≤ m := by
        refine (card_le_card fun x hx => ?_).trans hm
        simp only [met, mem_filter, mem_univ, true_and] at hx ⊢
        exact h.heavy_mono ht le_rfl hx.1
      have hlife : (life p S (t + 1) w : ℤ) * p.e ≤ (J + 1 - p.D) * p.e := by
        refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
        unfold life; unfold Heavy at hH; omega
      have hlt : cost p J X (numA p S u v (t + 1) w) (numB p S u v (t + 1) w) +
          (p.q - X - p.D) ^ 2 < 2 * (p.q - X - p.D) * (J + 1 - p.D) := by
        zify at hmet
        linarith
      have := exits hJ (by omega) (by omega) hlt
      omega
    refine ⟨fun w x hx => ?_, fun w hw => (hmain w hw).1, fun w hw => (hmain w hw).2, hspent⟩
    by_contra hc
    have h1 := ih.alive w x (hT.plain.free_le hx)
    have h2 : deg (S (t + 1)).toPos w = X + 1 := by have := hdeg w; omega
    have h3 := h.star ht hx
    have h4 := hP (t + 1) ht w x hx
    have h5 : (life p S (t + 1) w : ℤ) = X + 1 - p.D := by unfold life; rw [h2]; omega
    rw [h2, h5] at h3
    linarith

end Run

end HeavySlack
