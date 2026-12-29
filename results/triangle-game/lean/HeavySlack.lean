import HeavySlackDefs
import HeavyLevels
import SmallHeavy

/-!
# The rule of Theorem HS1: proofs

* `Run.triangle_free` (stage a): in a run of the rule Maker's graph has no triangle.
* `exists_turn` (stage a): the rule can be followed as long as `T ≤ q` for Maker's pair.
* `Run.level_le` (stage c'): Lemma GL for the rule, `P(v) ≤ ε n` at every alive vertex.

Section 3 of the note (stage d') and the final statement (stage e') aren't proved here.
-/

namespace HeavySlack

open Finset SmallHeavy
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {p : Params}

/-! ### The greedy claims -/

namespace Greedy

variable {l : ℝ} {H : V → Prop} {c : ℕ} {B B' : Board V}

lemma claim_adj (B : Board V) (x y a b : V) :
    (B.claim x y).free.Adj a b ↔ B.free.Adj a b ∧ s(a, b) ≠ s(x, y) := by
  simp [Board.claim]

lemma free_le (h : Greedy l H c B B') : B'.free ≤ B.free := by
  induction h with
  | done => exact le_rfl
  | skip => exact le_rfl
  | step x y _ _ _ _ ih => exact ih.trans fun a b hab => ((claim_adj _ x y a b).1 hab).1

lemma level_le (h : Greedy l H c B B') (w : V) : B'.level w ≤ B.level w := by
  induction h with
  | done => exact le_rfl
  | skip => exact le_rfl
  | step x y _ _ _ _ ih =>
    refine ih.trans ?_
    simp only [Board.claim]
    split_ifs <;> omega

/-- At most `c` pairs are closed. -/
lemma closes (h : Greedy l H c B B') : ∃ E : Finset (Sym2 V), E.card ≤ c ∧
    ∀ a b, B.free.Adj a b → ¬ B'.free.Adj a b → s(a, b) ∈ E := by
  induction h with
  | done => exact ⟨∅, by simp, fun a b h1 h2 => absurd h1 h2⟩
  | skip => exact ⟨∅, by simp, fun a b h1 h2 => absurd h1 h2⟩
  | step x y _ _ _ _ ih =>
    obtain ⟨E, h1, h2⟩ := ih
    refine ⟨insert s(x, y) E, (card_insert_le _ _).trans (by omega), fun a b ha hb => ?_⟩
    by_cases he : s(a, b) = s(x, y)
    · rw [he]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (h2 a b ((claim_adj _ x y a b).2 ⟨ha, he⟩) hb)

/-- The greedy claims can always be made. -/
lemma exist (l : ℝ) (H : V → Prop) (c : ℕ) (B : Board V) : ∃ B', Greedy l H c B B' := by
  induction c generalizing B with
  | zero => exact ⟨B, .done B⟩
  | succ c ih =>
    by_cases hB : ∀ x y, B.free.Adj x y → ¬ H x
    · exact ⟨B, .skip _ B hB⟩
    push Not at hB
    obtain ⟨a, b, hab, ha⟩ := hB
    have : Nonempty {e : V × V // B.free.Adj e.1 e.2} := ⟨⟨(a, b), hab⟩⟩
    obtain ⟨⟨⟨x, y⟩, hxy⟩, hmax⟩ := Finite.exists_max
      fun e : {e : V × V // B.free.Adj e.1 e.2} => weight l H B e.1.1 e.1.2
    have hmax : ∀ x' y', B.free.Adj x' y' → weight l H B x' y' ≤ weight l H B x y :=
      fun x' y' h => hmax ⟨(x', y'), h⟩
    have hpos : 0 < weight l H B x y := by
      refine lt_of_lt_of_le ?_ (hmax a b hab)
      unfold weight
      rw [ite_eq_left ha]
      split_ifs <;> positivity
    by_cases hx : H x
    · obtain ⟨B', h⟩ := ih (B.claim x y)
      exact ⟨B', .step x y hxy hx hmax h⟩
    · have hy : H y := by
        by_contra hy
        simp [weight, hx, hy] at hpos
      obtain ⟨B', h⟩ := ih (B.claim y x)
      refine ⟨B', .step y x hxy.symm hy (fun x' y' h' => (hmax x' y' h').trans (le_of_eq ?_)) h⟩
      unfold weight; ring

end Greedy

/-! ### One turn -/

lemma afterThreats_adj {S : State V} {u v x y : V} (h : (afterThreats S u v).Adj x y) :
    S.free.Adj x y ∧ ¬ Ends u v x y ∧ ∀ a, Ends u v x a → y ∉ threats S.toPos x a := by
  refine ⟨h.1, fun e => ((h.2 x y e).1 rfl).1 rfl, fun a e hm => ?_⟩
  exact ((h.2 x a e).1 rfl).2 (mem_threats.1 hm).1

namespace Turn

variable {S S' : State V} {u v : V}

/-- What the four cases have in common: threats are closed, and at most `c` more pairs. -/
lemma closes (h : Turn p S S' u v) : S'.free ≤ afterThreats S u v ∧
    ∃ E : Finset (Sym2 V), E.card ≤ left p S u v ∧
      ∀ a b, (afterThreats S u v).Adj a b → ¬ S'.free.Adj a b → s(a, b) ∈ E := by
  have hone : ∀ b z, Ends u v b z → Heavy p S b → ¬ Heavy p S z → S'.free ≤ afterThreats S u v ∧
    ∃ E : Finset (Sym2 V), E.card ≤ left p S u v ∧
      ∀ a b, (afterThreats S u v).Adj a b → ¬ S'.free.Adj a b → s(a, b) ∈ E := by
    intro b z e hb hz
    obtain ⟨C, -, h2, -, -, h5, -⟩ := h.hl b z e hb hz
    refine ⟨fun x y hxy => ((h5 x y).1 hxy).1, C.image fun w => s(b, w),
      card_image_le.trans h2, fun x y h1 hn => ?_⟩
    rw [h5] at hn
    rw [mem_image]
    by_cases hx : x = b ∧ y ∈ C
    · exact ⟨y, hx.2, by rw [hx.1]⟩
    · have : y = b ∧ x ∈ C := by tauto
      exact ⟨x, this.2, by rw [this.1, Sym2.eq_swap]⟩
  by_cases hu : Heavy p S u <;> by_cases hv : Heavy p S v
  · have hg := h.hh hu hv
    exact ⟨hg.free_le, hg.closes⟩
  · exact hone u v (ends_left _ _) hu hv
  · exact hone v u (ends_right _ _) hv hu
  · obtain ⟨h1, -⟩ := h.ll hu hv
    exact ⟨h1.le, ∅, by simp, fun a b h2 h3 => absurd (h1 ▸ h2) h3⟩

lemma answered (h : Turn p S S' u v) (x y : V) (e : Ends u v x y) (w : V)
    (hw : w ∈ threats S.toPos x y) : ¬ S'.free.Adj x w := fun hf =>
  (afterThreats_adj (h.closes.1 hf)).2.2 y e hw

/-- A turn of the rule is a turn of the plain game: Breaker closes at most `q` pairs in all. -/
lemma plain (h : Turn p S S' u v) : PlainTurn p.q S.toPos S'.toPos u v := by
  obtain ⟨h1, E, h2, h3⟩ := h.closes
  refine ⟨h.free_uv, h.maker_eq, fun x y hxy => (h1 hxy).1,
    fun hf => (afterThreats_adj (h1 hf)).2.1 (ends_left _ _), ?_⟩
  have hsub : breakerClaims S.toPos S'.toPos u v ⊆
      ((threats S.toPos u v).image (fun w => s(u, w)) ∪
        (threats S.toPos v u).image (fun w => s(v, w))) ∪ E := by
    intro e he
    simp only [breakerClaims, mem_filter, mem_univ, true_and] at he
    obtain ⟨k1, k2, k3⟩ := he
    induction e using Sym2.ind with
    | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at k1 k2
    rw [mem_union]
    by_cases ha : (afterThreats S u v).Adj x y
    · exact Or.inr (h3 x y ha k2)
    · left
      have : ∃ a b, Ends u v a b ∧
          ((x = a ∧ (y = b ∨ S.maker.Adj b y)) ∨ (y = a ∧ (x = b ∨ S.maker.Adj b x))) := by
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
      have hmem : ∀ w, S.free.Adj a w → S.maker.Adj b w → s(a, w) ∈
          (threats S.toPos u v).image (fun w => s(u, w)) ∪
          (threats S.toPos v u).image (fun w => s(v, w)) := by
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
  have hl : left p S u v + numThreats S.toPos u v = p.q := by
    have := h.enough
    unfold left; omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ numThreats S.toPos u v + left p S u v :=
      add_le_add ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)) h2
    _ = p.q := by omega

lemma heavy_mono (h : Turn p S S' u v) {x : V} (hx : Heavy p S x) : Heavy p S' x := by
  refine le_trans hx (card_le_card fun w hw => ?_)
  simp only [mem_filter, mem_univ, true_and] at hw ⊢
  exact (h.plain.maker_adj _ _).2 (Or.inl hw)

lemma threatFree (h : Turn p S S' u v) (h1 : ThreatFree S.toPos) : ThreatFree S'.toPos := by
  have key : ∀ x y, Ends u v x y → ∀ w, S.maker.Adj y w → ¬ S'.free.Adj x w := fun x y e w hw hf =>
    h.answered x y e w (mem_threats.2 ⟨hw, h.plain.free_le hf⟩) hf
  intro x w y hxw hwy hxy
  rw [h.plain.maker_adj] at hxw hwy
  rcases hxw with a | a <;> rcases hwy with b | b
  · exact h1 x w y a b (h.plain.free_le hxy)
  · exact key y w b.symm x a.symm hxy.symm
  · exact key x w a y b hxy
  · have : x = y := by
      have := h.free_uv.ne
      unfold Ends at a b
      rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp_all
    exact hxy.ne this

/-- The level of a light vertex never rises. -/
lemma level_light (h : Turn p S S' u v) {w : V} (hw : ¬ Heavy p S w) : S'.level w ≤ S.level w := by
  by_cases hu : Heavy p S u <;> by_cases hv : Heavy p S v
  · refine (h.hh hu hv).level_le w |>.trans (le_of_eq ?_)
    have : ¬ (w = u ∨ w = v) := by rintro (rfl | rfl) <;> exact hw ‹_›
    simp only [ite_eq_right this]
  · obtain ⟨C, -, -, -, -, -, h6⟩ := h.hl u v (ends_left _ _) hu hv
    rw [h6]; split_ifs <;> omega
  · obtain ⟨C, -, -, -, -, -, h6⟩ := h.hl v u (ends_right _ _) hv hu
    rw [h6]; split_ifs <;> omega
  · rw [(h.ll hu hv).2]

end Turn

/-- **The rule can always be followed** when the threats are at most `q`. -/
theorem exists_turn (S : State V) {u v : V} (huv : S.free.Adj u v)
    (hT : numThreats S.toPos u v ≤ p.q) : ∃ S', Turn p S S' u v := by
  have hone : ∀ b z, Ends u v b z → Heavy p S b → ¬ Heavy p S z → ∃ S', Turn p S S' u v := by
    intro b z e hb hz
    set R : Finset V := univ.filter fun w => (afterThreats S u v).Adj b w with hR
    obtain ⟨C, h1, h2, h3, h4⟩ :=
      exists_top R (fun w => if Heavy p S w then 1 else 0) (left p S u v)
    have hmem : ∀ w, w ∈ R ↔ (afterThreats S u v).Adj b w := fun w => by simp [hR]
    let F : SimpleGraph V :=
      { Adj := fun x y => (afterThreats S u v).Adj x y ∧ ¬ (x = b ∧ y ∈ C) ∧ ¬ (y = b ∧ x ∈ C)
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    refine ⟨⟨⟨S.maker ⊔ SimpleGraph.edge u v, F⟩, fun w => if w ∈ C ∧ Heavy p S w then S.level w - 1 else S.level w⟩,
      huv, rfl, hT, fun hu hv => ?_, fun b' z' e' hb' hz' => ?_, fun hu hv => ?_⟩
    · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hv hz
      · exact absurd hu hz
    · have : b' = b := by
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | rfl | exact absurd hb' hz
      subst this
      refine ⟨C, fun w hw => (hmem w).1 (h1 hw), h2,
        h3.imp_right fun h w hw => by rw [h]; exact (hmem w).2 hw, fun w hw w' hw' hn hh => ?_,
        fun _ _ => Iff.rfl, fun _ => rfl⟩
      have := h4 w hw w' ((hmem w').2 hw') hn
      rw [ite_eq_left hh] at this
      by_contra hc
      rw [ite_eq_right hc] at this
      omega
    · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hb hu
      · exact absurd hb hv
  by_cases hu : Heavy p S u <;> by_cases hv : Heavy p S v
  · obtain ⟨B, hB⟩ := Greedy.exist p.l (Heavy p S) (left p S u v)
      ⟨afterThreats S u v, fun w => if w = u ∨ w = v then S.level w + (left p S u v - p.e : ℤ)
        else S.level w⟩
    refine ⟨⟨⟨S.maker ⊔ SimpleGraph.edge u v, B.free⟩, B.level⟩,
      huv, rfl, hT, fun _ _ => hB, fun b z e hb hz => ?_, fun h => absurd hu h⟩
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hv hz
    · exact absurd hu hz
  · exact hone u v (ends_left _ _) hu hv
  · exact hone v u (ends_right _ _) hv hu
  · refine ⟨⟨⟨S.maker ⊔ SimpleGraph.edge u v, afterThreats S u v⟩, S.level⟩, huv, rfl, hT, fun h => absurd h hu, fun b z e hb hz => ?_,
      fun _ _ => ⟨rfl, rfl⟩⟩
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hb hu
    · exact absurd hb hv

/-! ### The link to Lemma GL -/

/-- A board as a position of `Balancing.lean`: the number at a vertex is its level. -/
noncomputable def toPosition (F : SimpleGraph V) (P : V → ℤ) : Balancing.Position V := ⟨F, fun v => P v⟩

/-- A pair weighs at least its heavy part, and at most `2` more if light vertices have level `≤ 0`. -/
lemma weight_bounds {l : ℝ} (hl : 0 ≤ l) {H : V → Prop} {B : Board V}
    (h0 : ∀ w, ¬ H w → B.level w ≤ 0) {x y : V} (hxy : B.free.Adj x y) :
    weight l H B x y ≤ (toPosition B.free B.level).weight l x y ∧
      (toPosition B.free B.level).weight l x y ≤ weight l H B x y + 2 ∧
      (¬ H x → ¬ H y → (toPosition B.free B.level).weight l x y ≤ 2) := by
  have key : ∀ x y, B.free.Adj x y →
      (toPosition B.free B.level).h l x = Real.exp (l * B.level x) := fun x y h =>
    Balancing.Position.h_alive (P := toPosition B.free B.level) ⟨y, h⟩
  have hx := key x y hxy
  have hy := key y x hxy.symm
  have hle : ∀ w, ¬ H w → Real.exp (l * B.level w) ≤ 1 := fun w hw =>
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl (by exact_mod_cast h0 w hw))
  have ex := Real.exp_pos (l * B.level x)
  have ey := Real.exp_pos (l * B.level y)
  unfold Balancing.Position.weight weight
  rw [hx, hy]
  refine ⟨by split_ifs <;> linarith, ?_, fun h1 h2 => by linarith [hle x h1, hle y h2]⟩
  split_ifs with h1 h2 h2
  · linarith
  · linarith [hle y h2]
  · linarith [hle x h1]
  · linarith [hle x h1, hle y h2]

lemma Greedy.toClaims {l : ℝ} (hl : 0 ≤ l) {H : V → Prop} {c : ℕ} {B B' : Board V}
    (h : Greedy l H c B B') (h0 : ∀ w, ¬ H w → B.level w ≤ 0) :
    Claims l c (toPosition B.free B.level) (toPosition B'.free B'.level) := by
  induction h with
  | done => exact .done _
  | skip c B h =>
    exact .low _ _ fun x y hxy => (weight_bounds hl h0 hxy).2.2 (h x y hxy) (h y x hxy.symm)
  | @step c B B' x y hxy hx hmax _ ih =>
    have h1 : (toPosition B.free B.level).claim x y =
        toPosition (B.claim x y).free (B.claim x y).level := by
      unfold Balancing.Position.claim toPosition Board.claim
      congr 1
      funext w
      dsimp only
      split_ifs <;> push_cast <;> rfl
    refine .step x y hxy (fun a b hab => ?_) (h1 ▸ ih fun w hw => ?_)
    · have a1 := (weight_bounds hl h0 (show B.free.Adj a b from hab)).2.1
      have a2 := (weight_bounds hl h0 hxy).1
      linarith [hmax a b hab]
    · have := h0 w hw
      simp only [Board.claim]
      split_ifs <;> omega

/-- A turn of the rule is a turn of `HeavyLevels.lean`, if `η q ≤ e`. -/
lemma Turn.toLevelTurn {S S' : State V} {u v : V} (h : Turn p S S' u v) (hl : 0 ≤ p.l) {η : ℝ}
    (hη0 : 0 ≤ η) (he : η * p.q ≤ p.e) (h0 : ∀ w, ¬ Heavy p S w → S.level w ≤ 0) :
    LevelTurn p.l η p.q (toPosition S.free S.level) (toPosition S'.free S'.level) := by
  have hlight : (∀ w, S'.level w ≤ S.level w) →
      LevelTurn p.l η p.q (toPosition S.free S.level) (toPosition S'.free S'.level) := by
    intro hle
    refine ⟨u, v, 0, toPosition S'.free S'.level, Nat.zero_le _, ⟨h.free_uv, h.plain.free_le,
      h.plain.taken, fun w _ _ => ?_, fun w _ _ _ => ?_⟩, .done _⟩
    · have : (S'.level w : ℝ) ≤ S.level w := by exact_mod_cast hle w
      simpa [toPosition] using this
    · have : (S'.level w : ℝ) ≤ S.level w := by exact_mod_cast hle w
      simpa [toPosition] using this
  have hone : ∀ b z, Ends u v b z → Heavy p S b → ¬ Heavy p S z → ∀ w, S'.level w ≤ S.level w := by
    intro b z e hb hz w
    obtain ⟨C, -, -, -, -, -, h6⟩ := h.hl b z e hb hz
    rw [h6]; split_ifs <;> omega
  by_cases hu : Heavy p S u <;> by_cases hv : Heavy p S v
  · have hg := h.hh hu hv
    have hcq : left p S u v ≤ p.q := by unfold left; omega
    refine ⟨u, v, left p S u v, _, hcq, ⟨h.free_uv, ?_, ?_, ?_, ?_⟩, hg.toClaims hl ?_⟩
    · exact fun x y hxy => hxy.1
    · exact fun hf => (afterThreats_adj hf).2.1 (ends_left _ _)
    · intro w hw _
      simp only [toPosition, ite_eq_left hw]
      have : (left p S u v : ℝ) ≤ p.q := by exact_mod_cast hcq
      push_cast
      nlinarith
    · intro w h1 h2 _
      simp [toPosition, h1, h2]
    · intro w hw
      have : ¬ (w = u ∨ w = v) := by rintro (rfl | rfl) <;> exact hw ‹_›
      simp only [ite_eq_right this]
      exact h0 w hw
  · exact hlight (hone u v (ends_left _ _) hu hv)
  · exact hlight (hone v u (ends_right _ _) hv hu)
  · exact hlight fun w => by rw [(h.ll hu hv).2]

/-! ### Runs -/

namespace Run

variable {N : ℕ} {S : ℕ → State V} {u v : ℕ → V}

lemma threatFree (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) : ThreatFree (S t).toPos := by
  induction t with
  | zero => intro x w y hx; rw [h.maker_start] at hx; exact absurd hx (by simp)
  | succ t ih => exact (h.turn t ht).threatFree (ih (by omega))

lemma noTriangle (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) : NoTriangle (S t).toPos := by
  induction t with
  | zero => intro x w y hx; rw [h.maker_start] at hx; exact absurd hx (by simp)
  | succ t ih => exact (h.turn t ht).plain.noTriangle (h.threatFree (by omega)) (ih (by omega))

/-- **Stage (a).** In a run of the rule Maker's graph has no triangle, and also not after the next
pair he takes, whatever Breaker answers. -/
theorem triangle_free (h : Run p N S u v) :
    (S N).maker.CliqueFree 3 ∧ (∀ q (P' : Pos V) x y, PlainTurn q (S N).toPos P' x y →
      P'.maker.CliqueFree 3) :=
  ⟨(noTriangle_iff _).1 (h.noTriangle le_rfl), fun _ P' _ _ hP => (noTriangle_iff P').1
    (hP.noTriangle (h.threatFree le_rfl) (h.noTriangle le_rfl))⟩

/-- A light vertex has level at most `0`. -/
lemma level_light (h : Run p N S u v) {t : ℕ} (ht : t ≤ N) {w : V} (hw : ¬ Heavy p (S t) w) :
    (S t).level w ≤ 0 := by
  induction t with
  | zero => exact (h.level_start w).le
  | succ t ih =>
    have hT := h.turn t ht
    have h0 : ¬ Heavy p (S t) w := fun hh => hw (hT.heavy_mono hh)
    exact (hT.level_light h0).trans (ih (by omega) h0)

/-- A run has at most `n ^ 2` turns, since each one uses up a pair. -/
lemma length_le (h : Run p N S u v) : N ≤ Fintype.card V ^ 2 := by
  have key : ∀ t ≤ N, t + (univ.filter fun e : V × V => (S t).free.Adj e.1 e.2).card ≤
      Fintype.card V ^ 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [zero_add, pow_two, ← Fintype.card_prod]
      exact card_filter_le _ _
    | succ t ih =>
      intro ht
      have hT := (h.turn t ht).plain
      have : (univ.filter fun e : V × V => (S (t + 1)).free.Adj e.1 e.2).card <
          (univ.filter fun e : V × V => (S t).free.Adj e.1 e.2).card := by
        refine card_lt_card ((ssubset_iff_of_subset fun e he => ?_).2 ⟨(u t, v t), ?_, ?_⟩)
        · simp only [mem_filter, mem_univ, true_and] at he ⊢
          exact hT.free_le he
        · simpa using hT.free_uv
        · simpa using hT.taken
      have := ih (by omega)
      omega
  exact (Nat.le_add_right _ _).trans (key N le_rfl)

/-- **Stage (c'), Lemma GL for the rule.** Let `n = |V|`, `0 < η ≤ 1`, `ε > 0`, `q ≥ 1`, `η q ≤ e`, let
the exponent be `λ = 2 log (2n) / (ε n)` and suppose `λ q ≤ η ^ 3 / 2560`. Then after every turn of
every run every alive vertex has level at most `ε n`. -/
theorem level_le (h : Run p N S u v) {η ε : ℝ} (hη0 : 0 < η) (hη : η ≤ 1) (hε : 0 < ε)
    (hq : 1 ≤ p.q) (he : η * p.q ≤ p.e) (hl : p.l = lam (Fintype.card V) ε)
    (hsmall : lam (Fintype.card V) ε * p.q ≤ η ^ 3 / 2560) {t : ℕ} (ht : t ≤ N) {x y : V}
    (hxy : (S t).free.Adj x y) : ((S t).level x : ℝ) ≤ ε * Fintype.card V := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have hl0 : 0 ≤ p.l := by
    have hnR : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have := Real.log_nonneg (show 1 ≤ 2 * (Fintype.card V : ℝ) by linarith)
    rw [hl]; unfold lam Balancing.lam; positivity
  have hrun : LevelRun (lam (Fintype.card V) ε) η p.q N
      (fun t => toPosition (S t).free (S t).level) := by
    refine ⟨fun w _ => by simp [toPosition, h.level_start], fun t ht => ?_⟩
    rw [← hl]
    exact (h.turn t ht).toLevelTurn hl0 hη0.le he fun w hw => h.level_light ht.le hw
  exact HeavySlack.level_le hη0 hη hε hq hsmall h.length_le hrun t ht x ⟨y, hxy⟩

end Run

end HeavySlack
