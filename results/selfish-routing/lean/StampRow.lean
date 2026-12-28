import BlockClock
import KeyRow
import Isolated

/-! Identify the pre-event row, including a possible tie in the clock.
This identity is pointwise, prior to averaging over any offsets. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Schedule Margins LevelWeights LevelWeights.Params

variable {d : Data} (a : Scale d) {x : Fin d.g.m → ℕ}
  {b : Keys.Label d.g.m} {k j : ℕ} {i : Fin d.g.m} {l : ℕ}

def winTies {m : ℕ} (b i : Fin m) : Bool := decide (i < b)

private theorem same_test (hf : fineClock d.C)
    (hb : b ∈ E d.C x) (hi : d.C.D ≤ i.val) (hl : 2 ≤ l) (hL : l ≤ d.C.L)
    (he : block d.C.D k i = block d.C.D k b.1)
    (ht : d.timeAt j (d.stamp j x b) i ≤ Schedule.h d.C) :
    (y d.C x (i,l) ≤ Schedule.h d.C ∧
      Keys.key d.C.D k (y d.C x) (j*d.C.ν) (i,l) <
        Keys.key d.C.D k (y d.C x) (j*d.C.ν) b) ↔
      (if winTies b.1 i then y d.C x (i,l) ≤ d.timeAt j (d.stamp j x b) i
        else y d.C x (i,l) < d.timeAt j (d.stamp j x b) i) := by
  rw [timeAt, stamp_eq] at ht ⊢
  simp only [Keys.before, winTies, decide_eq_true_eq, le_sub_iff_add_le, lt_sub_iff_add_lt]
  change (_ ∧ (block d.C.D k i < block d.C.D k b.1 ∨ _ ∧
    (keyTime d.C x j (i,l) < keyTime d.C x j b ∨
      keyTime d.C x j (i,l) = keyTime d.C x j b ∧ toLex (i,l) < toLex b))) ↔
    (if i < b.1 then keyTime d.C x j (i,l) ≤ keyTime d.C x j b
      else keyTime d.C x j (i,l) < keyTime d.C x j b)
  constructor
  · rintro ⟨hy,h|⟨_,h|⟨htie,hlex⟩⟩⟩
    · exact (h.ne he).elim
    · split
      · exact h.le
      · exact h
    · have hw : i < b.1 := by
        rcases Prod.Lex.lt_iff.mp hlex with h|⟨h,_⟩
        · exact h
        have hm : (i,l) ∈ E d.C x := (memE ..).mpr ⟨⟨hi,hl,hL⟩,hy⟩
        have hn : (i,l) ≠ b := fun heq => hlex.ne (congrArg toLex heq)
        have hg := same_site_gap (j := j) d.sizes.toRegular hf hb hm h hn
        rw [htie, sub_self, abs_zero] at hg
        exact (hg.not_ge (mul_nonneg (by positivity) hf.1.le)).elim
      rw [ite_eq_left hw]
      exact htie.le
  · intro h
    have hp : keyTime d.C x j (i,l) ≤ keyTime d.C x j b := by
      split at h
      · exact h
      · exact h.le
    refine ⟨(le_sub_iff_add_le.mpr hp).trans ht, Or.inr ⟨he,?_⟩⟩
    rcases hp.eq_or_lt with hq|hq
    · refine Or.inr ⟨hq,Prod.Lex.lt_iff.mpr (Or.inl ?_)⟩
      split at h
      next hwin => exact hwin
      exact (h.ne hq).elim
    exact Or.inl hq

def Scale.frozen (k j : ℕ) (b : Fin d.g.m) (z : ℤ) : Maps d :=
  a.atKey k j (block d.C.D k b) z (winTies b)

private theorem level_iff {r : ℝ} (hf : fineClock d.C)
    (hb : b ∈ E d.C x) (hi : d.C.D ≤ i.val) (hl : 2 ≤ l) (hL : l ≤ d.C.L)
    (hr : d.runningFrom r k j (block d.C.D k b.1) (d.stamp j x b)) :
    (y d.C x (i,l) ≤ Schedule.h d.C ∧
      Keys.key d.C.D k (y d.C x) (j*d.C.ν) (i,l) <
        Keys.key d.C.D k (y d.C x) (j*d.C.ν) b) ↔
      l ≤ (a.frozen k j b.1 (d.stamp j x b)).level i (x i) := by
  rcases lt_trichotomy (block d.C.D k i) (block d.C.D k b.1) with h|h|h
  · simp only [Scale.frozen, Scale.atKey, ite_eq_right (not_lt.mpr hi), ite_eq_left h]
    rw [a.params.le_clockLevel_iff _ _ _ hl hL]
    exact and_iff_left ((Keys.before ..).mpr (Or.inl h))
  · rw [same_test hf hb hi hl hL h (hr i ⟨hi,h⟩).2, Scale.frozen,
      a.atKey_eq _ (show d.inBlock k (block d.C.D k b.1) i from ⟨hi,h⟩)]
    exact (a.params.le_clockLevel_iff _ _ _ hl hL).symm
  · simp only [Scale.frozen, Scale.atKey, ite_eq_right (not_lt.mpr hi),
      ite_eq_right h.not_gt, ite_eq_right h.ne']
    have hn : ¬ l ≤ 1 := by omega
    rw [iff_false_intro hn, iff_false]
    rintro ⟨_,hk⟩
    rcases (Keys.before ..).mp hk with ht|⟨he,_⟩
    · exact h.not_gt ht
    · exact h.ne' he

theorem Scale.row_from {r : ℝ} (hf : fineClock d.C)
    (hb : b ∈ E d.C x) (hr : d.runningFrom r k j (block d.C.D k b.1) (d.stamp j x b))
    (z : ℝ) (q : ℕ) :
    beforeKey d.C (mesh d.C z k j q) x b =
      a.params.row d.T.D z ((a.frozen k j b.1 (d.stamp j x b)).row x) := by
  let f := a.frozen k j b.1 (d.stamp j x b)
  funext i
  let S := (E d.C x).filter (fun c => c.1 = i ∧
    Keys.key d.C.D k (y d.C x) (j*d.C.ν) c < Keys.key d.C.D k (y d.C x) (j*d.C.ν) b)
  change (if i.val < d.C.D then z else d.C.τ) + (#S:ℝ)*d.C.τ =
    if i.val < d.C.D then z else ((f.level i (x i)):ℝ)*d.C.τ
  by_cases hi : i.val < d.C.D
  · have hS : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,hi',_⟩ := mem_filter.mp he
      exact hi.not_ge (hi' ▸ ((memE ..).mp he).1.1)
    simp [hS,hi]
  have hd := le_of_not_gt hi
  have hbnd : 1 ≤ f.level i (x i) ∧ f.level i (x i) ≤ d.C.L := by
    simp only [f, Scale.frozen, Scale.atKey, ite_eq_right hi]
    split
    · exact a.params.clockLevel_range ..
    split
    · exact a.params.clockLevel_range ..
    · exact ⟨le_rfl, d.sizes.levels⟩
  have hS : S = Stairs.levels i (f.level i (x i)-1) := by
    ext ⟨u,l⟩
    rw [show (u,l) ∈ S ↔ _ from mem_filter, memE, Stairs.mem_levels]
    simp only
    constructor
    · rintro ⟨⟨⟨_,hl,hL⟩,hy⟩,heq,hk⟩
      subst u
      have hv : l ≤ f.level i (x i) := (level_iff a hf hb hd hl hL hr).mp ⟨hy,hk⟩
      exact ⟨rfl,hl,by omega⟩
    · rintro ⟨heq,hl,hu⟩
      subst u
      have hL : l ≤ d.C.L := by omega
      obtain ⟨hy,hk⟩ := (level_iff a hf hb hd hl hL hr).mpr
        (show l ≤ f.level i (x i) by omega)
      exact ⟨⟨⟨hd,hl,hL⟩,hy⟩,rfl,hk⟩
  rw [ite_eq_right hi, ite_eq_right hi,hS,Stairs.levels,card_map,card_range,
    Nat.cast_sub hbnd.1, Nat.cast_one]
  ring

theorem Scale.frozen_row (hf : fineClock d.C)
    (hb : b ∈ E d.C x) (hr : d.running k j (block d.C.D k b.1) (d.stamp j x b))
    (z : ℝ) (q : ℕ) :
    beforeKey d.C (mesh d.C z k j q) x b =
      a.params.row d.T.D z ((a.frozen k j b.1 (d.stamp j x b)).row x) :=
  a.row_from (r := d.δ) hf hb hr z q

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Scale.frozen_row
