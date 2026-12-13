import MoveFacts
import Mathlib.Data.Finset.Max

noncomputable section
open Finset

namespace Club

variable {V L : Type}

private def minEdge (w : Net V) (C : Finset V) (s : ℕ) : ℝ := by
  classical
  exact if h : (C.powersetCard s).Nonempty then
    ((C.powersetCard s).image (edge w)).min' (h.image _)
  else 0

private theorem minEdge_le (w : Net V) {C S : Finset V} (hS : S ⊆ C) :
    minEdge w C S.card ≤ edge w S := by
  classical
  have hmem : S ∈ C.powersetCard S.card := mem_powersetCard.mpr ⟨hS, rfl⟩
  rw [minEdge, dite_eq_left ⟨S, hmem⟩]
  exact min'_le _ _ (mem_image_of_mem _ hmem)

private theorem minEdge_witness (w : Net V) (C : Finset V) {s : ℕ} (hs : s ≤ C.card) :
    ∃ S : Finset V, S ⊆ C ∧ S.card = s ∧ edge w S = minEdge w C s := by
  classical
  obtain ⟨T, hTC, hT⟩ := exists_subset_card_eq hs
  have h : (C.powersetCard s).Nonempty := ⟨T, mem_powersetCard.mpr ⟨hTC, hT⟩⟩
  rw [minEdge, dite_eq_left h]
  obtain ⟨S, hS, he⟩ := mem_image.mp (min'_mem _ (h.image (edge w)))
  exact ⟨S, (mem_powersetCard.mp hS).1, (mem_powersetCard.mp hS).2, he⟩

private theorem minEdge_zero (w : Net V) (C : Finset V) : minEdge w C 0 = 0 := by
  obtain ⟨S, _, hS, he⟩ := minEdge_witness w C (Nat.zero_le C.card)
  rw [← he, card_eq_zero.mp hS]
  simp [edge]

private theorem minEdge_full (w : Net V) (C : Finset V) :
    minEdge w C C.card = edge w C := by
  obtain ⟨S, hSC, hS, he⟩ := minEdge_witness w C le_rfl
  rw [eq_of_subset_of_card_le hSC hS.ge] at he
  exact he.symm

private theorem minEdge_mono_set (w : Net V) {C D : Finset V}
    (hCD : C ⊆ D) {s : ℕ} (hs : s ≤ C.card) :
    minEdge w D s ≤ minEdge w C s := by
  obtain ⟨S, hSC, hS, he⟩ := minEdge_witness w C hs
  simpa only [hS, he] using minEdge_le w (hSC.trans hCD)

-- A receiver with an edge to a member cannot keep its utility under a
-- falling scale unless the arriving player has an edge to that receiver.
private theorem consent_dominates [DecidableEq V] {a : Scale} {w : Net V}
    (hw : Undir w) (hb : Binary w) (hd : Falling a) {C : Finset V} {i : V}
    (hi : i ∉ C) (hc : ∀ k ∈ C, util a w k C ≤ util a w k (insert i C)) :
    ∀ j ∈ C, ∀ k ∈ C, w j k ≤ w i k := by
  intro j hj k hk
  have hn : ∀ x y, 0 ≤ w x y := fun x y => by
    rcases hb x y with h | h <;> linarith
  rcases hb j k with hzero | hone
  · simpa only [hzero] using hn i k
  rcases hb i k with hmiss | hhit
  · exfalso
    have hdegree : 0 < ∑ x ∈ C, w k x := by
      have hle : w k j ≤ ∑ x ∈ C, w k x :=
        single_le_sum (fun x _ => hn k x) hj
      linarith [hw.2 k j]
    have hold := hc k hk
    rw [util, util, card_insert_of_notMem hi, sum_insert hi, hw.2 k i, hmiss, zero_add] at hold
    exact (not_lt_of_ge hold) (mul_lt_mul_of_pos_right (hd _ (card_pos.mpr ⟨k, hk⟩)) hdegree)
  · rw [hone, hhit]

-- Replace an arriving player in a minimizing subset by an omitted incumbent.
private theorem minEdge_insert_eq [DecidableEq V] {w : Net V} (hw : Undir w)
    {C : Finset V} {i : V}
    (hdom : ∀ j ∈ C, ∀ k ∈ C, w j k ≤ w i k) {s : ℕ} (hs : s ≤ C.card) :
    minEdge w (insert i C) s = minEdge w C s := by
  apply le_antisymm (minEdge_mono_set w (subset_insert _ _) hs)
  obtain ⟨S, hSsub, hScard, he⟩ :=
    minEdge_witness w (insert i C) (hs.trans (card_le_card (subset_insert _ _)))
  by_cases hmem : i ∈ S
  · let T := S.erase i
    have hT : T ⊆ C := by
      intro x hx
      exact (mem_insert.mp (hSsub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    have hiT : i ∉ T := notMem_erase _ _
    have hTc : T.card + 1 = s := by
      rw [← card_insert_of_notMem hiT, insert_erase hmem, hScard]
    obtain ⟨j, hjC, hjT⟩ := exists_mem_notMem_of_card_lt_card (show T.card < C.card by omega)
    have hjs : insert j T ⊆ C := insert_subset hjC hT
    have hjc : (insert j T).card = s := by rw [card_insert_of_notMem hjT, hTc]
    have hedge : edge w (insert j T) ≤ edge w S := by
      rw [← insert_erase hmem, edge_insert hw hjT, edge_insert hw hiT]
      exact add_le_add_right (sum_le_sum (fun k hk => hdom j hjC k (hT hk))) _
    simpa only [hjc, he] using (minEdge_le w hjs).trans hedge
  · have hSC : S ⊆ C := fun x hx =>
      (mem_insert.mp (hSsub hx)).resolve_left (fun h => hmem (h ▸ hx))
    simpa only [hScard, he] using minEdge_le w hSC

/-- The minimum-edge potential, written by summation by parts. -/
private def blockPotential (a : Scale) (w : Net V) (C : Finset V) : ℝ :=
  a (C.card + 1) * edge w C +
    ∑ s ∈ range C.card, (a (s + 1) - a (s + 2)) * minEdge w C (s + 1)

private theorem blockPotential_insert [DecidableEq V] {a : Scale} {w : Net V}
    (hw : Undir w) {C : Finset V} {i : V} (hi : i ∉ C) :
    blockPotential a w (insert i C) - blockPotential a w C =
      a (C.card + 1) * (∑ j ∈ C, w i j) +
        ∑ s ∈ range C.card, (a (s + 1) - a (s + 2)) *
          (minEdge w (insert i C) (s + 1) - minEdge w C (s + 1)) := by
  have he := minEdge_full w (insert i C)
  rw [card_insert_of_notMem hi] at he
  unfold blockPotential
  rw [card_insert_of_notMem hi, sum_range_succ, he, edge_insert hw hi]
  have hsum :
      (∑ s ∈ range C.card, (a (s + 1) - a (s + 2)) * minEdge w (insert i C) (s + 1)) -
        (∑ s ∈ range C.card, (a (s + 1) - a (s + 2)) * minEdge w C (s + 1)) =
        ∑ s ∈ range C.card, (a (s + 1) - a (s + 2)) *
          (minEdge w (insert i C) (s + 1) - minEdge w C (s + 1)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun s _ => (mul_sub _ _ _).symm
  rw [← hsum]
  ring

private theorem util_insert_self [DecidableEq V] {a : Scale} {w : Net V}
    (hw : Undir w) {C : Finset V} {i : V} (hi : i ∉ C) :
    util a w i (insert i C) = a (C.card + 1) * (∑ j ∈ C, w i j) := by
  rw [util, card_insert_of_notMem hi, sum_insert hi, hw.1, zero_add]

section StatePotential

variable [Fintype V] [Fintype L] [DecidableEq L]

private def totalPotential (a : Scale) (w : Net V) (p : V → L) : ℝ :=
  ∑ l, blockPotential a w (block p l)

private theorem potential_gain {a : Scale} {w : Net V} (hw : Undir w)
    (hb : Binary w) (hd : Falling a) {p q : V → L} {i : V}
    (hne : p i ≠ q i) (hfix : ∀ j, j ≠ i → p j = q j)
    (hc : ∀ j, p j = q i → pay a w p j ≤ pay a w q j) :
    pay a w q i - pay a w p i ≤ totalPotential a w q - totalPotential a w p := by
  classical
  obtain ⟨hiA, hiB, hA, hB, hrest⟩ := moveBlocks hne hfix
  let A := block q (p i)
  let B := block p (q i)
  have hconsent : ∀ k ∈ B, util a w k B ≤ util a w k (insert i B) := by
    intro k hk
    have hp : p k = q i := (mem_filter.mp hk).2
    have hki : k ≠ i := fun e => hiB (show i ∈ B from by simpa only [e] using hk)
    have hq : q k = q i := (hfix k hki).symm.trans hp
    simpa only [pay, hp, hq, hB, B] using hc k hp
  have hjoin : blockPotential a w (insert i B) - blockPotential a w B =
      util a w i (insert i B) := by
    rw [blockPotential_insert hw hiB, util_insert_self hw hiB]
    have hsum : (∑ s ∈ range B.card, (a (s + 1) - a (s + 2)) *
        (minEdge w (insert i B) (s + 1) - minEdge w B (s + 1))) = 0 := by
      apply sum_eq_zero
      intro s hs
      rw [minEdge_insert_eq hw (consent_dominates hw hb hd hiB hconsent)
        (Nat.succ_le_of_lt (mem_range.mp hs)), sub_self, mul_zero]
    rw [hsum, add_zero]
  have hleave : blockPotential a w (insert i A) - blockPotential a w A ≤
      util a w i (insert i A) := by
    rw [blockPotential_insert hw hiA, util_insert_self hw hiA]
    apply add_le_of_nonpos_right
    apply sum_nonpos
    intro s hs
    have hcoef := hd (s + 1) (Nat.succ_pos s)
    have hmin := minEdge_mono_set w (subset_insert i A) (Nat.succ_le_of_lt (mem_range.mp hs))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcoef.le) (sub_nonpos.mpr hmin)
  unfold totalPotential
  rw [sum_moveBlocks hne hrest, hA, hB]
  change util a w i (block q (q i)) - util a w i (block p (p i)) ≤ _
  rw [hA, hB]
  change util a w i (insert i B) - util a w i (insert i A) ≤
    (blockPotential a w A - blockPotential a w (insert i A)) +
      (blockPotential a w (insert i B) - blockPotential a w B)
  linarith

theorem binaryAdvances (V L : Type) [Fintype V] [Fintype L] [DecidableEq L] (w : Net V)
    (hw : Undir w) (hb : Binary w) (a : Scale) (_ha : Positive a) (hd : Falling a) :
    Advances a w L := by
  refine ⟨totalPotential a w, ?_⟩
  rintro p q ⟨i, hne, hfix, hstrict, hc⟩
  have hg := potential_gain hw hb hd hne hfix hc
  linarith

end StatePotential

private theorem minEdge_gap {w : Net V} (hw : Undir w) (hb : Binary w)
    (C : Finset V) {s : ℕ} (hs : s + 1 ≤ C.card) :
    0 ≤ minEdge w C (s + 1) - minEdge w C s ∧
      minEdge w C (s + 1) - minEdge w C s ≤ (s : ℝ) := by
  classical
  have hbinary : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1 := fun i j => by
    rcases hb i j with e | e <;> simp [e]
  constructor
  · obtain ⟨T, hTC, hcard, he⟩ := minEdge_witness w C hs
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < T.card)
    have hsub : T.erase i ⊆ C := (erase_subset _ _).trans hTC
    have hc : (T.erase i).card = s := by rw [card_erase_of_mem hi, hcard]; omega
    have hmin := minEdge_le w hsub
    rw [hc] at hmin
    have hnonneg : 0 ≤ ∑ j ∈ T.erase i, w i j := sum_nonneg fun j _ => (hbinary i j).1
    have hins := edge_insert hw (notMem_erase i T)
    rw [insert_erase hi, he] at hins
    linarith
  · obtain ⟨T, hTC, hcard, he⟩ := minEdge_witness w C (by omega : s ≤ C.card)
    obtain ⟨i, hiC, hiT⟩ := exists_mem_notMem_of_card_lt_card (by omega : T.card < C.card)
    have hmin := minEdge_le w (insert_subset hiC hTC)
    rw [card_insert_of_notMem hiT, hcard, edge_insert hw hiT, he] at hmin
    have hsum : (∑ j ∈ T, w i j) ≤ (s : ℝ) := calc
      _ ≤ ∑ _j ∈ T, (1 : ℝ) := sum_le_sum fun j _ => (hbinary i j).2
      _ = _ := by simp [hcard]
    linarith

private theorem sum_differences (a : Scale) (f : ℕ → ℝ) (m : ℕ) :
    (∑ s ∈ range m, a (s + 1) * (f (s + 1) - f s)) =
      a (m + 1) * f m - a 1 * f 0 +
        ∑ s ∈ range m, (a (s + 1) - a (s + 2)) * f (s + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [sum_range_succ, ih]
      ring

private theorem blockPotential_differences (a : Scale) (w : Net V) (C : Finset V) :
    blockPotential a w C =
      ∑ s ∈ range C.card, a (s + 1) * (minEdge w C (s + 1) - minEdge w C s) := by
  rw [sum_differences, minEdge_zero, minEdge_full, mul_zero, sub_zero, blockPotential]

private theorem fractional_block_bounds {w : Net V} (hw : Undir w) (hb : Binary w)
    (C : Finset V) :
    0 ≤ blockPotential fraction w C ∧
      (blockPotential fraction w C ≤ (C.card : ℝ)) ∧
      (C.Nonempty → blockPotential fraction w C < (C.card : ℝ)) := by
  rw [blockPotential_differences]
  have hnonneg :
      0 ≤ ∑ s ∈ range C.card, fraction (s + 1) * (minEdge w C (s + 1) - minEdge w C s) := by
    apply sum_nonneg
    intro s hs
    have hg := minEdge_gap hw hb C (Nat.succ_le_of_lt (mem_range.mp hs))
    exact mul_nonneg (by unfold fraction; positivity) hg.1
  have hstrict (hc : C.Nonempty) :
      (∑ s ∈ range C.card, fraction (s + 1) * (minEdge w C (s + 1) - minEdge w C s)) <
        (C.card : ℝ) := by
    have hs : (range C.card).Nonempty := ⟨0, mem_range.mpr (card_pos.mpr hc)⟩
    calc
      _ < ∑ _s ∈ range C.card, (1 : ℝ) := by
        apply sum_lt_sum_of_nonempty hs
        intro s hmem
        have hg := minEdge_gap hw hb C (Nat.succ_le_of_lt (mem_range.mp hmem))
        rw [fraction, one_div, inv_mul_eq_div]
        apply (div_lt_iff₀ (by positivity)).mpr
        push_cast
        linarith [hg.2]
      _ = _ := by simp
  refine ⟨hnonneg, ?_, hstrict⟩
  rcases C.eq_empty_or_nonempty with h | h
  · simp [h]
  · exact (hstrict h).le

private theorem fraction_falling : Falling fraction := by
  intro k hk
  unfold fraction
  have hpos : (0 : ℝ) < k := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  exact one_div_lt_one_div_of_lt hpos hlt

section FractionalPaths

variable [Fintype V] [DecidableEq L]

private theorem pay_fraction_count {w : Net V} (hb : Binary w) (p : V → L) (i : V)
    [DecidablePred (fun j => w i j = 1)] :
    pay fraction w p i =
      (((block p (p i)).filter fun j => w i j = 1).card : ℝ) / (block p (p i)).card := by
  unfold pay util fraction
  rw [one_div, inv_mul_eq_div]
  congr 1
  simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro j _
  rcases hb i j with e | e <;> simp [e]

private theorem fractional_gap {w : Net V} (hb : Binary w)
    {p q : V → L} {i : V} (hstrict : pay fraction w p i < pay fraction w q i) :
    1 ≤ (Fintype.card V : ℝ)^2 * (pay fraction w q i - pay fraction w p i) := by
  classical
  let A := block p (p i)
  let B := block q (q i)
  let v := (A.filter fun j => w i j = 1).card
  let u := (B.filter fun j => w i j = 1).card
  have hA : 0 < (A.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨i, by simp [A, block]⟩)
  have hB : 0 < (B.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨i, by simp [B, block]⟩)
  have hp : pay fraction w p i = (v : ℝ) / A.card := pay_fraction_count hb p i
  have hq : pay fraction w q i = (u : ℝ) / B.card := pay_fraction_count hb q i
  have hc : v * B.card < u * A.card := by
    rw [hp, hq] at hstrict
    exact_mod_cast (div_lt_div_iff₀ hA hB).mp hstrict
  have hfloor : (1 : ℝ) + (v : ℝ) * B.card ≤ (u : ℝ) * A.card := by
    have hnat : 1 + v * B.card ≤ u * A.card := by omega
    exact_mod_cast hnat
  have hprod : (A.card : ℝ) * B.card ≤ (Fintype.card V : ℝ)^2 := by
    rw [pow_two]
    apply mul_le_mul
    · exact_mod_cast card_le_univ A
    · exact_mod_cast card_le_univ B
    · exact hB.le
    · positivity
  calc
    1 ≤ (A.card : ℝ) * B.card * (pay fraction w q i - pay fraction w p i) := by
      have hcanc :
          (A.card : ℝ) * B.card * (pay fraction w q i - pay fraction w p i) =
            (u : ℝ) * A.card - (v : ℝ) * B.card := by
        rw [hp, hq]
        field_simp
      rw [hcanc]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by linarith)

end FractionalPaths

theorem binaryMeter (V L : Type) [Fintype V] [Fintype L] [DecidableEq L] (w : Net V)
    (hw : Undir w) (hb : Binary w) (hn : 0 < Fintype.card V) : Meter w L := by
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  let S := (Fintype.card V : ℝ)^2
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨fun p => S * totalPotential fraction w p, ?_, ?_⟩
  · intro p
    have hbound l := fractional_block_bounds hw hb (block p l)
    have hcards : (∑ l, ((block p l).card : ℝ)) = Fintype.card V := by
      exact_mod_cast sum_card_block p
    have hlt : totalPotential fraction w p < (Fintype.card V : ℝ) := by
      rw [← hcards]
      apply sum_lt_sum (fun l _ => (hbound l).2.1)
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
      exact ⟨p i, mem_univ _, (hbound (p i)).2.2 ⟨i, by simp [block]⟩⟩
    refine ⟨mul_nonneg hS.le (sum_nonneg fun l _ => (hbound l).1), ?_⟩
    calc
      _ < S * Fintype.card V := mul_lt_mul_of_pos_left hlt hS
      _ = _ := by dsimp [S]; ring
  · rintro p q ⟨i, hne, hfix, hstrict, hc⟩
    have hgap := fractional_gap hb hstrict
    have hpot := potential_gain hw hb fraction_falling hne hfix hc
    have h := hgap.trans (mul_le_mul_of_nonneg_left hpot hS.le)
    rw [mul_sub] at h
    linarith

end Club
