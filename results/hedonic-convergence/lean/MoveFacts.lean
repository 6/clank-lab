import Core

noncomputable section
open Finset

namespace Club

variable {V L : Type}

/-- Total weight of the unordered edges of a coalition. -/
def edge (w : Net V) (C : Finset V) : ℝ :=
  (∑ j ∈ C, ∑ h ∈ C, w j h) / 2

theorem edge_insert [DecidableEq V] {w : Net V} (hw : Undir w)
    {C : Finset V} {i : V} (hi : i ∉ C) :
    edge w (insert i C) = edge w C + ∑ j ∈ C, w i j := by
  simp only [edge, sum_insert hi, hw.1, zero_add, sum_add_distrib]
  have hs : (∑ j ∈ C, w j i) = ∑ j ∈ C, w i j :=
    sum_congr rfl fun j _ => hw.2 j i
  rw [hs]
  ring

theorem moveBlocks [Fintype V] [DecidableEq V] [DecidableEq L]
    {p q : V → L} {i : V} (hne : p i ≠ q i)
    (hfix : ∀ j, j ≠ i → p j = q j) :
    i ∉ block q (p i) ∧ i ∉ block p (q i) ∧
      block p (p i) = insert i (block q (p i)) ∧
      block q (q i) = insert i (block p (q i)) ∧
      ∀ l, l ≠ p i → l ≠ q i → block p l = block q l := by
  refine ⟨by simpa [block] using hne.symm, by simpa [block] using hne, ?_, ?_, ?_⟩
  · ext j
    by_cases h : j = i
    · subst j
      simp [block]
    · simp [block, h, hfix j h]
  · ext j
    by_cases h : j = i
    · subst j
      simp [block]
    · simp [block, h, hfix j h]
  · intro l hpl hql
    ext j
    by_cases h : j = i
    · subst j
      simp [block, Ne.symm hpl, Ne.symm hql]
    · simp [block, hfix j h]

theorem sum_moveBlocks [Fintype V] [Fintype L] [DecidableEq L]
    {p q : V → L} {i : V} (hne : p i ≠ q i)
    (hrest : ∀ l, l ≠ p i → l ≠ q i → block p l = block q l)
    (f : Finset V → ℝ) :
    (∑ l, f (block q l)) - (∑ l, f (block p l)) =
      (f (block q (p i)) - f (block p (p i))) +
        (f (block q (q i)) - f (block p (q i))) := by
  rw [← sum_sub_distrib]
  calc
    _ = ∑ l ∈ ({p i, q i} : Finset L), (f (block q l) - f (block p l)) := by
      symm
      apply sum_subset (subset_univ _)
      intro l _ hl
      have hp : l ≠ p i := fun eq => hl (by simp [eq])
      have hq : l ≠ q i := fun eq => hl (by simp [eq])
      rw [hrest l hp hq, sub_self]
    _ = _ := by
      simp [hne]
      ring

theorem sum_card_block [Fintype V] [Fintype L] [DecidableEq L] (p : V → L) :
    ∑ l, (block p l).card = Fintype.card V := by
  simpa only [block, Fintype.card] using
    (card_eq_sum_card_fiberwise (s := (univ : Finset V))
      (t := (univ : Finset L)) (f := p) (fun _ _ => mem_univ _)).symm

private theorem flat_util_insert [DecidableEq V] {a : Scale} {w : Net V}
    (hw : Undir w) (hf : Flat a) {C : Finset V} {i : V} (hi : i ∉ C) :
    util a w i (insert i C) = a 2 * ∑ j ∈ C, w i j := by
  rw [util, card_insert_of_notMem hi, sum_insert hi, hw.1, zero_add]
  by_cases he : C = ∅
  · simp [he]
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  rw [hf _ (by omega)]

theorem additiveAdvances (V L : Type) [Fintype V] [Fintype L] [DecidableEq L]
    (w : Net V) (hw : Undir w) (a : Scale) (ha : Positive a)
    (hf : Flat a) : Advances a w L := by
  classical
  refine ⟨fun p => ∑ l, edge w (block p l), ?_⟩
  intro p q h
  obtain ⟨i, hne, hfix, hgain, _⟩ := h
  obtain ⟨hiA, hiB, hA, hB, hrest⟩ := moveBlocks hne hfix
  simp only [pay, hA, hB, flat_util_insert hw hf hiA, flat_util_insert hw hf hiB] at hgain
  have hg := lt_of_mul_lt_mul_left hgain (ha 2 (by omega)).le
  have hs := sum_moveBlocks hne hrest (edge w)
  rw [hA, hB, edge_insert hw hiA, edge_insert hw hiB] at hs
  linarith

end Club
