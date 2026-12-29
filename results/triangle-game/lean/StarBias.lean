import StarWinsDefs

/-!
# More claims never hurt Breaker
-/

namespace StarGame

open Finset PlainGame
open SmallHeavy (Pos)
open scoped Classical

variable {V : Type*} [Fintype V]

/-- With `q'` claims Breaker makes those of `σ` that are still possible, and others. -/
lemma more_exists (q' : ℕ) (P : Pos V) (C : Finset (Sym2 V)) : ∃ D : Finset (Sym2 V), D ⊆ freePairs P ∧
    D.card = min q' (freePairs P).card ∧ ((C ∩ freePairs P).card ≤ q' → C ∩ freePairs P ⊆ D) := by
  by_cases hC : (C ∩ freePairs P).card ≤ q'
  · obtain ⟨D, h1, h2, h3⟩ := exists_subsuperset_card_eq (inter_subset_right (s₁ := C) (s₂ := freePairs P))
      (le_min hC (card_le_card inter_subset_right)) (min_le_right q' (freePairs P).card)
    exact ⟨D, h2, h3, fun _ => h1⟩
  · obtain ⟨D, h1, h2⟩ := exists_subset_card_eq (min_le_right q' (freePairs P).card)
    exact ⟨D, h1, h2, fun a => absurd a hC⟩

/-- The claims, and the positions against them. -/
noncomputable def moreClaims (q' : ℕ) (P : Pos V) (C : Finset (Sym2 V)) : Finset (Sym2 V) := (more_exists q' P C).choose

noncomputable def morePos (σ : Strategy V) (q' : ℕ) : List (V × V) → Pos V
  | [] => ⟨⊥, ⊤⟩
  | m :: h => claim (take (morePos σ q' h) m) (moreClaims q' (take (morePos σ q' h) m) (σ (m :: h)))

noncomputable def more (σ : Strategy V) (q' : ℕ) : Strategy V
  | [] => ∅
  | m :: h => moreClaims q' (take (morePos σ q' h) m) (σ (m :: h))

lemma after_more (σ : Strategy V) (q' : ℕ) (h : List (V × V)) : after (more σ q') h = morePos σ q' h := by
  induction h with
  | nil => rfl
  | cons m h ih => rw [after, morePos, ih, more]

lemma more_le {σ : Strategy V} {q q' : ℕ} (hq : q ≤ q') (ob : Obeys q σ) (h : List (V × V)) :
    (morePos σ q' h).maker = (after σ h).maker ∧ (morePos σ q' h).free ≤ (after σ h).free := by
  induction h with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons m h ih =>
    refine ⟨by change (morePos σ q' h).maker ⊔ _ = (after σ h).maker ⊔ _; rw [ih.1], ?_⟩
    set P := take (morePos σ q' h) m with hP
    obtain ⟨-, -, h3⟩ := (more_exists q' P (σ (m :: h))).choose_spec
    have h3 := h3 ((card_le_card inter_subset_left).trans
      (((ob m h).2.trans_le (min_le_left _ _)).trans hq))
    intro a b hab
    change (P.free.deleteEdges (moreClaims q' P (σ (m :: h)))).Adj a b at hab
    change ((take (after σ h) m).free.deleteEdges (σ (m :: h))).Adj a b
    rw [SimpleGraph.deleteEdges_adj] at hab ⊢
    have h4 : (take (after σ h) m).free.Adj a b := by
      have h5 : P.free.Adj a b := hab.1
      change ((morePos σ q' h).free.deleteEdges {s(m.1, m.2)}).Adj a b at h5
      change ((after σ h).free.deleteEdges {s(m.1, m.2)}).Adj a b
      rw [SimpleGraph.deleteEdges_adj] at h5 ⊢
      exact ⟨ih.2 h5.1, h5.2⟩
    refine ⟨h4, fun hc => hab.2 ?_⟩
    exact mem_coe.2 (h3 (mem_inter.2 ⟨mem_coe.1 hc, by
      simp only [freePairs, mem_filter, mem_univ, true_and]; exact hab.1⟩))

/-- **More claims never hurt Breaker.** -/
theorem wins_mono {n q q' : ℕ} (hq : q ≤ q') (h : BreakerWins n q) : BreakerWins n q' := by
  obtain ⟨σ, ob, win⟩ := h
  refine ⟨more σ q', fun m h => ?_, fun h hl => ?_⟩
  · rw [after_more]
    obtain ⟨h1, h2, -⟩ := (more_exists q' (take (morePos σ q' h) m) (σ (m :: h))).choose_spec
    exact ⟨h1, h2⟩
  · rw [after_more, (more_le hq ob h).1]
    refine win h ?_
    induction h with
    | nil => trivial
    | cons m h ih =>
      refine ⟨(more_le hq ob h).2 ?_, ih hl.2⟩
      have := hl.1
      rwa [after_more] at this

end StarGame
