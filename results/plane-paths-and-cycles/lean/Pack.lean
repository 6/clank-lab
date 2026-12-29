import Grid

namespace TwoAnchors
open Finset
variable {α : Type} [LinearOrder α] {S T : Finset α}
  {R : Bool → α → α → Prop} {c z m t : ℕ}

theorem Orders.subset (h : Orders S R c z) (hs : T ⊆ S) : Orders T R c z := by
  obtain ⟨ho, Z, hz, hb, hi⟩ := h
  exact ⟨fun u => (ho u).subset hs, Z, hz.subset hs, hb.subset hs, hi.subset hs⟩

theorem HasChain.enlarge {A : α → α → Prop}
    (h : HasChain T A t) (hs : T ⊆ S) : HasChain S A t := by
  obtain ⟨X, hx, he, hh⟩ := h
  exact ⟨X, hx.trans hs, he, hh⟩

/-- A partial coloring, with a bound on its uncovered set and on the size
    of any monochromatic subset missing the specified chain. -/
theorem pack (h : Orders S R c z) (hm : 0 < m) (ht : 0 < t) :
    ∃ K : Bool → Finset α, (∀ v, K v ⊆ S) ∧ Disjoint (K false) (K true) ∧
      (S \ (K false ∪ K true)).card ≤ c*z*(m*t)*(m*t) ∧
      ∀ v, ∀ Y ⊆ K v, ¬HasChain Y (R v) t → m*Y.card ≤ S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ c*z*(m*t)*(m*t)
    · refine ⟨fun _ => ∅, fun _ => empty_subset _, by simp, by simpa, ?_⟩
      intro v Y hy _
      rw [subset_empty.mp hy]
      simp
    obtain ⟨u, X, hx, he, hh⟩ : ∃ u, HasChain S (R u) (m*t) := by
      rcases h.alternative false (lt_of_not_ge small) with l | r
      · exact ⟨false, l⟩
      · exact ⟨true, r⟩
    have hn := card_pos.mp (show 0 < X.card by rw [he]; exact Nat.mul_pos hm ht)
    obtain ⟨K, hK, hd, hr, hb⟩ := ih _ (sdiff_ssubset hx hn) (h.subset sdiff_subset)
    let L := fun v => if v = u then K v ∪ X else K v
    have size := card_sdiff_add_card_eq_card hx
    refine ⟨L, ?_, ?_, ?_, ?_⟩
    · intro v
      unfold L
      split
      · exact union_subset ((hK v).trans sdiff_subset) hx
      · exact (hK v).trans sdiff_subset
    · have hf := (subset_sdiff.mp (hK false)).2
      have ht' := (subset_sdiff.mp (hK true)).2
      cases u
      · simpa [L] using disjoint_union_left.mpr ⟨hd, ht'.symm⟩
      · simpa [L] using disjoint_union_right.mpr ⟨hd, hf⟩
    · apply le_trans _ hr
      apply card_le_card
      cases u <;> simp [L, sdiff_sdiff_left, union_comm, union_left_comm]
    · intro v Y hy miss
      by_cases same : v = u
      · subst v
        have sub : Y \ X ⊆ K u := by
          intro x h'
          obtain ⟨a, b⟩ := mem_sdiff.mp h'
          have : x ∈ K u ∪ X := by simpa [L] using hy a
          exact (mem_union.mp this).resolve_right b
        have estimate := hb u _ sub (fun g => miss (g.enlarge sdiff_subset))
        have chunk : (Y ∩ X).card ≤ t :=
          bounded_of_missing miss _ inter_subset_left (fun x a y b =>
            hh x (mem_inter.mp a).2 y (mem_inter.mp b).2)
        have estimate' : m * (Y ∩ X).card ≤ X.card := he.symm ▸ Nat.mul_le_mul_left _ chunk
        have dec : (Y \ X).card + (Y ∩ X).card = Y.card := card_sdiff_add_card_inter _ _
        rw [← dec, Nat.mul_add]
        exact size ▸ Nat.add_le_add estimate estimate'
      · have sub : Y ⊆ K v := by simpa [L, same] using hy
        exact (hb v _ sub miss).trans (card_le_card sdiff_subset)

/-- The form needed for either side of the first anchor, with n an upper
    bound on the universe and r the required chain size. -/
theorem pack_dense {n d r : ℕ} (h : Orders S R c z)
    (hs : S.card ≤ n) (hn : 0 < n) (hr : 0 < r) :
    ∃ K : Bool → Finset α, (∀ v, K v ⊆ S) ∧ Disjoint (K false) (K true) ∧
      (S \ (K false ∪ K true)).card ≤ c*z*((2*d+1)*r)*((2*d+1)*r) ∧
      ∀ v, ∀ Y ⊆ K v, n ≤ 2*d*Y.card → HasChain Y (R v) r := by
  obtain ⟨K, hk, hd, hu, lim⟩ := pack h (Nat.succ_pos (2*d)) hr
  refine ⟨K, hk, hd, hu, ?_⟩
  intro v Y hy hsize
  by_contra miss
  have hlim := (lim v Y hy miss).trans hs
  rw [Nat.succ_mul] at hlim
  have nz : Y.card ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at hsize
    omega
  omega

#print axioms pack_dense

end TwoAnchors
