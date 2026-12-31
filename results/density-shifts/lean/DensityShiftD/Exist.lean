import DensityShiftD.Base

/-!
# The periodic set exists
-/

namespace DensityShiftD

open Finset

namespace Par

variable {d : ℕ} (P : Par d)

/-- Lattice points with `z i = c` and all other coordinates outside the window. -/
def S1 (i : Fin d) (c : ℤ) : Finset (Fin d → ℤ) :=
  P.box.filter (fun z => Lam P.m z ∧ z i = c ∧ ∀ l, l ≠ i → (P.w : ℤ) ≤ z l)

/-- Lattice points with all coordinates outside the window. -/
def R0 : Finset (Fin d → ℤ) := P.box.filter (fun z => Lam P.m z ∧ ∀ l, (P.w : ℤ) ≤ z l)

lemma sub_div : (P.M - P.w) / P.E = P.Q - P.ρ := by
  unfold M w; rw [← Nat.sub_mul]; exact Nat.mul_div_cancel _ P.E_pos

lemma line_lo (k : Fin d) (r : ℤ) : P.Q - P.ρ ≤ ((Ico (P.w : ℤ) P.M).filter
    (fun x => ((modE d P.m : ℕ) : ℤ) ∣ (P.m : ℤ) ^ (k : ℕ) * x + r)).card := by
  have h := (line_count (m := P.m) k P.w r (P.M - P.w)).1
  have h2 := P.sub_div
  have h3 := P.w_lt_M
  rw [show (P.w : ℤ) + (P.M - P.w : ℕ) = P.M by omega] at h
  rw [← h2]; exact h

lemma S1_ge (i : Fin d) {c : ℤ} (h0 : 0 ≤ c) (hc : c < P.M) :
    (P.M - P.w) ^ (d - 2) * (P.Q - P.ρ) ≤ (P.S1 i c).card := by
  classical
  obtain ⟨k, hk, _⟩ := P.exists_ne i i
  have h := le_count (m := P.m) (fun l => if l = i then {c} else Ico (P.w : ℤ) P.M) k (P.Q - P.ρ)
    (fun r => by rw [if_neg hk]; exact P.line_lo k r)
  have h2 : ∏ l ∈ univ.erase k, (if l = i then ({c} : Finset ℤ) else Ico (P.w : ℤ) P.M).card =
      (P.M - P.w) ^ (d - 2) := by
    rw [← one_mul ((P.M - P.w) ^ (d - 2)), ← prod_one hk 1 (P.M - P.w)]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs
    · simp
    · rw [Int.card_Ico]; omega
  rw [h2] at h
  refine h.trans (card_le_card ?_)
  intro z hz
  rw [mem_filter, Fintype.mem_piFinset] at hz
  have h3 : z i = c := by have := hz.1 i; simpa using this
  have h4 : ∀ l, l ≠ i → (P.w : ℤ) ≤ z l ∧ z l < P.M := fun l hl => by
    have := hz.1 l; rw [if_neg hl, mem_Ico] at this; exact this
  refine mem_filter.2 ⟨mem_box.2 fun l => ?_, hz.2, h3, fun l hl => (h4 l hl).1⟩
  by_cases hl : l = i
  · rw [hl, h3]; exact ⟨h0, hc⟩
  · have := h4 l hl; omega

lemma R0_ge : (P.M - P.w) ^ (d - 1) * (P.Q - P.ρ) ≤ P.R0.card := by
  classical
  have hd := P.hd
  let k : Fin d := ⟨0, by omega⟩
  have h := le_count (m := P.m) (fun _ : Fin d => Ico (P.w : ℤ) P.M) k (P.Q - P.ρ)
    (fun r => P.line_lo k r)
  have h2 : ∏ _l ∈ univ.erase k, (Ico (P.w : ℤ) P.M).card = (P.M - P.w) ^ (d - 1) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, Int.card_Ico]
    congr 1; omega
  rw [h2] at h
  refine h.trans (card_le_card ?_)
  intro z hz
  rw [mem_filter, Fintype.mem_piFinset] at hz
  have h4 : ∀ l, (P.w : ℤ) ≤ z l ∧ z l < P.M := fun l => mem_Ico.1 (hz.1 l)
  exact mem_filter.2 ⟨mem_box.2 fun l => by have := h4 l; omega, hz.2, fun l => (h4 l).1⟩

lemma R0_le : P.R0.card ≤ P.M ^ (d - 1) * P.Q := by
  have hd := P.hd
  let k : Fin d := ⟨0, by omega⟩
  have h := P.lam_box_le (fun _ => Ico (0 : ℤ) P.M) (fun _ => P.M) k (fun _ _ => Or.inr le_rfl)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin] at h
  refine (card_le_card ?_).trans h
  intro z hz
  rw [R0, mem_filter] at hz
  exact mem_filter.2 ⟨hz.1, hz.2.1, fun l => mem_Ico.2 (mem_box.1 hz.1 l)⟩

lemma R0_slice_le (i : Fin d) (c : ℤ) :
    (P.R0.filter (fun z => z i = c)).card ≤ P.M ^ (d - 2) * P.Q := by
  obtain ⟨k, hk, _⟩ := P.exists_ne i i
  have h := P.lam_box_le (fun l => if l = i then {c} else Ico (0 : ℤ) P.M)
    (fun l => if l = i then 1 else P.M) k (fun l _ => by
      split_ifs
      · exact Or.inl (by simp)
      · exact Or.inr le_rfl)
  rw [prod_one hk, one_mul] at h
  refine (card_le_card ?_).trans h
  intro z hz
  rw [R0, mem_filter, mem_filter] at hz
  refine mem_filter.2 ⟨hz.1.1, hz.1.2.1, fun l => ?_⟩
  split_ifs with hl
  · rw [hl, hz.2]; simp
  · exact mem_Ico.2 (mem_box.1 hz.1.1 l)

/-- Switch cells in a slice. -/
def ss (i : Fin d) (c : ℤ) : ℕ :=
  ∑ X ∈ P.I, ((P.box.filter (fun z => z i = c)).filter (IsSw false X)).card

lemma ss_le (i : Fin d) (c : ℤ) : P.ss i c ≤ 2 ^ d * (P.w ^ (d - 2) * P.ρ) := by
  obtain ⟨k, hk, _⟩ := P.exists_ne i i
  have h := P.sw_box_le (P.box.filter (fun z => z i = c)) (fun _ => false)
    (fun l => if l = i then {c} else Ico (0 : ℤ) P.M)
    (fun l => if l = i then 1 else P.w) k (fun l _ => by
      split_ifs
      · exact Or.inl (by simp)
      · exact Or.inr le_rfl) (fun z hz l => by
      rw [mem_filter, mem_box] at hz
      split_ifs with hl
      · rw [hl, hz.2]; simp
      · exact mem_Ico.2 (hz.1 l))
  rwa [prod_one hk, one_mul] at h

lemma ss_sum (i : Fin d) : ∑ c ∈ Ico (0 : ℤ) P.w, P.ss i c =
    ∑ X ∈ P.I, (P.box.filter (IsSw false X)).card := by
  unfold ss
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z => z i) (t := Ico (0 : ℤ) P.w)]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1; exact Finset.filter_congr fun z _ => and_comm
  · intro z hz
    simp only [coe_filter, Set.mem_setOf_eq] at hz
    have h1 := (mem_I.1 hX).1 i
    simp only [Finset.mem_coe, mem_Ico]
    rcases hz.2.1 i with h | h <;> omega

end Par

theorem exists_base {d : ℕ} (P : Par d) (B G F l Rm : ℕ)
    (hB1 : 2 ^ d * (P.w ^ (d - 2) * P.ρ) ≤ B)
    (hB2 : B + G + l ≤ (P.M - P.w) ^ (d - 2) * (P.Q - P.ρ))
    (hF1 : d * (P.w * B) ≤ F)
    (hF2 : F ≤ (P.M - P.w) ^ (d - 1) * (P.Q - P.ρ))
    (hR1 : P.M ^ (d - 1) * P.Q + d * (P.w * B) ≤ F + Rm)
    (hR2 : P.M ^ (d - 2) * P.Q * (d * Rm) + l * Rm < l * ((P.M - P.w) ^ (d - 1) * (P.Q - P.ρ))) :
    Nonempty (Base P B G F) := by
  classical
  have hd := P.hd
  have hwM : (P.w : ℤ) < P.M := by exact_mod_cast P.w_lt_M
  set Sw := ∑ X ∈ P.I, (P.box.filter (IsSw false X)).card with hSw
  have hssB : ∀ i c, P.ss i c ≤ B := fun i c => (P.ss_le i c).trans hB1
  have hSwB : Sw ≤ P.w * B := by
    rw [hSw, ← P.ss_sum ⟨0, by omega⟩]
    refine (Finset.sum_le_sum fun c _ => hssB _ c).trans ?_
    rw [Finset.sum_const, Int.card_Ico, smul_eq_mul]; simp
  -- the points with one coordinate in the window
  have hT : ∀ (i : Fin d) (c : ℤ), ∃ T : Finset (Fin d → ℤ), 0 ≤ c → c < P.w →
      T ⊆ P.S1 i c ∧ T.card = B - P.ss i c := by
    intro i c
    by_cases h : 0 ≤ c ∧ c < P.w
    · obtain ⟨T, h1, h2⟩ := Finset.exists_subset_card_eq (s := P.S1 i c) (n := B - P.ss i c)
        (le_trans (by omega) (P.S1_ge i h.1 (by omega)))
      exact ⟨T, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose T hT using hT
  -- the other points
  have hR0 := P.R0_ge
  have hR0' := P.R0_le
  have hdSw : Sw ≤ d * Sw := Nat.le_mul_of_pos_left _ (by omega)
  have hdSwB : d * Sw ≤ d * (P.w * B) := Nat.mul_le_mul_left _ hSwB
  obtain ⟨R, hR⟩ : ∃ R, R + F + d * Sw = P.R0.card + Sw + d * (P.w * B) :=
    ⟨P.R0.card + Sw + d * (P.w * B) - (F + d * Sw), by omega⟩
  have hRR : R ≤ P.R0.card := by omega
  have hRm : R ≤ Rm := by omega
  obtain ⟨T0, hT0, hT0c, hT0l⟩ := exists_even_removal P.R0 (fun (i : Fin d) z => z i) l
    (P.M ^ (d - 2) * P.Q) R P.R0_slice_le (by
      rw [Fintype.card_fin, Nat.mul_sub]
      have h1 : P.M ^ (d - 2) * P.Q * (d * R) ≤ P.M ^ (d - 2) * P.Q * (d * Rm) := by gcongr
      have h2 : l * R ≤ l * Rm := by gcongr
      have h3 := Nat.mul_le_mul_left l hR0
      omega) hRR
  let lat1 : Finset (Fin d → ℤ) := (univ : Finset (Fin d)).biUnion fun i =>
    (Ico (0 : ℤ) P.w).biUnion fun c => T i c
  have mem1 : ∀ z, z ∈ lat1 ↔ ∃ i c, (0 ≤ c ∧ c < (P.w : ℤ)) ∧ z ∈ T i c := by
    intro z; simp [lat1]
  have hTm : ∀ i c z, 0 ≤ c → c < (P.w : ℤ) → z ∈ T i c → z ∈ P.box ∧ Lam P.m z ∧ z i = c ∧
      ∀ l, l ≠ i → (P.w : ℤ) ≤ z l := by
    intro i c z h0 h1 hz
    have := (hT i c h0 h1).1 hz
    rwa [Par.S1, mem_filter] at this
  have hRm' : ∀ z ∈ P.R0 \ T0, z ∈ P.box ∧ Lam P.m z ∧ ∀ l, (P.w : ℤ) ≤ z l := by
    intro z hz
    have := (mem_sdiff.1 hz).1
    rwa [Par.R0, mem_filter] at this
  have hslice : ∀ (i : Fin d) (c : ℤ), 0 ≤ c → c < P.w →
      (lat1 ∪ (P.R0 \ T0)).filter (fun z => z i = c) = T i c := by
    intro i c h0 h1
    ext z
    rw [mem_filter, mem_union, mem1]
    constructor
    · rintro ⟨h | h, h3⟩
      · obtain ⟨j, c', ⟨h4, h5⟩, h6⟩ := h
        have h7 := hTm j c' z h4 h5 h6
        by_cases hij : i = j
        · subst hij; rw [← h3, h7.2.2.1]; exact h6
        · have := h7.2.2.2 i hij; omega
      · have := (hRm' z h).2.2 i; omega
    · intro h
      exact ⟨Or.inl ⟨i, c, ⟨h0, h1⟩, h⟩, (hTm i c z h0 h1 h).2.2.1⟩
  have hdisj : Disjoint lat1 (P.R0 \ T0) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨j, c', ⟨h4, h5⟩, h6⟩ := (mem1 z).1 h1
    have := (hRm' z h2).2.2 j
    have := (hTm j c' z h4 h5 h6).2.2.1
    omega
  have hcard1 : lat1.card + d * Sw = d * (P.w * B) := by
    have h1 : lat1.card = ∑ i : Fin d, ∑ c ∈ Ico (0 : ℤ) P.w, (B - P.ss i c) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun c hc => ?_
          rw [mem_Ico] at hc; exact (hT i c hc.1 hc.2).2
        · intro c hc c' hc' hne
          rw [Finset.mem_coe, mem_Ico] at hc hc'
          refine Finset.disjoint_left.2 fun z h1 h2 => ?_
          exact hne ((hTm i c z hc.1 hc.2 h1).2.2.1.symm.trans (hTm i c' z hc'.1 hc'.2 h2).2.2.1)
      · intro i _ j _ hne
        refine Finset.disjoint_left.2 fun z h1 h2 => ?_
        rw [mem_biUnion] at h1 h2
        obtain ⟨c, hc, h1⟩ := h1
        obtain ⟨c', hc', h2⟩ := h2
        rw [mem_Ico] at hc hc'
        have a1 := (hTm i c z hc.1 hc.2 h1).2.2.1
        have a2 := (hTm j c' z hc'.1 hc'.2 h2).2.2.2 i hne
        omega
    have h2 : ∀ i : Fin d, ∑ c ∈ Ico (0 : ℤ) P.w, (B - P.ss i c) + Sw = P.w * B := by
      intro i
      rw [hSw, ← P.ss_sum i, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hssB i c), Finset.sum_const,
        Int.card_Ico, smul_eq_mul]
      simp
    have h3 : ∑ _i : Fin d, Sw = d * Sw := by simp
    rw [h1, ← h3, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h2 i]; simp
  refine ⟨⟨lat1 ∪ (P.R0 \ T0), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    rcases mem_union.1 hz with h | h
    · obtain ⟨j, c', ⟨h4, h5⟩, h6⟩ := (mem1 z).1 h
      exact (hTm j c' z h4 h5 h6).1
    · exact (hRm' z h).1
  · intro z hz
    rcases mem_union.1 hz with h | h
    · obtain ⟨j, c', ⟨h4, h5⟩, h6⟩ := (mem1 z).1 h
      exact (hTm j c' z h4 h5 h6).2.1
    · exact (hRm' z h).2.1
  · intro z hz i i' h1 h2
    rcases mem_union.1 hz with h | h
    · obtain ⟨j, c', ⟨h4, h5⟩, h6⟩ := (mem1 z).1 h
      have h7 := (hTm j c' z h4 h5 h6).2.2.2
      have a1 : i = j := by by_contra hc; have := h7 i hc; omega
      have a2 : i' = j := by by_contra hc; have := h7 i' hc; omega
      rw [a1, a2]
    · have := (hRm' z h).2.2 i; omega
  · intro i c h0 h1
    rw [hslice i c h0 h1, (hT i c h0 h1).2]
    exact Nat.sub_add_cancel (hssB i c)
  · intro i c h0 h1
    have h2 : (P.R0.filter (fun z => z i = c)).card ≤
        ((lat1 ∪ (P.R0 \ T0)).filter (fun z => z i = c)).card +
          (T0.filter (fun z => z i = c)).card := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro z hz
      rw [mem_filter] at hz
      rw [mem_union, mem_filter, mem_filter, mem_union, mem_sdiff]
      by_cases h : z ∈ T0
      · exact Or.inr ⟨h, hz.2⟩
      · exact Or.inl ⟨Or.inr ⟨hz.1, h⟩, hz.2⟩
    have h3 : P.S1 i c ⊆ P.R0.filter (fun z => z i = c) := by
      intro z hz
      rw [Par.S1, mem_filter] at hz
      refine mem_filter.2 ⟨mem_filter.2 ⟨hz.1, hz.2.1, fun l => ?_⟩, hz.2.2.1⟩
      by_cases hl : l = i
      · rw [hl, hz.2.2.1]; exact h0
      · exact hz.2.2.2 l hl
    have h4 := P.S1_ge i (c := c) (by omega) h1
    have h5 := card_le_card h3
    have h6 := hT0l i c
    omega
  · rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hT0, hT0c]
    omega

end DensityShiftD
