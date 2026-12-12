import Defant4321.BoundedSplit

namespace Defant4321

open Unique231 Unique231.Defant

theorem language_zero : language 0 = {[]} := by
  ext w
  simp only [mem_language, List.range_zero, List.perm_nil, Finset.mem_singleton]
  exact ⟨And.left, fun hw => ⟨hw, hw ▸ rfl⟩⟩

theorem mem_wordsAt {d n h : Nat} {w : List Nat} :
    w ∈ wordsAt d n h ↔ w ∈ language n ∧
      boundedDecrease d w ∧ stackHeight w = some h := by
  classical
  simp only [wordsAt, Finset.mem_filter]

theorem assemble_mem_language {n ell : Nat} {L R : List Nat}
    (he : ell ≤ n) (hl : L ∈ language ell) (hr : R ∈ language (n - ell)) :
    assemble n (ell,L,R) ∈ language (n + 1) := by
  rw [language_succ]
  exact Finset.mem_image.mpr ⟨_, mem_parts.mpr ⟨he, hl, hr⟩, rfl⟩

theorem stackHeight_assemble {n ell : Nat} {L R : List Nat}
    (he : ell ≤ n) (hl : L ∈ language ell) (hr : R ∈ language (n - ell)) :
    stackHeight (assemble n (ell,L,R)) =
      combine ell (stackHeight L) (stackHeight R) := by
  obtain ⟨hL,hS,_⟩ := assemble_bounds he hl hr
  have hnil : L = [] ↔ ell = 0 := by
    rw [← language_length hl, List.length_eq_zero_iff]
  unfold assemble combine
  rw [stackHeight_split _ _ _ hL hS, stackHeight_add, if_congr hnil rfl rfl]

theorem wordsAt_empty_left {d n h : Nat} {R : List Nat}
    (hr : R ∈ language n) :
    assemble n (0,[],R) ∈ wordsAt (d + 1) (n + 1) h ↔
      0 < h ∧ R ∈ wordsAt d n (h - 1) := by
  have he : 0 ≤ n := Nat.zero_le n
  have hl : [] ∈ language 0 := by simp [language_zero]
  have hr' : R ∈ language (n - 0) := by simpa using hr
  rw [mem_wordsAt, mem_wordsAt, boundedDecrease_assemble he hl hr',
    stackHeight_assemble he hl hr']
  simp only [assemble_mem_language he hl hr', hr, boundedDecrease_nil, true_and,
    combine]
  cases stackHeight R with
  | none => simp
  | some r =>
    simp
    exact ⟨fun ⟨hd, heq⟩ => ⟨by omega, hd, by omega⟩,
      fun ⟨hp, hd, heq⟩ => ⟨hd, by omega⟩⟩

/-- A successful split with a nonempty left block gives a unique pair of heights.
The index t measures the left height after the maximum merges its top two trees. -/
theorem wordsAt_nonempty_left {d n h ell : Nat} {L R : List Nat}
    (he : ell ≤ n) (he' : 0 < ell)
    (hl : L ∈ language ell) (hr : R ∈ language (n - ell)) :
    assemble n (ell,L,R) ∈ wordsAt (d + 1) (n + 1) h ↔
      ∃ t, 0 < t ∧ t ≤ h ∧
        L ∈ wordsAt (d + 1) ell (t + 1) ∧ R ∈ wordsAt d (n - ell) (h - t) := by
  have he0 := Nat.ne_of_gt he'
  rw [mem_wordsAt, boundedDecrease_assemble he hl hr, stackHeight_assemble he hl hr]
  simp only [assemble_mem_language he hl hr, true_and, combine, ite_eq_right he0]
  constructor
  · rintro ⟨⟨hdl,hdr⟩, hs⟩
    cases hL : stackHeight L with
    | none => simp [hL] at hs
    | some l =>
      by_cases hl2 : 2 ≤ l
      · cases hR : stackHeight R with
        | none => simp [hL, hR] at hs
        | some r =>
          simp [hL, hR, hl2] at hs
          exact ⟨l - 1, by omega, by omega,
            mem_wordsAt.mpr ⟨hl, hdl, by rw [hL]; congr 1; omega⟩,
            mem_wordsAt.mpr ⟨hr, hdr, by rw [hR]; congr 1; omega⟩⟩
      · simp [hL, hl2] at hs
  · rintro ⟨t, ht, hth, hL, hR⟩
    obtain ⟨_, hdl, hL⟩ := mem_wordsAt.mp hL
    obtain ⟨_, hdr, hR⟩ := mem_wordsAt.mp hR
    refine ⟨⟨hdl, hdr⟩, ?_⟩
    have h2 : 2 ≤ t + 1 := by omega
    simp [hL, hR, h2]
    omega

theorem idxOf_assemble {n ell : Nat} {L R : List Nat}
    (he : ell ≤ n) (hl : L ∈ language ell) :
    (assemble n (ell,L,R)).idxOf n = ell := by
  have hnot : n ∉ L := fun hx => Nat.not_lt_of_ge he (language_lt hl n hx)
  simp [assemble, List.idxOf_append, hnot, language_length hl]

theorem take_assemble {n ell : Nat} {L R : List Nat} (hl : L ∈ language ell) :
    (assemble n (ell,L,R)).take ell = L := by
  rw [← language_length hl]
  simp [assemble]

end Defant4321
