import Defant1243.PatternSplit
import Defant1243.Reduction

namespace Defant1243

open Unique231 Unique231.Defant

def descendingWord (ell : Nat) : List Nat := (List.range ell).reverse

private theorem descendingWord_pairwise (ell : Nat) :
    (descendingWord ell).Pairwise (· > ·) := by
  exact List.pairwise_reverse.mpr List.pairwise_lt_range

theorem descendingWord_mem (ell : Nat) : descendingWord ell ∈ language ell := by
  rw [mem_language]
  refine ⟨List.reverse_perm _, (avoids231_iff _).mpr ?_⟩
  intro a b c hs h
  have hp : [a,b].Sublist (descendingWord ell) :=
    (List.sublist_append_left [a,b] [c]).trans hs
  have hab := (descendingWord_pairwise ell).forall_sublist hp
  omega

private theorem eq_descendingWord {ell : Nat} {L : List Nat}
    (hl : L ∈ language ell) (hd : L.Pairwise (· > ·)) :
    L = descendingWord ell :=
  ((mem_language.mp hl).1.trans (List.reverse_perm _).symm).eq_of_pairwise
    (fun _ _ ha hb => by omega) hd (descendingWord_pairwise ell)

private theorem height_descendingWord (ell : Nat) :
    stackHeight (descendingWord ell) = some ell := by
  induction ell with
  | zero => rfl
  | succ ell ih =>
    have hr := language_lt (descendingWord_mem ell)
    have hd : descendingWord (ell+1) = ell :: descendingWord ell := by
      simp [descendingWord, List.range_succ, List.reverse_append]
    rw [hd, stackHeight_max_nil _ _ hr, ih]
    rfl

theorem language_zero : language 0 = {[]} := by
  ext w
  rw [mem_language]
  simp only [List.range_zero, List.perm_nil, Finset.mem_singleton]
  constructor
  · exact And.left
  · rintro rfl
    exact ⟨rfl, (avoids231_iff _).mpr (by simp)⟩

private theorem ne_nil_of_language {n : Nat} {w : List Nat}
    (hn : 0 < n) (hw : w ∈ language n) : w ≠ [] := by
  rintro rfl
  have := language_length hw
  simp_all

private theorem bounds {n ell : Nat} {L R : List Nat}
    (he : ell ≤ n) (hl : L ∈ language ell) (hr : R ∈ language (n-ell)) :
    (∀ x ∈ L, x < n) ∧
      (∀ y ∈ R.map (·+ell), y < n) ∧
      (∀ x ∈ L, ∀ y ∈ R.map (·+ell), x < y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have := language_lt hl x hx
    omega
  · intro y hy
    obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hy
    have := language_lt hr r hm
    omega
  · intro x hx y hy
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy
    have := language_lt hl x hx
    omega

private theorem avoids1243_of_avoids132 {w : List Nat} (h : avoids132 w) :
    avoids1243 w := by
  intro a b c d hs ⟨_, hbd, hdc⟩
  exact h b c d ((List.Sublist.cons a (List.Sublist.refl [b,c,d])).trans hs)
    ⟨hbd, hdc⟩

private theorem height_empty_left {n h : Nat} {R : List Nat} (hr : R ∈ language n) :
    stackHeight (assemble n (0,[],R)) = some (h+1) ↔
      stackHeight R = some h := by
  change stackHeight (n :: R.map (·+0)) = _ ↔ _
  rw [stackHeight_max_nil, stackHeight_add]
  · cases stackHeight R <;> simp
  · intro y hy
    obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hy
    simpa using language_lt hr r hm

private theorem height_empty_right {n h : Nat} {L : List Nat}
    (hn : 0 < n) (hl : L ∈ language n) :
    stackHeight (assemble n (n,L,[])) = some (h+1) ↔
      stackHeight L = some (h+2) := by
  change stackHeight (L ++ n :: []) = _ ↔ _
  rw [stackHeight_split _ _ _ (language_lt hl) (by simp)]
  rw [ite_eq_right (ne_nil_of_language hn hl)]
  change ((stackHeight L).bind fun j =>
    if 2 ≤ j then (some (0 : Nat)).map (fun k => j-1+k) else none) = _ ↔ _
  cases hh : stackHeight L with
  | none => simp
  | some j =>
    by_cases hj : 2 ≤ j
    · simp [hj]
    · simp [hj]
      omega

private theorem split1243 {n ell : Nat} {L R : List Nat}
    (he : ell ≤ n) (hl : L ∈ language ell) (hr : R ∈ language (n-ell)) :
    avoids1243 (assemble n (ell,L,R)) ↔
      avoids1243 L ∧ avoids1243 R ∧
        (L ≠ [] → R ≠ [] → L.Pairwise (· > ·) ∧ avoids132 R) := by
  obtain ⟨hl', hr', sep⟩ := bounds he hl hr
  unfold assemble
  have nd : L.Nodup := (mem_language.mp hl).1.nodup_iff.mpr List.nodup_range
  rw [avoids1243_split hl' hr' sep nd, avoids1243_add]
  simp only [avoids132_add, ne_eq, List.map_eq_nil_iff]

private theorem split132 {n ell : Nat} {L R : List Nat}
    (he : ell ≤ n) (hl : L ∈ language ell) (hr : R ∈ language (n-ell)) :
    avoids132 (assemble n (ell,L,R)) ↔
      avoids132 L ∧ avoids132 R ∧ (L = [] ∨ R = []) := by
  obtain ⟨hl', hr', sep⟩ := bounds he hl hr
  unfold assemble
  rw [avoids132_split hl' hr' sep, avoids132_add]
  simp only [List.map_eq_nil_iff]

theorem A_empty_left {n h : Nat} {R : List Nat} (hr : R ∈ language n) :
    (avoids1243 (assemble n (0,[],R)) ∧ stackHeight (assemble n (0,[],R)) = some (h+1)) ↔
    (avoids1243 R ∧ stackHeight R = some h) := by
  rw [split1243 (Nat.zero_le n) (by simp [language_zero]) (by simpa using hr),
    height_empty_left hr]
  simp [avoids1243]

theorem B_empty_left {n h : Nat} {R : List Nat} (hr : R ∈ language n) :
    (avoids132 (assemble n (0,[],R)) ∧ stackHeight (assemble n (0,[],R)) = some (h+1)) ↔
    (avoids132 R ∧ stackHeight R = some h) := by
  rw [split132 (Nat.zero_le n) (by simp [language_zero]) (by simpa using hr),
    height_empty_left hr]
  simp [avoids132]

theorem A_empty_right {n h : Nat} {L : List Nat} (hn : 0 < n) (hl : L ∈ language n) :
    (avoids1243 (assemble n (n,L,[])) ∧ stackHeight (assemble n (n,L,[])) = some (h+1)) ↔
    (avoids1243 L ∧ stackHeight L = some (h+2)) := by
  rw [split1243 (Nat.le_refl n) hl (by simp [language_zero]), height_empty_right hn hl]
  simp [avoids1243]

theorem B_empty_right {n h : Nat} {L : List Nat} (hn : 0 < n) (hl : L ∈ language n) :
    (avoids132 (assemble n (n,L,[])) ∧ stackHeight (assemble n (n,L,[])) = some (h+1)) ↔
    (avoids132 L ∧ stackHeight L = some (h+2)) := by
  rw [split132 (Nat.le_refl n) hl (by simp [language_zero]), height_empty_right hn hl]
  simp [avoids132]

private theorem height_mixed {n ell h : Nat} {R : List Nat} (he : 0 < ell)
    (hen : ell < n) (hr : R ∈ language (n-ell)) :
    stackHeight (assemble n (ell,descendingWord ell,R)) = some (h+1) ↔
      (2 ≤ ell ∧ ell ≤ h+1) ∧ stackHeight R = some (h+2-ell) := by
  have hd := descendingWord_mem ell
  obtain ⟨hl', hr', _⟩ := bounds (Nat.le_of_lt hen) hd hr
  change stackHeight (descendingWord ell ++ n :: R.map (·+ell)) = _ ↔ _
  rw [stackHeight_split _ _ _ hl' hr', ite_eq_right (ne_nil_of_language he hd),
    height_descendingWord, stackHeight_add]
  by_cases hj : 2 ≤ ell
  · cases hs : stackHeight R with
    | none => simp [hj]
    | some j =>
      have hrn := ne_nil_of_language (by omega : 0 < n-ell) hr
      have hjpos : 0 < j := by
        by_contra! hn
        have hz : j = 0 := by omega
        exact hrn ((height_zero_iff R).mp (hz ▸ hs))
      simp [hj]
      omega
  · simp [hj]

theorem A_mixed {n ell h : Nat} {L R : List Nat} (he : 0 < ell) (hen : ell < n)
    (hl : L ∈ language ell) (hr : R ∈ language (n-ell)) :
    (avoids1243 (assemble n (ell,L,R)) ∧ stackHeight (assemble n (ell,L,R)) = some (h+1)) ↔
    (L = descendingWord ell ∧ (2 ≤ ell ∧ ell ≤ h+1) ∧
      (avoids132 R ∧ stackHeight R = some (h+2-ell))) := by
  have hs := split1243 (Nat.le_of_lt hen) hl hr
  constructor
  · rintro ⟨ha, hh⟩
    have ⟨hd, hb⟩ := (hs.mp ha).2.2 (ne_nil_of_language he hl)
      (ne_nil_of_language (by omega) hr)
    have hl' := eq_descendingWord hl hd
    subst L
    have ⟨hj, hh'⟩ := (height_mixed he hen hr).mp hh
    exact ⟨rfl, hj, hb, hh'⟩
  · rintro ⟨rfl, hj, hb, hh⟩
    have hd := descendingWord_pairwise ell
    exact ⟨hs.mpr ⟨descending_avoids1243 hd, avoids1243_of_avoids132 hb, fun _ _ => ⟨hd, hb⟩⟩,
      (height_mixed he hen hr).mpr ⟨hj, hh⟩⟩

theorem B_mixed {n ell : Nat} {L R : List Nat} (he : 0 < ell) (hen : ell < n)
    (hl : L ∈ language ell) (hr : R ∈ language (n-ell)) :
    ¬ avoids132 (assemble n (ell,L,R)) := by
  intro ha
  rcases ((split132 (Nat.le_of_lt hen) hl hr).mp ha).2.2 with hn | hn
  · exact ne_nil_of_language he hl hn
  · exact ne_nil_of_language (by omega) hr hn

end Defant1243
