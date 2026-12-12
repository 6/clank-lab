import Defant4321.Challenge

namespace Defant4321

open Unique231 Unique231.Defant

theorem boundedDecrease_nil (d : Nat) : boundedDecrease d [] := by
  intro v hv _
  simp [List.sublist_nil.mp hv]

theorem boundedDecrease.sublist {d : Nat} {u w : List Nat}
    (hw : boundedDecrease d w) (hu : u.Sublist w) : boundedDecrease d u :=
  fun v hv hdec => hw v (hv.trans hu) hdec

theorem avoids4321_iff_boundedDecrease (w : List Nat) :
    avoids4321 w ↔ boundedDecrease 3 w := by
  constructor
  · intro ha v hv hd
    by_contra! hlen
    match v with
    | a :: b :: c :: e :: tail =>
      have hp : [a,b,c,e].Sublist (a :: b :: c :: e :: tail) :=
        List.sublist_append_left [a,b,c,e] tail
      have hd' := hd.sublist hp
      obtain ⟨hba, htail⟩ := List.pairwise_cons.mp hd'
      obtain ⟨hcb, htail⟩ := List.pairwise_cons.mp htail
      exact ha ⟨a,b,c,e,hp.trans hv,
        (List.pairwise_cons.mp htail).1 e (by simp), hcb c (by simp), hba b (by simp)⟩
    | [] | [_] | [_,_] | [_,_,_] => simp_all
  · rintro hw ⟨a,b,c,e,hs,hec,hcb,hba⟩
    have hd : [a,b,c,e].Pairwise (· > ·) := by
      simp [List.pairwise_cons]
      omega
    have := hw _ hs hd
    simp at this

theorem boundedDecrease_add (d k : Nat) (w : List Nat) :
    boundedDecrease d (w.map (· + k)) ↔ boundedDecrease d w := by
  constructor
  · intro hw v hv hd
    simpa using hw _ (hv.map (· + k)) (by simpa [List.pairwise_map] using hd)
  · intro hw v hv hd
    obtain ⟨u, hu, rfl⟩ := List.sublist_map_iff.mp hv
    simpa using hw u hu (by simpa [List.pairwise_map] using hd)

private theorem boundedDecrease_cons_max {d M : Nat} {R : List Nat}
    (hR : ∀ y ∈ R, y < M) :
    boundedDecrease (d + 1) (M :: R) ↔ boundedDecrease d R := by
  constructor
  · intro hw v hv hd
    have hdec : (M :: v).Pairwise (· > ·) :=
      List.pairwise_cons.mpr ⟨fun y hy => hR y (hv.subset hy), hd⟩
    have hlen := hw _ (hv.cons_cons M) hdec
    simpa using hlen
  · intro hw v hv hd
    rcases List.sublist_cons_iff.mp hv with hv | ⟨u, rfl, hu⟩
    · exact Nat.le_succ_of_le (hw _ hv hd)
    · simpa using hw _ hu (List.pairwise_cons.mp hd).2

private theorem boundedDecrease_append_separated {d : Nat} {L S : List Nat}
    (hsep : ∀ x ∈ L, ∀ y ∈ S, x < y) :
    boundedDecrease d (L ++ S) ↔ boundedDecrease d L ∧ boundedDecrease d S := by
  constructor
  · intro hw
    exact ⟨hw.sublist (List.sublist_append_left _ _),
      hw.sublist (List.sublist_append_right _ _)⟩
  · rintro ⟨hL,hS⟩ v hv hd
    obtain ⟨u, s, rfl, hu, hs⟩ := List.sublist_append_iff.mp hv
    cases u with
    | nil => exact hS _ hs hd
    | cons x xs =>
      cases s with
      | nil => simpa using hL _ hu (by simpa using hd)
      | cons y ys =>
        have hxy := (List.pairwise_append.mp hd).2.2 x (by simp) y (by simp)
        have := hsep x (hu.subset (by simp)) y (hs.subset (by simp))
        omega

/-- Split an actual word at its maximum, with every left letter below every right letter. -/
theorem boundedDecrease_max_split {d M : Nat} {L S : List Nat}
    (hL : ∀ x ∈ L, x < M) (hS : ∀ y ∈ S, y < M)
    (hsep : ∀ x ∈ L, ∀ y ∈ S, x < y) :
    boundedDecrease (d + 1) (L ++ M :: S) ↔
      boundedDecrease (d + 1) L ∧ boundedDecrease d S := by
  rw [boundedDecrease_append_separated, boundedDecrease_cons_max hS]
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hL x hx
  · exact hsep x hx y hy

theorem assemble_bounds {n ell : Nat} {L R : List Nat}
    (he : ell ≤ n) (hl : L ∈ language ell) (hr : R ∈ language (n - ell)) :
    (∀ x ∈ L, x < n) ∧ (∀ y ∈ R.map (· + ell), y < n) ∧
      (∀ x ∈ L, ∀ y ∈ R.map (· + ell), x < y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact Nat.lt_of_lt_of_le (language_lt hl x hx) he
  · intro y hy
    obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hy
    have := language_lt hr r hm
    omega
  · intro x hx y hy
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy
    have := language_lt hl x hx
    omega

/-- The bound on the right passes unchanged from the actual labels to canonical labels. -/
theorem boundedDecrease_assemble {d n ell : Nat} {L R : List Nat}
    (he : ell ≤ n) (hl : L ∈ language ell) (hr : R ∈ language (n - ell)) :
    boundedDecrease (d + 1) (assemble n (ell,L,R)) ↔
      boundedDecrease (d + 1) L ∧ boundedDecrease d R := by
  obtain ⟨hL,hS,hsep⟩ := assemble_bounds he hl hr
  change boundedDecrease (d + 1) (L ++ n :: R.map (· + ell)) ↔ _
  rw [boundedDecrease_max_split hL hS hsep, boundedDecrease_add]

theorem physical_card_eq_wordsAt {n : Nat} (hn : 0 < n) :
    (physical n).card = (wordsAt 3 n 1).card := by
  classical
  have hf : physical n = (family n).filter (fun p => avoids4321 (word p)) := by
    ext p
    simp only [physical, Finset.mem_filter, Finset.mem_univ, true_and, mem_family]
    tauto
  have he : (physical n).image word = wordsAt 3 n 1 := by
    rw [hf, ← Finset.filter_image (p := avoids4321), family_words hn]
    ext w
    simp only [wordsAt, Finset.mem_filter, avoids4321_iff_boundedDecrease]
    tauto
  rw [← he, Finset.card_image_of_injOn word_injective.injOn]

theorem physicalBridge (k : Nat) :
    (physical (2*k+1)).card = (wordsAt 3 (2*k+1) 1).card :=
  physical_card_eq_wordsAt (by omega)

theorem inputs_of_extract
    (extract : ∀ k : Nat, (wordsAt 3 (2*k+1) 1).card = a056010 k) : Inputs :=
  ⟨physicalBridge, extract⟩

end Defant4321
