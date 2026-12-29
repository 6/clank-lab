import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Replicate
/-!
# Hall with repeated slots and repeated labels

An occurrence of a support requires one label. Its direction can be any member
of that support accepted by that label. The same statement is used to allocate
requests to slots and to assign the two-edge units after parity repair.
-/

namespace GridParity
open Finset
variable {I Y : Type*} [DecidableEq I]

lemma filter_occurrences {X : Type*} [DecidableEq X] (m : Multiset X)
    (p : X → Prop) [DecidablePred p] :
    (m.filter p).card = (univ.filter fun x : m => p (x : X)).card := by
  have h := Multiset.filter_map p (fun x : m => (x : X)) univ.val
  rw [Multiset.map_univ_coe] at h
  rw [h, Multiset.card_map]
  rfl

theorem hall (u : Multiset (Finset I)) (v : Multiset Y)
    (ok : I → Y → Prop) [DecidableRel ok] (ht : u.card = v.card)
    (h : ∀ A : Finset I, (u.filter (· ⊆ A)).card ≤
      (v.filter fun y => ∃ i ∈ A, ok i y).card) :
    Multiset.Rel (fun s y => ∃ i ∈ s, ok i y) u v := by
  classical
  let N (s : u) := univ.filter fun y : v => ∃ i ∈ (s : Finset I), ok i y
  have hall' : ∀ T : Finset u, T.card ≤ (T.biUnion N).card := by
    intro T
    let A := T.biUnion (fun s : u => (s : Finset I))
    apply le_trans _ ((h A).trans _)
    · rw [filter_occurrences]
      apply card_le_card
      exact fun s hs => mem_filter.mpr ⟨mem_univ _, fun i hi => mem_biUnion.mpr ⟨s, hs, hi⟩⟩
    · rw [filter_occurrences]
      apply card_le_card
      intro y hy
      obtain ⟨i, hi, hyi⟩ := (mem_filter.mp hy).2
      obtain ⟨s, hs, his⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, i, his, hyi⟩⟩
  obtain ⟨f, hf, hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall'
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simpa using ht⟩)
  have he : (univ : Finset u).val.map (fun x => (e x : Y)) = v := by
    have hmap := congrArg (fun S : Finset v => S.val.map (fun y : v => (y : Y)))
      (map_univ_equiv e)
    simp only [map_val, Multiset.map_map, Multiset.map_univ_coe] at hmap
    exact hmap
  have hr : Multiset.Rel (fun (s : Finset I) (y : Y) => ∃ i ∈ s, ok i y)
      (univ.val.map fun x : u => (x : Finset I))
      (univ.val.map fun x : u => (e x : Y)) := by
    apply Multiset.rel_map.mpr
    exact Multiset.rel_refl_of_refl_on fun x _ => (mem_filter.mp (hN x)).2
  rwa [Multiset.map_univ_coe, he] at hr

#print axioms hall
end GridParity
