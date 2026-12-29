import GridConjecture
import BacherPrimePower.Restate

/-!
# The same criterion for unordered edges

Use exactly the earlier graph statement and multiset definitions.
For the converse, orient the chosen edges using quotient representatives
and index them once each. This orientation does not affect their lengths.
-/

namespace BacherPrimePower.Restate
open Finset

theorem PP_iff {v n : ℕ} (hv : v = 2*n+1) (L : Multiset ℕ)
    (hc : L.card = n) (hr : ∀ d ∈ L, 1 ≤ d ∧ d ≤ n) :
    Realizes v n L ↔ Adm v L := by
  subst v
  constructor
  · rintro ⟨F, ⟨hF, hn, hd⟩, rfl⟩
    let e : Fin n ≃ ↥F := (F.equivFinOfCardEq hF).symm
    let a (i : Fin n) := (e i).val.out.1
    let b (i : Fin n) := (e i).val.out.2
    have he (i : Fin n) : s(a i, b i) = (e i).val := by
      exact Quot.out_eq (e i).val
    have hne (i) : a i ≠ b i := by
      intro h
      exact hn _ (e i).property ((he i) ▸ Sym2.mk_isDiag_iff.mpr h)
    let g := Sum.elim a b
    let idx : Fin n ⊕ Fin n → Fin n := Sum.elim id id
    have hg (k) : g k ∈ (e (idx k)).val := by
      cases k with
      | inl i => exact Sym2.out_fst_mem (e i).val
      | inr i => exact Sym2.out_snd_mem (e i).val
    have hi : Function.Injective g := by
      intro k l h
      have hl : idx k = idx l := by
        apply e.injective
        apply Subtype.ext
        exact hd _ (e (idx k)).property _ (e (idx l)).property _ (hg k) (by rw [h]; exact hg l)
      cases k <;> cases l <;> simp only [idx, Sum.elim_inl, Sum.elim_inr, id] at hl <;> subst_vars
      · rfl
      · exact absurd h (hne _)
      · exact absurd h.symm (hne _)
      · rfl
    let f : Fin n ↪ Sym2 (Fin (2*n+1)) := e.toEmbedding.trans (Function.Embedding.subtype _)
    have him : univ.map f = F := by
      ext z
      rw [mem_map]
      constructor
      · rintro ⟨i, _, rfl⟩
        exact (e i).property
      intro hz
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      exact ⟨i, mem_univ _, congrArg Subtype.val hi⟩
    let l := len (2*n+1) ∘ f
    have hl (i) : zmodDist (2*n+1) (a i) (b i) = l i := by
      exact (zmodDist_val (n := n) (a i) (b i)).trans (congrArg (len (2*n+1)) (he i))
    intro d h
    have bound := divisor_condition (x := a) (y := b) hi l hl d h
    have hvd := Nat.le_of_dvd (by omega : 0 < 2*n+1) h
    rw [← him, map_val, Multiset.map_map, Multiset.filter_map, Multiset.card_map]
    change 2 * (univ.filter fun i => d ∣ l i).card + d ≤ _
    omega
  intro ha
  obtain ⟨f, rfl⟩ := exists_fn L hc
  obtain ⟨p, hi, hp⟩ := pasotti_pellegrini rfl f (fun j => hr _ (by simp)) (adm_fn f ha)
  exact bridge rfl f p hi hp

#print axioms PP_iff
end BacherPrimePower.Restate
