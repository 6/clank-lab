import GridCoefficients

/-!
# Matching a binary cube with any prescribed even axis multiplicities
-/

namespace GridParity.Cube
open Finset MvPolynomial
variable {I : Type*} [DecidableEq I] {s : Finset I}

lemma extract (o : s) (r : I → ℕ) (σ : Equiv.Perm ↥(left s))
    (t : Finset ↥(left s)) (m : Multiset I)
    (h : (∏ y ∈ t, B r (varsZ I) o (σ y) y).coeff m.toFinsupp ≠ 0) :
    Multiset.Rel (fun i y => bitEdge i (σ y).val (partner o y).val) m t.val := by
  induction t using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty, coeff_one] at h
    have hm : 0 = m.toFinsupp := by
      by_contra hn
      exact h (ite_eq_right hn)
    have he : m = 0 :=
      Multiset.toFinsupp.injective (hm.symm.trans Multiset.toFinsupp_zero.symm)
    rw [he]
    exact Multiset.Rel.zero
  | @insert y t hy ih =>
    rw [prod_insert hy] at h
    obtain ⟨i,he,w,rfl,hw⟩ := pick_entry o r _ _ _ _ h
    rw [insert_val_of_notMem hy]
    refine Multiset.Rel.cons ?_ (ih w hw)
    have hc : partner o y = partner i (σ y) := (partner o).eq_symm_apply.mp he
    rw [hc]
    exact fun _ hk => (off hk _).symm

omit [DecidableEq I] in
lemma all_endpoints {A : Type*} [Fintype A] {t : Finset I} (e : A ≃ ↥t) :
    univ.val.map (fun a => (e a).val) = t.val := by
  change univ.val.map (Subtype.val ∘ e) = t.val
  rw [← Multiset.map_map]
  have h : univ.val.map e = univ.val := congrArg Finset.val (map_univ_equiv e)
  rw [h, univ_eq_attach, attach_val, Multiset.attach_map_val]

theorem match_of_det (o : s) (r : I → ℕ) (m : Multiset I)
    (h : (B r (varsZ I) o).det.coeff m.toFinsupp ≠ 0) :
    Matching bitEdge s.powerset.val m := by
  obtain ⟨σ,hσ⟩ := pick_perm _ _ h
  let pair (y : left s) := ((σ y).val, (partner o y).val)
  refine ⟨univ.val.map pair, ?_, Multiset.rel_map_right.mpr (extract o r σ univ m hσ)⟩
  rw [Multiset.map_map, Multiset.map_map]
  exact (halves s).symm.trans
    (congrArg₂ (· + ·) (all_endpoints σ).symm (all_endpoints (partner o)).symm)

theorem binary (I : Type*) [DecidableEq I] [Fintype I] : Binary I := by
  intro s hs w hw hm
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  let o : s := ⟨i,hi⟩
  let r (j : I) := ((Fintype.equivFin I) j).val
  have hr : Function.Injective r := fun _ _ h => (Fintype.equivFin I).injective (Fin.ext h)
  apply match_of_det o r
  have hp := (positive w hm).ne'
  rw [hw] at hp
  rcases determinant r (varsZ I) o hr hs with he | he
  · rwa [he]
  · rwa [he, coeff_neg, neg_ne_zero]

#print axioms binary
end GridParity.Cube
