import HomPruneTerminal
import HomTree

open SimpleGraph SimpleGraph.Walk

namespace HomPrune

variable {V : Type*} {G : SimpleGraph V} {D : Set V} {parent : V}

def induceInclusion (A : Set V) : G.induce A →g G where
  toFun := Subtype.val
  map_rel' := by intro u v h; exact h

theorem acyclic_induce (hG : G.IsAcyclic) (A : Set V) : (G.induce A).IsAcyclic := by
  intro v q hq
  exact hG (q.map (induceInclusion A)) (hq.map Subtype.val_injective)

theorem path_avoids_sibling_leaves (hD : SiblingLeaves G D parent)
    {a b : V} (ha : a ∉ D) (hb : b ∉ D) (q : G.Walk a b) (hq : q.IsPath) :
    ∀ x ∈ q.support, x ∉ D := by
  intro x hx hxd
  obtain ⟨i, hxi, hi⟩ := mem_support_iff_exists_getVert.mp hx
  have hipos : 0 < i := by
    by_contra hz
    have he : i = 0 := by omega
    subst i
    exact ha (by simpa only [getVert_zero] using (show q.getVert 0 ∈ D from hxi.symm ▸ hxd))
  have hilt : i < q.length := by
    rcases hi.lt_or_eq with hi' | he
    · exact hi'
    · subst i
      exact False.elim (hb (by simpa only [getVert_length] using (show q.getVert q.length ∈ D from hxi.symm ▸ hxd)))
  have hprev := q.adj_getVert_succ (i := i-1) (by omega)
  have hnext := q.adj_getVert_succ hilt
  rw [show i-1+1=i by omega, hxi] at hprev
  rw [hxi] at hnext
  have hp := (hD.adj_iff_parent x hxd _).mp hprev.symm
  have hn := (hD.adj_iff_parent x hxd _).mp hnext
  have he : i-1 = i+1 := hq.getVert_injOn
      (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) (hp.trans hn.symm)
  omega

theorem reachable_induce_of_support (A : Set V) {a b : V} (q : G.Walk a b)
    (hs : ∀ x ∈ q.support, x ∈ A) (ha : a ∈ A) (hb : b ∈ A) :
    (G.induce A).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction q with
  | nil => exact .rfl
  | @cons a c b hac q ih =>
    have hc : c ∈ A := hs c (by simp [support_cons])
    have hs' : ∀x∈q.support, x∈A := fun x hx => hs x (by simp [support_cons,hx])
    obtain ⟨r⟩ := ih hs' hc hb
    exact ⟨r.cons (show (G.induce A).Adj ⟨a,ha⟩ ⟨c,hc⟩ from hac)⟩

/-- Deleting siblings neither splits nor merges the surviving components. -/
theorem reachable_delete_iff (hD : SiblingLeaves G D parent) (a b : ↥(Dᶜ : Set V)) :
    (G.induce Dᶜ).Reachable a b ↔ G.Reachable a.val b.val := by
  constructor
  · exact SimpleGraph.Reachable.map (induceInclusion Dᶜ)
  · intro hr
    obtain ⟨q,hq⟩ := hr.exists_isPath
    exact reachable_induce_of_support Dᶜ q
        (path_avoids_sibling_leaves hD a.property b.property q hq) a.property b.property

/-- Each original component has at least one surviving vertex. -/
theorem component_survives (hD : SiblingLeaves G D parent) (v : V) :
    ∃ w : ↥(Dᶜ : Set V), G.Reachable v w.val := by
  classical
  by_cases hv : v ∈ D
  · refine ⟨⟨parent,hD.parent_outside⟩,?_⟩
    exact ((hD.adj_iff_parent v hv parent).mpr rfl).reachable
  · exact ⟨⟨v,hv⟩,.rfl⟩

#print axioms acyclic_induce
#print axioms path_avoids_sibling_leaves
#print axioms reachable_delete_iff
#print axioms component_survives

end HomPrune
