import HomForestPath
import HomPruneComponents

open SimpleGraph SimpleGraph.Walk

namespace HomForestStar

variable {V : Type*} {G : SimpleGraph V}

/-- A radius-one center; on a forest this is precisely a star, including K₁ and K₂. -/
def IsStar (G : SimpleGraph V) : Prop := ∃ c, ∀ v, v = c ∨ G.Adj c v

theorem star_paths_short (hG : G.IsAcyclic) (hs : IsStar G)
    {a b : V} (q : G.Walk a b) (hq : q.IsPath) : q.length ≤ 2 := by
  obtain ⟨c,hc⟩ := hs
  have walks : ∀ v, ∃ r : G.Walk c v, r.length ≤ 1 := by
    intro v
    rcases hc v with rfl | hv
    · exact ⟨.nil,by simp⟩
    · exact ⟨hv.toWalk,by simp⟩
  obtain ⟨r,hr⟩ := walks a
  obtain ⟨s,hs⟩ := walks b
  rw [HomTree.length_geodesic hG q hq]
  have h := SimpleGraph.dist_le (r.reverse.append s)
  simp only [length_append,length_reverse] at h
  omega

variable [Fintype V]

/-- This is a componentwise criterion and therefore also applies to disconnected forests. -/
theorem connected_short_paths_star (hG : G.IsAcyclic) (hc : G.Connected)
    (hshort : ∀ a b (q : G.Walk a b), q.IsPath → q.length ≤ 2) : IsStar G := by
  classical
  letI := hc.nonempty
  obtain ⟨a,b,q,hq,hmax⟩ := HomForestGeometry.longest_path (G := G) (Classical.arbitrary V)
  cases q with
  | nil =>
    refine ⟨a,fun w => Or.inl ?_⟩
    obtain ⟨r,hr⟩ := (hc a w).exists_isPath
    exact (r.eq_of_length_eq_zero (by have h := hmax a w r hr; simpa using h)).symm
  | @cons a c b hac r =>
    cases r with
    | nil =>
      refine ⟨a,fun w => ?_⟩
      obtain ⟨s,hs⟩ := (hc a w).exists_isPath
      have hl : s.length ≤ 1 := by simpa using hmax a w s hs
      by_cases hz : s.length = 0
      · exact Or.inl (s.eq_of_length_eq_zero hz).symm
      · exact Or.inr (s.adj_of_length_eq_one (by omega))
    | @cons c d b hcd s =>
      have hacd : a ≠ d := by
        have hnot := (cons_isPath_iff hac (s.cons hcd)).mp hq |>.2
        intro h
        exact hnot (by simp [support_cons,h])
      refine ⟨c, fun w => ?_⟩
      obtain ⟨t,ht⟩ := (hc c w).exists_isPath
      cases t with
      | nil => exact Or.inl rfl
      | @cons c x w hcx t =>
        by_cases hzero : t.length = 0
        · exact Or.inr ((t.eq_of_length_eq_zero hzero) ▸ hcx)
        · exfalso
          obtain ⟨z,hcz,hzx⟩ : ∃ z, G.Adj c z ∧ z ≠ x := by
            by_cases hax : a = x
            · exact ⟨d,hcd,fun he => hacd (hax.trans he.symm)⟩
            · exact ⟨a,hac.symm,hax⟩
          have he := HomTree.extend_left_isPath hG hcx t ht hcz.symm hzx
          have hl := hshort _ _ _ he
          simp only [length_cons] at hl
          omega

/-- Exact finite forest-star criterion on each connected component. -/
theorem component_star_iff (hG : G.IsAcyclic) (c : G.ConnectedComponent) :
    IsStar (G.induce c.supp) ↔
      ∀ a b (q : (G.induce c.supp).Walk a b), q.IsPath → q.length ≤ 2 := by
  classical
  constructor
  · intro hs a b q hq
    exact star_paths_short (HomPrune.acyclic_induce hG c.supp) hs q hq
  · exact connected_short_paths_star (HomPrune.acyclic_induce hG c.supp)
      c.connected_induce_supp


variable [DecidableEq V] [DecidableRel G.Adj]

/-- The terminal-forest classification is global: every component is a star,
or one actual path has the residue conditions for the hard-case construction. -/
theorem terminal_forest_dichotomy (p : ℕ) (hG : G.IsAcyclic) (ht : HomPrune.Terminal p G) :
    (∀ c : G.ConnectedComponent, IsStar (G.induce c.supp)) ∨
    ∃ (x y : V) (r : G.Walk x y), r.IsPath ∧ 0 < r.length ∧
      G.degree x % p ≠ 1 ∧ G.degree y % p ≠ 1 ∧
      ∀ i, 0 < i → i < r.length → G.degree (r.getVert i) % p = 1 := by
  classical
  by_cases hs : ∀ c : G.ConnectedComponent, IsStar (G.induce c.supp)
  · exact Or.inl hs
  · right
    push_neg at hs
    obtain ⟨c,hc⟩ := hs
    have hnot : ¬ ∀ a b (q : (G.induce c.supp).Walk a b),
        q.IsPath → q.length ≤ 2 := by
      exact fun h => hc ((component_star_iff hG c).mpr h)
    push_neg at hnot
    obtain ⟨a,b,q,hq,hl⟩ := hnot
    let f := HomPrune.induceInclusion (G := G) c.supp
    have hqm := map_isPath_of_injective (f := f) Subtype.val_injective hq
    have hlm : 3 ≤ (q.map f).length := by simpa only [length_map] using hl
    obtain ⟨u,v,r,hr,hlen,hmax⟩ :=
      HomForestGeometry.longest_path_at_least_three (q.map f) hqm hlm
    exact HomForestPath.degree_residue_path p hG ht r hr hlen hmax

#print axioms connected_short_paths_star
#print axioms component_star_iff
#print axioms terminal_forest_dichotomy

end HomForestStar
