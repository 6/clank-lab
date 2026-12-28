import RankClosed

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

open Filter Topology

private theorem cont_from_bound (f : ℝ → ℝ) (I : Set ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f x ≤ f y ∧ f y ≤ f x + C * (y-x)) :
    ContinuousOn f I := by
  have d (x) (hx : x ∈ I) (y) (hy : y ∈ I) (hxy : x ≤ y) :
      dist (f y) (f x) ≤ C * dist y x := by
    obtain ⟨hm, hb⟩ := h x hx y hy hxy
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact sub_le_iff_le_add'.mpr hb
  have lip : LipschitzOnWith ⟨C, hc⟩ f I := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rcases le_total y x with hxy | hxy
    · exact d y hy x hx hxy
    rw [dist_comm, dist_comm x y]
    exact d x hx y hy hxy
  exact lip.continuousOn

theorem future (G : Network) (a : Point G) (ha : Valid a 1) :
    ∃ q : ℝ → Point G, q 1 = a ∧ Piece q (Ici 1) := by
  obtain ⟨u, g⟩ := grids a ha
  obtain ⟨q, H⟩ := exists_limit g
  refine ⟨q, ?_, fun z hz => (H z hz).valid g hz, fun z hz w hw h =>
    (H z hz).pair (H w hw) g hz h, ?_⟩
  · have hL : (q 1).L = a.L := by
      funext v
      exact tendsto_nhds_unique_of_eventuallyEq ((H 1 le_rfl).l v) tendsto_const_nhds
        (Eventually.of_forall fun n => congrArg (fun p : Point G => p.L v) (g.first n))
    have hX : (q 1).X = a.X := by
      funext e
      exact tendsto_nhds_unique_of_eventuallyEq ((H 1 le_rfl).x e) tendsto_const_nhds
        (Eventually.of_forall fun n => congrArg (fun p : Point G => p.X e) (g.first n))
    exact congrArg₂ Point.mk hL hX
  intro v
  exact cont_from_bound _ _ _ (speed_nn G)
    (fun x hx y hy h => (H x hx).inc (H y hy) g hx h v)

end
end Traffic.Forever

#print axioms Traffic.Forever.future
