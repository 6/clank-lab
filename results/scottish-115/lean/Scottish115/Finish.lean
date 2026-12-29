import Scottish115.Thickening

/-! The last geometric lemma, with no general position or lifting hypothesis. -/

noncomputable section
namespace Scottish115
open Ribbon

theorem thin_tubes : ThinTubes := by
  intro p q T Q hQ ht pr sp c τ hτ
  obtain ⟨B⟩ := base_exists hQ.pos ht pr sp
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous B.H.continuous) τ hτ
  obtain ⟨C,hC⟩ := approximate B c
    (lt_min (by positivity : 0 < δ/2) zero_lt_one) (min_le_right _ _)
  have hc (m) (t : unitInterval) : dist (B.H (C.chart m t 0)) (c m t) < τ := by
    have hb := (hC m t).trans_le (min_le_left _ _)
    have he : dist (C.chart m t 0) (B.H.symm (c m t)) < δ := by
      rw [C.at_zero]
      apply (dist_rad _ _).trans_lt
      linarith
    simpa using h he
  obtain ⟨W⟩ := C.has_width c hc
  refine ⟨W.tubes,W.marked ⟨p,Or.inl rfl⟩,W.marked ⟨q,Or.inr rfl⟩,?_⟩
  exact fun t z => W.near _ (W.scale_le z.2) z.1 t

end Scottish115
