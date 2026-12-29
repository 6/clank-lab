import Scottish115.Setup

/-! The order-one rational rotation suffices to start the iteration. -/

open Module Metric

namespace Scottish115

noncomputable def realSphere : HopfSphere ≃ₜ S3 := by
  let V := EuclideanSpace ℂ (Fin 2)
  have hd : finrank ℝ V = 4 := by
    rw [← finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
    simp [V]
  let e := ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr
  refine e.toHomeomorph.subtype ?_
  intro x
  change dist x 0 = 1 ↔ dist (e x) 0 = 1
  rw [dist_zero_right, dist_zero_right, e.norm_map]

theorem initial : Initial := by
  intro p q
  have h (x : S3) : ShortPath (Homeomorph.refl _) x (1/20) := by
    refine ⟨Path.refl x, fun t => ?_⟩
    change dist x x < (1:ℝ)/20 ∧ dist x x < (1:ℝ)/20 ∧
      dist x x < (1:ℝ)/20 ∧ dist x x < (1:ℝ)/20
    simp
  refine ⟨Homeomorph.refl _, ⟨realSphere, 1, ⟨1, Nat.one_pos, pow_one _⟩, ?_⟩, h p, h q⟩
  intro z
  simp

end Scottish115
