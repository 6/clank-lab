import NBody.Polar

/-!
# Splitting a space along one direction
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace

section Swizzle
variable {A B C D : Type*} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]
  [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
  [SigmaFinite (volume : Measure C)] [SigmaFinite (volume : Measure D)]

lemma swizzle_preserving :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2))) := by
  have h₁ : MeasurePreserving (MeasurableEquiv.prodAssoc : (A × B) × (C × D) ≃ᵐ _) :=
    volume_preserving_prodAssoc
  have h₂ : MeasurePreserving (MeasurableEquiv.prodAssoc : (B × C) × D ≃ᵐ _) :=
    volume_preserving_prodAssoc
  have h₃ : MeasurePreserving (MeasurableEquiv.prodAssoc : (C × B) × D ≃ᵐ _) :=
    volume_preserving_prodAssoc
  have h₄ : MeasurePreserving (MeasurableEquiv.prodAssoc : (A × C) × (B × D) ≃ᵐ _) :=
    volume_preserving_prodAssoc
  have h₅ : MeasurePreserving (Prod.swap : B × C → C × B) := Measure.measurePreserving_swap
  exact (h₄.symm.comp (((MeasurePreserving.id volume).prod
    (h₃.comp ((h₅.prod (MeasurePreserving.id volume)).comp h₂.symm))).comp h₁))

end Swizzle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Coordinates along `e` and orthogonal to it. -/
def split (e x : E) : ℝ × (ℝ ∙ e)ᗮ := (⟪e, x⟫, (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x)

lemma split_preserving {e : E} (he : ‖e‖ = 1) : MeasurePreserving (split e) := by
  let L := (LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) e he)
  have h := ((L.symm.measurePreserving).prod (MeasurePreserving.id volume)).comp
    ((WithLp.volume_preserving_ofLp (ℝ ∙ e) (ℝ ∙ e)ᗮ).comp
      (ℝ ∙ e).orthogonalDecomposition.measurePreserving)
  convert h using 1
  funext x
  refine Prod.ext ?_ (by simp [split])
  change ⟪e, x⟫ = L.symm _
  rw [LinearIsometryEquiv.eq_symm_apply]
  change L ⟪e, x⟫ = ((ℝ ∙ e).orthogonalDecomposition x).fst
  rw [Submodule.fst_orthogonalDecomposition_apply]
  ext
  simpa [L] using (Submodule.starProjection_unit_singleton ℝ he x).symm

lemma split_sum {e : E} (he : ‖e‖ = 1) (x : E) :
    x = (split e x).1 • e + (split e x).2 := by
  have h := (ℝ ∙ e).starProjection_add_starProjection_orthogonal x
  rw [Submodule.starProjection_unit_singleton ℝ he] at h
  exact h.symm

lemma split_inner {e : E} (x : E) (w : (ℝ ∙ e)ᗮ) : ⟪x, (w : E)⟫ = ⟪(split e x).2, w⟫ := by
  have h := (ℝ ∙ e)ᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left w x
  rw [real_inner_comm, ← h, real_inner_comm]
  rfl

lemma split_fst_le {e : E} (he : ‖e‖ = 1) (x : E) : |(split e x).1| ≤ ‖x‖ := by
  simpa [he, split] using abs_real_inner_le_norm e x

lemma split_snd_le (e x : E) : ‖(split e x).2‖ ≤ ‖x‖ :=
  Submodule.norm_orthogonalProjectionOnto_apply_le _ x

/-- All unit balls of Euclidean spaces of one dimension have the same volume. -/
def ballVolume (n : ℕ) : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)

lemma ballVolume_nonneg (n : ℕ) : 0 ≤ ballVolume n := measureReal_nonneg

lemma volume_unit_ball {n : ℕ} (h : finrank ℝ E = n) :
    volume (ball (0 : E) 1) = ENNReal.ofReal (ballVolume n) := by
  subst h
  have hp := (stdOrthonormalBasis ℝ E).measurePreserving_repr
  rw [ballVolume, ofReal_measureReal measure_ball_lt_top.ne,
    ← hp.measure_preimage measurableSet_ball.nullMeasurableSet]
  congr 1
  ext x
  simp

lemma volume_closed_ball {n : ℕ} (h : finrank ℝ E = n) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ n * ballVolume n) := by
  rw [Measure.addHaar_closedBall _ _ hr, volume_unit_ball h, h, ← ENNReal.ofReal_mul (by positivity)]

end NBody
