import NBody.BothDirections
import NBody.Hamilton
import NBody.Lemma

/-!
# Almost every motion is global

The main theorem in the form of the paper: positions and momenta, Hamilton's equations, Lebesgue
measure on the full phase space, and the three exponents.
-/

noncomputable section

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Gradient

/-- `E_k = ∑_{j=1}^k min(j,d)`. -/
def rankSum (d k : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 k, min j d

/-- `e₁ = 2E_m - (σ-1)(2d-1)` with `σ = 2/α` and `m = N-3`. -/
def exponent₁ (N d : ℕ) (α : ℝ) : ℝ :=
  2 * rankSum d (N-3) - (2/α - 1) * (2*d - 1)

/-- `e₂ = 2E_m - (σ-1)d - 2σ + α`. -/
def exponent₂ (N d : ℕ) (α : ℝ) : ℝ :=
  2 * rankSum d (N-3) - (2/α - 1) * d - 2*(2/α) + α

/-- `e₃ = 2E_m - (σ-1)d - 2σ - α - 6 + 2g` with `g = min(m+1,d)`. -/
def exponent₃ (N d : ℕ) (α : ℝ) : ℝ :=
  2 * rankSum d (N-3) - (2/α - 1) * d - 2*(2/α) - α - 6 + 2 * min (N-3+1) d

lemma rankSum_eq (d k : ℕ) : rankSum d k = sumMin d k := by
  unfold rankSum sumMin
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => min j d) 0 k 1]
  rfl

set_option synthInstance.maxSize 1024 in
/-- Dividing momenta by masses preserves null sets. -/
lemma momenta_null {N d : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {P : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)) → Prop}
    (h : ∀ᵐ z, P z) :
    ∀ᵐ z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)),
      P (z.1, fun i => (1 / m i) • z.2 i) := by
  let S := (Fin N → EuclideanSpace ℝ (Fin d))
  let L : S ≃ₗ[ℝ] S := LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfNeZero ℝ _ (1 / m i) (one_div_pos.mpr (hm i)).ne'
  have hL : MeasureTheory.QuasiMeasurePreserving L (volume : Measure S) volume := by
    have : Measure.IsAddHaarMeasure ((volume : Measure S).map L) :=
      L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
    exact ⟨L.toContinuousLinearEquiv.continuous.measurable,
      Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  have h' := (MeasureTheory.QuasiMeasurePreserving.id (volume : Measure S)).prodMap hL
  exact h'.ae h

/-- **`thm:main`.** Let `N ≥ 4` bodies with arbitrary positive masses move in `ℝ^d`,
`d ≥ 2`, under the pair potential `-mᵢ mⱼ r^(-α)` with `0 < α < 2`. If the three exponents are
negative, then almost every initial state gives a collision-free solution of Hamilton's equations
for all real times. -/
theorem almost_every_motion_global {N d : ℕ} {α : ℝ} (hN : 4 ≤ N) (hd : 2 ≤ d) (hα : 0 < α)
    (hα' : α < 2) (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (he : max (exponent₁ N d α) (max (exponent₂ N d α) (exponent₃ N d α)) < 0) :
    ∀ᵐ z : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)),
      ∃ q p : ℝ → Fin N → EuclideanSpace ℝ (Fin d), (q 0, p 0) = z ∧ GlobalSolution α m q p := by
  let _ : Setting := ⟨d, α, hd, hα, hα'⟩
  have hex : top (Fintype.card (Fin N) - 3) < 0 := by
    rw [Fintype.card_fin]
    convert he using 1
    simp only [top, e₁, e₂, e₃, exponent₁, exponent₂, exponent₃, rankSum_eq]
    rfl
  have h := two_sided hm (by rw [Fintype.card_fin]; omega) hex
  filter_upwards [momenta_null hm h] with z hz
  obtain ⟨q,u,h₀,h⟩ := hz
  obtain ⟨hq,hu⟩ := Prod.mk.inj h₀
  have hi (t) := h.free t (mem_univ t)
  refine ⟨q, fun t i => m i • u t i, ?_, hi, fun t i => ?_, fun t i => ?_⟩
  · refine Prod.ext hq (funext fun i => ?_)
    dsimp only
    rw [hu]
    dsimp only
    rw [smul_smul, mul_one_div_cancel (hm i).ne', one_smul]
  · refine (hasDerivAt_pi.mp (h.position t (mem_univ t)) i).congr_deriv ?_
    refine Eq.trans ?_ (gradient_momentum (d := d) (α := α) (m := m) (q := q t)
      (p := fun i => m i • u t i) i).gradient.symm
    rw [smul_smul, one_div_mul_cancel (hm i).ne', one_smul]
  · refine ((hasDerivAt_pi.mp (h.velocity t (mem_univ t)) i).const_smul (m i)).congr_deriv ?_
    have hg := (gradient_position (d := d) (α := α) (m := m) (q := q t)
      (p := fun i => m i • u t i) (hi t) i).gradient
    refine Eq.trans ?_ (congrArg Neg.neg hg).symm
    rw [neg_neg]
    congr 1
    rw [force, field, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp [grav, smul_smul]
    rfl

/-- The hypothesis holds for four Newtonian bodies in space. -/
example : max (exponent₁ 4 3 1) (max (exponent₂ 4 3 1) (exponent₃ 4 3 1)) < 0 := by
  have : rankSum 3 1 = 1 := by decide
  norm_num [exponent₁, exponent₂, exponent₃, this]

/-- The hypothesis holds for five Newtonian bodies in dimension four. -/
example : max (exponent₁ 5 4 1) (max (exponent₂ 5 4 1) (exponent₃ 5 4 1)) < 0 := by
  have : rankSum 4 2 = 3 := by decide
  norm_num [exponent₁, exponent₂, exponent₃, this]

end NBody

#print axioms NBody.almost_every_motion_global
#print axioms NBody.volume_bound
