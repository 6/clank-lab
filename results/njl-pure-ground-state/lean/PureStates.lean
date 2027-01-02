import Choquet
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Every state of a separable unital C*-algebra is an average of pure states. -/
namespace NJL.Choquet
open MeasureTheory Filter Topology
open scoped ComplexOrder
noncomputable section
variable (E : Type) [CStarAlgebra E]

/-- Positive unital functionals. -/
def stateSet : Set (E →L[ℂ] ℂ) := {φ | φ 1 = 1 ∧ ∀ A, 0 ≤ φ (star A * A)}

/-- The states with the topology of pointwise convergence. -/
def weakStates : Set (WeakDual ℂ E) := {φ | φ 1 = 1 ∧ ∀ A, 0 ≤ φ (star A * A)}

abbrev StateSpace : Type := ↥(weakStates E)
variable {E}

/-- A point of the state space as an ordinary functional. -/
def StateSpace.fn (φ : StateSpace E) : E →L[ℂ] ℂ := WeakDual.toStrongDual φ.1

theorem StateSpace.mem (φ : StateSpace E) : φ.fn ∈ stateSet E := φ.2

section
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

theorem state_real {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) {a : E} (ha : IsSelfAdjoint a) :
    φ a ≤ ‖a‖ := by
  have := ha.le_algebraMap_norm_self
  rw [← sub_nonneg] at this
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp this
  have h2 := h.2 b
  rw [← hb, map_sub, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, h.1,
    smul_eq_mul, mul_one, sub_nonneg] at h2
  exact h2
end

theorem state_adjoint {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) {a : E} (ha : IsSelfAdjoint a) :
    ‖φ a‖ ≤ ‖a‖ := by
  have h1 := Complex.le_def.mp (state_real h ha)
  have h2 := Complex.le_def.mp (state_real h ha.neg)
  rw [map_neg, norm_neg] at h2
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re] at h1 h2
  have e : φ a = ((φ a).re : ℂ) := Complex.ext rfl (by simpa using h1.2)
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h2.1]

theorem state_bound {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) (a : E) : ‖φ a‖ ≤ 2 * ‖a‖ := by
  have h1 := state_adjoint h (realPart a).2
  have h2 := state_adjoint h (imaginaryPart a).2
  have n1 : ‖(realPart a : E)‖ ≤ ‖a‖ := realPart.norm_le a
  have n2 : ‖(imaginaryPart a : E)‖ ≤ ‖a‖ := imaginaryPart.norm_le a
  calc ‖φ a‖ = ‖φ (realPart a) + Complex.I * φ (imaginaryPart a)‖ := by
        rw [← smul_eq_mul, ← map_smul, ← map_add, realPart_add_I_smul_imaginaryPart]
    _ ≤ ‖φ (realPart a)‖ + ‖φ (imaginaryPart a)‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 2 * ‖a‖ := by linarith

theorem states_closed : IsClosed (weakStates E) := by
  have e : weakStates E = {φ | φ 1 = 1} ∩ ⋂ A : E, {φ | 0 ≤ φ (star A * A)} := by
    ext φ; simp [weakStates]
  rw [e]
  exact (isClosed_eq (WeakDual.eval_continuous _) continuous_const).inter
    (isClosed_iInter fun A => isClosed_le continuous_const (WeakDual.eval_continuous _))

theorem states_compact : IsCompact (weakStates E) := by
  refine WeakDual.isCompact_of_bounded_of_closed ?_ states_closed
  refine (Metric.isBounded_closedBall (x := (0 : StrongDual ℂ E)) (r := 2)).subset fun φ hφ => ?_
  rw [mem_closedBall_zero_iff]
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (state_bound hφ)

instance : CompactSpace (StateSpace E) := isCompact_iff_compactSpace.mp states_compact
instance : MeasurableSpace (StateSpace E) := borel _
instance : BorelSpace (StateSpace E) := ⟨rfl⟩

/-- The real part of the value at a. -/
def reading (a : E) : C(StateSpace E, ℝ) :=
  ⟨fun φ => (φ.fn a).re, Complex.continuous_re.comp
    ((WeakDual.eval_continuous a).comp continuous_subtype_val)⟩

def readings : Submodule ℝ C(StateSpace E, ℝ) where
  carrier := Set.range reading
  zero_mem' := ⟨0, by ext φ; simp [reading]⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by ext φ; simp [reading]⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    refine ⟨(c:ℂ) • a, ?_⟩
    ext φ
    change (φ.fn ((c:ℂ) • a)).re = c * (φ.fn a).re
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem reading_ext {φ ψ : E →L[ℂ] ℂ} (h : ∀ a, (φ a).re = (ψ a).re) : φ = ψ := by
  ext a
  refine Complex.ext (h a) ?_
  have := h (-Complex.I • a)
  simpa using this

theorem pure_of_extreme {φ : StateSpace E} (h : Extreme readings φ) :
    φ.fn ∈ Set.extremePoints ℝ (stateSet E) := by
  have key : ∀ u v : E →L[ℂ] ℂ, u ∈ stateSet E → v ∈ stateSet E →
      φ.fn ∈ openSegment ℝ u v → u = φ.fn := by
    rintro u v hu hv ⟨s, t, hs, ht, st, e⟩
    let u' : StateSpace E := ⟨StrongDual.toWeakDual u, hu⟩
    let v' : StateSpace E := ⟨StrongDual.toWeakDual v, hv⟩
    have uv : u' = v' := by
      refine h u' v' s t hs ht st ?_
      rintro _ ⟨a, rfl⟩
      change (φ.fn a).re = s * (u a).re + t * (v a).re
      rw [← e, add_apply, smul_apply,
        smul_apply, Complex.add_re, Complex.smul_re, Complex.smul_re,
        smul_eq_mul, smul_eq_mul]
    have e2 : u = v := congrArg StateSpace.fn uv
    rw [← e, ← e2]
    ext a
    rw [add_apply, smul_apply, smul_apply, ← add_smul, st, one_smul]
  exact mem_extremePoints_iff_left.mpr ⟨φ.mem, fun u hu v hv huv => key u v hu hv huv⟩

/-- Every state is the average of a probability measure carried by pure states. -/
theorem pure_decomposition [TopologicalSpace.SeparableSpace E] (ρ : StateSpace E) :
    ∃ μ : Measure (StateSpace E), IsProbabilityMeasure μ ∧
      (∀ a, ∫ φ, φ.fn a ∂μ = ρ.fn a) ∧
      ∀ᵐ φ ∂μ, φ.fn ∈ Set.extremePoints ℝ (stateSet E) := by
  let d := TopologicalSpace.denseSeq E
  obtain ⟨μ, hμ, avg, ext⟩ := choquet (readings (E := E))
    ⟨1, by ext φ; change (φ.fn 1).re = 1; rw [φ.mem.1]; rfl⟩ (fun n => reading (d n))
    (fun n => ⟨_, rfl⟩) (fun u v h => by
      refine Subtype.ext (WeakDual.toStrongDual.injective (reading_ext fun a => ?_))
      have c (φ : StateSpace E) : Continuous fun a => (φ.fn a).re :=
        Complex.continuous_re.comp φ.fn.continuous
      exact congrFun ((TopologicalSpace.denseRange_denseSeq E).equalizer (c u) (c v)
        (funext h)) a) ρ
  refine ⟨μ, hμ, fun a => ?_, ext.mono fun φ => pure_of_extreme⟩
  have cont : Continuous fun φ : StateSpace E => φ.fn a :=
    (WeakDual.eval_continuous a).comp continuous_subtype_val
  have int : Integrable (fun φ : StateSpace E => φ.fn a) μ :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ φ : StateSpace E, (φ.fn a).re ∂μ = (ρ.fn a).re := avg _ ⟨a, rfl⟩
  have h2 : ∫ φ : StateSpace E, (φ.fn a).im ∂μ = (ρ.fn a).im := by
    have := avg _ ⟨-Complex.I • a, rfl⟩
    simpa [reading] using this
  refine Complex.ext ?_ ?_
  · rw [← h1]; exact (integral_re int).symm
  · rw [← h2]; exact (integral_im int).symm

#print axioms pure_decomposition
end
end NJL.Choquet
