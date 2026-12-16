import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- Radial integration of a closed C¹ form.
   Work over the reals so that the result composes with real paths. -/
namespace Marin.Paths
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 1200000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

def ballPrim (c : E) (f : E → E →L[ℝ] ℂ) (x : E) : ℂ :=
  ∫ t in (0:ℝ)..1, f (c + t • (x-c)) (x-c)

theorem ballPrim_deriv {c : E} {ρ : ℝ} {f : E → E →L[ℝ] ℂ}
    (hf : ContDiffOn ℝ 1 f (ball c ρ))
    (sym : ∀ y ∈ ball c ρ, ∀ v w, fderiv ℝ f y v w = fderiv ℝ f y w v)
    {x : E} (hx : x ∈ ball c ρ) :
    HasFDerivAt (ballPrim c f) (f x) x := by
  let P := fun (y : E) (t : ℝ) => c + t • (y-c)
  let F := fun y t => f (P y t) (y-c)
  let D := fun y t => f (P y t) + t • fderiv ℝ f (P y t) (y-c)
  let U := ball c ρ ×ˢ uIcc (0:ℝ) 1
  have mem (y) (hy : y ∈ ball c ρ) (t : ℝ) (ht : t ∈ uIcc 0 1) : P y t ∈ ball c ρ := by
    rw [uIcc_of_le zero_le_one] at ht
    exact (convex_ball c ρ).add_smul_sub_mem (mem_ball_self (pos_of_mem_ball hy)) hy ht
  have pc : ContinuousOn (fun p : E × ℝ => P p.1 p.2) U :=
    (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))).continuousOn
  have pm : MapsTo (fun p : E × ℝ => P p.1 p.2) U (ball c ρ) :=
    fun p hp => mem _ hp.1 _ hp.2
  have fc := hf.continuousOn.comp pc pm
  have dc := (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp pc pm
  have diffc : ContinuousOn (fun p : E × ℝ => p.1 - c) U :=
    (continuous_fst.sub continuous_const).continuousOn
  have joint : ContinuousOn (fun p : E × ℝ => D p.1 p.2) U :=
    fc.add (continuous_snd.continuousOn.smul (dc.clm_apply diffc))
  have slice (y) (hy : y ∈ ball c ρ) :
      ContinuousOn (F y) (uIcc 0 1) ∧ ContinuousOn (D y) (uIcc 0 1) := by
    have cm : ContinuousOn (fun t : ℝ => (y,t)) (uIcc 0 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have sm : MapsTo (fun t : ℝ => (y,t)) (uIcc 0 1) U := fun _ ht => ⟨hy,ht⟩
    exact ⟨(fc.clm_apply diffc).comp cm sm,joint.comp cm sm⟩
  obtain ⟨ε,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  have small : closedBall x ε ×ˢ uIcc (0:ℝ) 1 ⊆ U := fun _ h => ⟨sub h.1,h.2⟩
  obtain ⟨C,bd⟩ := ((isCompact_closedBall x ε).prod isCompact_uIcc).exists_bound_of_continuousOn
    (joint.mono small)
  have df (y) (hy : y ∈ ball c ρ) :=
    ((hf.differentiableOn le_rfl).differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt
  have dx (t : ℝ) (ht : t ∈ uIcc 0 1) (y) (hy : y ∈ ball x ε) :
      HasFDerivAt (fun z => F z t) (D y t) y := by
    have h := mem _ (sub (ball_subset_closedBall hy)) t ht
    have d := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const c
    have q := ((df _ h).comp y ((d.const_smul t).const_add c)).clm_apply d
    convert q using 1
    ext v
    simp [D,P, sym _ h]
  have g := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := D) (μ := volume) (a := 0) (b := 1) (bound := fun _ => C)
    pos ((eventually_mem_set.mpr (isOpen_ball.mem_nhds hx)).mono fun y hy =>
      ((slice y hy).1.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (slice x hx).1.intervalIntegrable
    (((slice x hx).2.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht y hy =>
      bd (y,t) ⟨ball_subset_closedBall hy,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun t ht => dx t (uIoc_subset_uIcc ht))
  have dt (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (fun s => s • f (P x s)) (D x t) t := by
    have d : HasDerivAt (P x) (x-c) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x-c)).const_add c
    simpa only [Function.comp_def,one_smul,D,add_comm] using
      (hasDerivAt_id' t).smul ((df _ (mem x hx t ht)).comp_hasDerivAt t d)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dt (slice x hx).2.intervalIntegrable] at g
  convert g using 1
  ext v
  simp [P]

#print axioms ballPrim_deriv
end
end Marin.Paths
