import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- A normalized holomorphic primitive on a disc.
   Differentiate under the radial integral, then use the real FTC. -/
namespace Marin.Paths
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 800000

def region := ball (0 : ℂ) 2

lemma region_open : IsOpen region := isOpen_ball

lemma region_zero : (0 : ℂ) ∈ region := mem_ball_self (by norm_num)

lemma radial_mem {z : ℂ} (hz : z ∈ region) {t : ℝ} (ht : t ∈ uIcc 0 1) :
    (t : ℂ)*z ∈ region := by
  rw [uIcc_of_le zero_le_one] at ht
  simp only [region,mem_ball,dist_zero_right] at hz ⊢
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz

def radialPrim (f : ℂ → ℂ) (z : ℂ) := ∫ t in (0:ℝ)..1, z * f (t*z)

lemma radial_zero (f) : radialPrim f 0 = 0 := by simp [radialPrim]

theorem radial_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f region)
    {z} (hz : z ∈ region) : HasDerivAt (radialPrim f) (f z) z := by
  let K := fun w : ℂ => f w + w * deriv f w
  let F := fun (x : ℂ) (t : ℝ) => x * f (t*x)
  let D := fun (x : ℂ) (t : ℝ) => K (t*x)
  have ck : ContinuousOn K region :=
    hf.continuousOn.add (continuousOn_id.mul (hf.deriv region_open).continuousOn)
  have slice (x : ℂ) (hx : x ∈ region) :
      ContinuousOn (F x) (uIcc 0 1) ∧ ContinuousOn (D x) (uIcc 0 1) := by
    have c : ContinuousOn (fun t : ℝ => (t:ℂ)*x) (uIcc 0 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    exact ⟨continuousOn_const.mul (hf.continuousOn.comp c (fun _ => radial_mem hx)),
      ck.comp c (fun _ => radial_mem hx)⟩
  obtain ⟨ε,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp (region_open.mem_nhds hz)
  have inside := ball_subset_closedBall.trans sub
  obtain ⟨C,bd⟩ := ((isCompact_closedBall z ε).prod (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := fun p : ℂ × ℝ => K (p.2*p.1))
    (ck.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).continuousOn
      (fun _ hp => radial_mem (sub hp.1) hp.2))
  have d (x) (hx : x ∈ region) (t : ℝ) (ht : t ∈ uIcc 0 1) :=
    (hf.differentiableAt (region_open.mem_nhds (radial_mem hx ht))).hasDerivAt
  have dx (t : ℝ) (ht : t ∈ uIcc 0 1) (x) (hx : x ∈ ball z ε) :
      HasDerivAt (fun x => F x t) (D x t) x := by
    have g := (hasDerivAt_id' x).mul ((d x (inside hx) t ht).comp x
      ((hasDerivAt_id' x).const_mul (t : ℂ)))
    convert g using 1
    dsimp [D,K]
    ring
  obtain ⟨intg,h⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume) (a := 0) (b := 1) (bound := fun _ => C)
    pos ((eventually_mem_set.mpr (region_open.mem_nhds hz)).mono fun x hx =>
      ((slice x hx).1.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (slice z hz).1.intervalIntegrable
    (((slice z hz).2.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht x hx =>
      bd (x,t) ⟨ball_subset_closedBall hx,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun t ht => dx t (uIoc_subset_uIcc ht))
  have dt (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (fun s : ℝ => (s:ℂ)*f (s*z)) (D z t) t := by
    apply HasDerivAt.comp_ofReal (e := fun s => s * f (s*z))
    have g := (hasDerivAt_id' (t:ℂ)).mul ((d z hz t ht).comp (t:ℂ)
      ((hasDerivAt_id' (t:ℂ)).mul_const z))
    convert g using 1
    dsimp [D,K]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dt intg] at h
  simpa only [Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,sub_zero] using h

#print axioms radial_deriv
end
end Marin.Paths
