import Primitives

/- Smooth convolution on a fixed finite interval. The derivative falls on the
   smooth input. Changing variables gives a polynomial on I for polynomial weights. -/
noncomputable section
open Set Filter MeasureTheory Polynomial
open scoped Topology ContDiff
namespace KLPS

def slide (w g : Fn) : Fn := fun x => ∫ t in (-3 : ℝ)..3, w t * g (x-t)

variable {w g : Fn}

lemma slide_deriv (hw : Continuous w) (hg : Global g) (x : ℝ) :
    HasDerivAt (slide w g) (slide w (deriv g) x) x := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hg
  have F (g : Fn) (h : Continuous g) (y : ℝ) : Continuous fun t => w t * g (y-t) :=
    hw.mul (h.comp (continuous_const.sub continuous_id))
  have H : Continuous (fun p : ℝ × ℝ => w p.2 * deriv g (p.1-p.2)) :=
    (hw.comp continuous_snd).mul (hc.continuous.comp (continuous_fst.sub continuous_snd))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (H.continuousOn (s := Icc (x-1) (x+1) ×ˢ Icc (-3) 3))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => w t * g (y-t)) (F' := fun y t => w t * deriv g (y-t))
    (bound := fun _ => B) (Icc_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1))
    (Eventually.of_forall fun y => (F _ hg.continuous y).aestronglyMeasurable)
    ((F _ hg.continuous x).intervalIntegrable _ _)
    ((F _ hc.continuous x).aestronglyMeasurable) ?_ intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun t ht y hy => hB (y,t) ⟨hy,?_⟩
    have h := uIoc_subset_uIcc ht
    rwa [uIcc_of_le (by norm_num : (-3 : ℝ) ≤ 3)] at h
  refine Eventually.of_forall fun t _ y _ => ?_
  simpa using! (((hd (y-t)).hasDerivAt.comp y ((hasDerivAt_id' y).sub_const t)).const_mul (w t))

lemma slide_jet (hw : Continuous w) (hg : Global g) (j : ℕ) :
    iteratedDeriv j (slide w g) = slide w (iteratedDeriv j g) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact funext fun x => (slide_deriv hw (hg.jet j) x).deriv

lemma slide_global (hw : Continuous w) (hg : Global g) : Global (slide w g) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing g with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun x => (slide_deriv hw hg x).continuousAt))
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have e : deriv (slide w g) = slide w (deriv g) := funext fun x => (slide_deriv hw hg x).deriv
    exact ⟨fun x => (slide_deriv hw hg x).differentiableAt, by simp,
      by rw [e]; exact ih (contDiff_infty_iff_deriv.mp hg).2⟩

lemma slide_shift (hs : ∀ y, 2 ≤ |y| → g y = 0) (w : Fn) {x : ℝ} (hx : x ∈ I) :
    slide w g x = ∫ y in (-2 : ℝ)..2, w (x-y) * g y := by
  let F := fun y => w (x-y) * g y
  have hu : Function.support F ⊆ Ioc (-2) 2 := by
    intro y hy
    have h : |y| < 2 := by
      by_contra! h
      exact hy (by simp [F,hs y h])
    exact ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
  have hv : Function.support F ⊆ Ioc (x-3) (x-(-3)) := hu.trans
    (Ioc_subset_Ioc (by linarith [hx.2]) (by linarith [hx.1]))
  have e := intervalIntegral.integral_comp_sub_left (a := (-3:ℝ)) (b := 3) F x
  rw [intervalIntegral.integral_eq_integral_of_support_subset hv,
    ← intervalIntegral.integral_eq_integral_of_support_subset hu] at e
  simpa [F,slide] using e

lemma slide_poly (p : Poly) (hg : Continuous g) (hs : ∀ y, 2 ≤ |y| → g y = 0) :
    ∃ P : Poly, P.natDegree ≤ p.natDegree ∧ EqOn (val P) (slide (val p) g) I := by
  let a (i : ℕ) (y : ℝ) := val (hasseDeriv i p) (-y) * g y
  let c (i : ℕ) := ∫ y in (-2 : ℝ)..2, a i y
  let S := Finset.range (p.natDegree+1)
  refine ⟨∑ i ∈ S, Polynomial.C (c i) * X^i, natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro i hi
    refine (natDegree_mul_le).trans ?_
    simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  intro x hx
  have expansion (y : ℝ) : val p (x-y) * g y = ∑ i ∈ S, a i y * x^i := by
    rw [val, sub_eq_add_neg, ← taylor_eval, eval_eq_sum_range, natDegree_taylor, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [taylor_coeff]
    unfold a val
    ring
  have hc (i : ℕ) : Continuous (a i) :=
    (((hasseDeriv i p).continuous).comp continuous_neg).mul hg
  rw [slide_shift hs _ hx]
  simp_rw [expansion]
  rw [intervalIntegral.integral_finsetSum (f := fun i y => a i y * x^i) (fun i _ =>
    ((hc i).mul continuous_const).intervalIntegrable _ _)]
  simp only [val, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, c,
    intervalIntegral.integral_mul_const]

end KLPS

#print axioms KLPS.slide_poly
#print axioms KLPS.slide_jet
