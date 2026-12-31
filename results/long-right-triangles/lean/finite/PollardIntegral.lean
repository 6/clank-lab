import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A functional version of the submodularity argument for Pollard's inequality.
We use pointwise minima and maxima in place of intersections and unions.
See Tao, *An inverse theorem for an inequality of Kneser*, Theorem 1.1,
for the set version and the attribution to Ruzsa.
-/

noncomputable section

open MeasureTheory Set

namespace Graham.Pollard

/-- A Borel function taking values in the unit interval. -/
structure Valid {X : Type} [MeasurableSpace X] (g : X → ℝ) : Prop where
  meas : Measurable g
  bound : ∀ x, g x ∈ Icc (0 : ℝ) 1

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℝ}

theorem Valid.integrable (hf : Valid f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.meas.aestronglyMeasurable
    (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hf.bound x).1]
      exact (hf.bound x).2)

theorem Valid.mul (hf : Valid f) (hg : Valid g) : Valid (fun x => f x * g x) :=
  ⟨hf.meas.mul hg.meas, fun x => ⟨mul_nonneg (hf.bound x).1 (hg.bound x).1,
    (mul_le_of_le_one_right (hf.bound x).1 (hg.bound x).2).trans (hf.bound x).2⟩⟩

theorem Valid.inf (hf : Valid f) (hg : Valid g) : Valid (f ⊓ g) :=
  ⟨hf.meas.inf hg.meas, fun x => ⟨le_min (hf.bound x).1 (hg.bound x).1,
    (min_le_left _ _).trans (hf.bound x).2⟩⟩

theorem Valid.sup (hf : Valid f) (hg : Valid g) : Valid (f ⊔ g) :=
  ⟨hf.meas.sup hg.meas, fun x => ⟨(hf.bound x).1.trans (le_max_left _ _),
    max_le (hf.bound x).2 (hg.bound x).2⟩⟩

theorem Valid.mass (hf : Valid f) (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫ x, f x ∂μ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (hf.bound x).1), ?_⟩
  simpa using integral_mono (hf.integrable μ) (integrable_const (1 : ℝ))
    (fun x => (hf.bound x).2)

theorem mass_inf_sup (μ : Measure X) [IsProbabilityMeasure μ] {u v : X → ℝ} (hu : Valid u) (hv : Valid v) :
    (∫ y, (u ⊓ v) y ∂μ) + (∫ y, (u ⊔ v) y ∂μ) = (∫ y, u y ∂μ) + ∫ y, v y ∂μ := by
  rw [← integral_add ((hu.inf hv).integrable μ) ((hu.sup hv).integrable μ),
    ← integral_add (hu.integrable μ) (hv.integrable μ)]
  simp only [Pi.inf_apply, Pi.sup_apply, min_add_max]

end

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {f g u v : G → ℝ} {t : ℝ}

def conv (μ : Measure G) (f g : G → ℝ) (x : G) : ℝ :=
  ∫ y, f (x - y) * g y ∂μ

def cap (μ : Measure G) (f g : G → ℝ) (t : ℝ) : ℝ :=
  ∫ x, min (conv μ f g x) t ∂μ

def shift (g : G → ℝ) (e y : G) : ℝ := g (y + e)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem Valid.shift (hg : Valid g) (e : G) : Valid (Pollard.shift g e) :=
  ⟨hg.meas.comp (measurable_id.add_const e), fun y => hg.bound (y + e)⟩

omit [CompactSpace G] [T2Space G] in
theorem Valid.reflect (hf : Valid f) (x : G) : Valid (fun y => f (x - y)) :=
  ⟨hf.meas.comp (measurable_const.sub measurable_id), fun y => hf.bound (x - y)⟩

omit [CompactSpace G] [T2Space G] in
theorem Valid.kernel (hf : Valid f) (hg : Valid g) :
    Valid (fun p : G × G => f (p.1 - p.2) * g p.2) :=
  Valid.mul ⟨hf.meas.comp (measurable_fst.sub measurable_snd), fun _ => hf.bound _⟩
    ⟨hg.meas.comp measurable_snd, fun _ => hg.bound _⟩

omit [CompactSpace G] [T2Space G] in
theorem conv_integrable (μ : Measure G) [IsProbabilityMeasure μ]
    (hf : Valid f) (hg : Valid g) : Integrable (conv μ f g) μ :=
  ((hf.kernel hg).integrable (μ.prod μ)).integral_prod_left

omit [CompactSpace G] [T2Space G] in
theorem cap_integrable (μ : Measure G) [IsProbabilityMeasure μ]
    (hf : Valid f) (hg : Valid g) (t : ℝ) :
    Integrable (fun x => min (conv μ f g x) t) μ :=
  (conv_integrable μ hf hg).inf (integrable_const t)

omit [T2Space G] in
theorem conv_mass (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (hf : Valid f) (hg : Valid g) :
    (∫ x, conv μ f g x ∂μ) = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  unfold conv
  rw [integral_integral_swap (f := fun x y => f (x - y) * g y)
    ((hf.kernel hg).integrable (μ.prod μ))]
  simp_rw [integral_mul_const, integral_sub_right_eq_self f, integral_const_mul]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem conv_shift (μ : Measure G) [μ.IsAddHaarMeasure]
    (f g : G → ℝ) (e x : G) :
    conv μ f (shift g e) x = conv μ f g (x + e) := by
  unfold conv
  rw [← integral_add_right_eq_self (μ := μ) (fun y => f (x + e - y) * g y) e]
  simp only [add_sub_add_right_eq_sub, shift]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem cap_shift (μ : Measure G) [μ.IsAddHaarMeasure] (f g : G → ℝ) (e : G) (t : ℝ) :
    cap μ f (shift g e) t = cap μ f g t := by
  unfold cap
  simp_rw [conv_shift]
  exact integral_add_right_eq_self (fun x => min (conv μ f g x) t) e

section
variable (μ : Measure G) [IsProbabilityMeasure μ]

omit [CompactSpace G] [T2Space G] in
theorem conv_le (hf : Valid f) (hg : Valid g) (x : G) :
    conv μ f g x ≤ ∫ y, g y ∂μ :=
  integral_mono (((hf.reflect x).mul hg).integrable μ) (hg.integrable μ)
    (fun y => mul_le_of_le_one_left (hg.bound y).1 (hf.bound _).2)

omit [CompactSpace G] [T2Space G] in
theorem conv_mono (hf : Valid f) (hu : Valid u) (hv : Valid v) (huv : u ≤ v) (x : G) :
    conv μ f u x ≤ conv μ f v x :=
  integral_mono (((hf.reflect x).mul hu).integrable μ) (((hf.reflect x).mul hv).integrable μ)
    (fun y => mul_le_mul_of_nonneg_left (huv y) (hf.bound _).1)

omit [CompactSpace G] [T2Space G] in
theorem conv_diff_le (hf : Valid f) (hu : Valid u) (hv : Valid v) (huv : u ≤ v) (x : G) :
    conv μ f v x - conv μ f u x ≤ (∫ y, v y ∂μ) - ∫ y, u y ∂μ := by
  unfold conv
  have hv' := ((hf.reflect x).mul hv).integrable μ
  have hu' := ((hf.reflect x).mul hu).integrable μ
  rw [← integral_sub hv' hu', ← integral_sub (hv.integrable μ) (hu.integrable μ)]
  apply integral_mono (hv'.sub hu') ((hv.integrable μ).sub (hu.integrable μ))
  intro y
  simp only [Pi.sub_apply, ← mul_sub]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (huv y)) (hf.bound _).2

omit [CompactSpace G] [T2Space G] in
theorem conv_inf_sup (hf : Valid f) (hu : Valid u) (hv : Valid v) (x : G) :
    conv μ f (u ⊓ v) x + conv μ f (u ⊔ v) x = conv μ f u x + conv μ f v x := by
  unfold conv
  have hi := fun {w : G → ℝ} (hw : Valid w) => ((hf.reflect x).mul hw).integrable μ
  rw [← integral_add (hi (hu.inf hv)) (hi (hu.sup hv)), ← integral_add (hi hu) (hi hv)]
  simp only [Pi.inf_apply, Pi.sup_apply, ← mul_add, min_add_max]

private theorem trunc_submodular {l r m n : ℝ} (hlm : l ≤ m) (hln : l ≤ n)
    (heq : l + r = m + n) (t : ℝ) : min l t + min r t ≤ min m t + min n t := by
  rcases le_total m t with hm|hm <;> rcases le_total n t with hn|hn <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    linarith [min_le_left l t, min_le_left r t, min_le_right l t, min_le_right r t]

omit [CompactSpace G] [T2Space G] in
theorem cap_submodular (hf : Valid f) (hu : Valid u) (hv : Valid v) (t : ℝ) :
    cap μ f (u ⊓ v) t + cap μ f (u ⊔ v) t ≤ cap μ f u t + cap μ f v t := by
  have hi := fun {w : G → ℝ} (hw : Valid w) => cap_integrable μ hf hw t
  unfold cap
  rw [← integral_add (hi (hu.inf hv)) (hi (hu.sup hv)), ← integral_add (hi hu) (hi hv)]
  apply integral_mono ((hi (hu.inf hv)).add (hi (hu.sup hv))) ((hi hu).add (hi hv))
  exact fun x => trunc_submodular (conv_mono μ hf (hu.inf hv) hu inf_le_left x)
    (conv_mono μ hf (hu.inf hv) hv inf_le_right x) (conv_inf_sup μ hf hu hv x) t

variable [μ.IsAddHaarMeasure]

theorem conv_lower (hf : Valid f) (hg : Valid g) (x : G) :
    (∫ y, f y ∂μ) + (∫ y, g y ∂μ) - 1 ≤ conv μ f g x := by
  have hi := (hf.reflect x).integrable μ
  have hj := hg.integrable μ
  have h := integral_mono ((hi.add hj).sub (integrable_const (1 : ℝ)))
    (((hf.reflect x).mul hg).integrable μ) (fun y => by
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [mul_nonneg (sub_nonneg.mpr (hf.bound (x-y)).2)
        (sub_nonneg.mpr (hg.bound y).2)])

  rw [integral_sub' (hi.add hj) (integrable_const (1 : ℝ)), integral_add' hi hj,
    integral_sub_left_eq_self f] at h
  simpa [conv] using h

end
end Graham.Pollard
