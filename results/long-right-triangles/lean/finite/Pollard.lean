import PollardContinuity
import PollardIntegral
import PollardSplit
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pollard's bound for functions on a compact connected abelian group

Fix the first function and a truncation level. Intersecting and uniting a
second function with a translate (using pointwise min and max) gives two
competitors. Their mean deficit from Pollard's bound does not decrease.
The size of the change can be prescribed up to the deficit itself, by
connectedness. The maximum principle in `PollardSplit` then gives the bound.
-/

noncomputable section

open MeasureTheory Set

namespace Graham.Pollard

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {f g : G → ℝ} {t : ℝ}

/-- Signed deficit from Pollard's inequality in its linear range. -/
def deficit (f g : G → ℝ) (t : ℝ) : ℝ :=
  t * ((∫ x, f x ∂μ) + (∫ x, g x ∂μ) - t) - cap μ f g t

/-- The two distances to the ends of the allowed mass interval each dominate
the deficit. This keeps the replacements inside the interval. -/
theorem margins (hf : Valid f) (hg : Valid g) (ht : 0 ≤ t)
    (hta : t ≤ ∫ x, f x ∂μ) (htb : t ≤ ∫ x, g x ∂μ)
    (hab : (∫ x, f x ∂μ) + (∫ x, g x ∂μ) ≤ 1 + t) :
    deficit μ f g t ≤ (∫ x, g x ∂μ) - t ∧
    deficit μ f g t ≤ 1 + t - ((∫ x, f x ∂μ) + (∫ x, g x ∂μ)) := by
  have hc := conv_integrable μ hf hg
  have hi := cap_integrable μ hf hg t
  unfold deficit cap
  constructor
  · have h := integral_mono hc (hi.add (integrable_const ((∫ x, g x ∂μ) - t)))
      (fun x => by
        simp only [Pi.add_apply]
        rcases le_total (conv μ f g x) t with h|h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith [conv_le μ hf hg x])
    rw [conv_mass μ hf hg, integral_add' hi (integrable_const _)] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    linarith [mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr htb)]
  · obtain ⟨x, hx⟩ := exists_le_integral hi
    have h := (le_min (conv_lower μ hf hg x) (show
        (∫ x, f x ∂μ) + (∫ x, g x ∂μ) - 1 ≤ t by linarith)).trans hx
    linarith [mul_le_mul_of_nonneg_left hab ht]

omit [T2Space G] in
/-- If the deficit is positive, convolution varies by at least the deficit.
This detects a translate with at least that much mass outside the overlap. -/
theorem exists_shift (hf : Valid f) (hg : Valid g) (ht : 0 ≤ t)
    (hta : t ≤ ∫ x, f x ∂μ) (htb : t ≤ ∫ x, g x ∂μ)
    (hab : (∫ x, f x ∂μ) + (∫ x, g x ∂μ) ≤ 1 + t)
    (hpos : 0 < deficit μ f g t) :
    ∃ e : G, deficit μ f g t ≤ (∫ y, g y ∂μ) - ∫ y, (g ⊓ shift g e) y ∂μ := by
  obtain ⟨x, hx⟩ := exists_le_integral (cap_integrable μ hf hg t)
  change min (conv μ f g x) t ≤ cap μ f g t at hx
  unfold deficit at hpos
  have hlow : conv μ f g x ≤ cap μ f g t := by
    exact (min_le_iff.mp hx).resolve_right (by linarith [mul_le_mul_of_nonneg_left hab ht])
  obtain ⟨z, hz⟩ := exists_integral_le (conv_integrable μ hf hg)
  rw [conv_mass μ hf hg] at hz
  let e := z - x
  refine ⟨e, ?_⟩
  have he := hg.shift e
  have h₁ := conv_mono μ hf (hg.inf he) hg inf_le_left x
  have h₂ := conv_diff_le μ hf (hg.inf he) he inf_le_right x
  have hm : (∫ y, shift g e y ∂μ) = ∫ y, g y ∂μ := integral_add_right_eq_self g e
  rw [conv_shift, show x + e = z from add_sub_cancel .., hm] at h₂
  unfold deficit
  linarith [mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr htb)]

variable [ConnectedSpace G]

/-- Functional Pollard inequality for the truncations needed by the arc comparator. -/
theorem truncated_convolution (hf : Valid f) (hg : Valid g) (ht : 0 ≤ t)
    (hta : t ≤ ∫ x, f x ∂μ) (htb : t ≤ ∫ x, g x ∂μ)
    (hab : (∫ x, f x ∂μ) + (∫ x, g x ∂μ) ≤ 1 + t) :
    t * ((∫ x, f x ∂μ) + (∫ x, g x ∂μ) - t) ≤ cap μ f g t := by
  let X := {v : G → ℝ // Valid v ∧ t ≤ (∫ y, v y ∂μ) ∧
    (∫ y, f y ∂μ) + (∫ y, v y ∂μ) ≤ 1 + t}
  let w : X → ℝ := fun v => ∫ y, v.val y ∂μ
  let D : X → ℝ := fun v => deficit μ f v.val t
  have hw : ∀ v : X, w v ∈ Icc (0 : ℝ) 1 := fun v => v.property.1.mass μ
  have hD : ∀ v : X, D v ≤ 1 := by
    rintro ⟨v, hv, htv, hav⟩
    exact (margins μ hf hv ht hta htv hav).1.trans
      ((sub_le_self _ ht).trans (hv.mass μ).2)
  suffices D ⟨g, hg, htb, hab⟩ ≤ 0 from sub_nonpos.mp this
  apply nonpos_of_split w D hw hD
  rintro ⟨v, hv, htv, hav⟩ s hs hsD
  change s ≤ deficit μ f v t at hsD
  obtain ⟨e, he⟩ := exists_shift μ hf hv ht hta htv hav (hs.trans_le hsD)
  obtain ⟨d, hd⟩ := intermediate_value_univ (0 : G) e
    (continuous_drop (μ := μ) hv.meas hv.bound) (show s ∈ Icc _ _ from
      ⟨by simpa using hs.le, hsD.trans he⟩)
  let u := shift v d
  have hu : Valid u := hv.shift d
  have hm : (∫ y, u y ∂μ) = ∫ y, v y ∂μ := integral_add_right_eq_self v d
  have hl : (∫ y, (v ⊓ u) y ∂μ) = (∫ y, v y ∂μ) - s := by
    change (∫ y, v y ∂μ) - (∫ y, (v ⊓ u) y ∂μ) = s at hd
    linarith
  have hr : (∫ y, (v ⊔ u) y ∂μ) = (∫ y, v y ∂μ) + s := by
    linarith [mass_inf_sup μ hv hu]
  obtain ⟨hlow, hhigh⟩ := margins μ hf hv ht hta htv hav
  refine ⟨⟨v ⊓ u, hv.inf hu, by linarith, by linarith⟩,
    ⟨v ⊔ u, hv.sup hu, by linarith, by linarith⟩, hl, hr, ?_⟩
  have hc := cap_submodular μ hf hv hu t
  have heq : cap μ f u t = cap μ f v t := cap_shift μ f v d t
  dsimp only [D, deficit]
  rw [hl, hr]
  linarith

#print axioms truncated_convolution

end Graham.Pollard
