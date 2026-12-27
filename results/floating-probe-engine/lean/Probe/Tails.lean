import Probe.Zero
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory
noncomputable section
namespace Probe


variable {D f g : Density} {N L X R Y : ℝ}

theorem Regular.transmit (hf : Regular f) (hd : FilterOK D N) : Regular (flow D f) := by
  have hb : ∀ᵐ e : ℝ ∂volume, ‖D e‖ ≤ N := by
    filter_upwards with e
    simpa [Real.norm_eq_abs, abs_of_nonneg (hd.bounds e).1] using (hd.bounds e).2
  refine ⟨hd.meas.mul hf.meas, hf.m0.bdd_mul hd.meas.aestronglyMeasurable hb, ?_⟩
  simpa only [flow, mul_left_comm _ (D _)] using
    hf.m1.bdd_mul hd.meas.aestronglyMeasurable hb

theorem Regular.diff (hf : Regular f) (hg : Regular g) : Regular (f - g) := by
  rw [show f - g = f + Probe.times (-1) g by funext e; simp [Probe.times, sub_eq_add_neg]]
  exact hf.plus (hg.times (-1))

def Tail (f : Density) : Prop := Regular ((Set.Ioi 0).indicator f)

theorem tail_of_exp {b c : ℝ} (hb : 0 < b) (hm : Measurable f)
    (hf : ∀ e, 0 ≤ f e ∧ f e ≤ c * Real.exp (-b * e)) : Tail f := by
  have i₀ : IntegrableOn (fun e : ℝ => Real.exp (-b*e)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1)
      (by simp) (by simp) hb
  have i₁ : IntegrableOn (fun e : ℝ => e * Real.exp (-b*e)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1)
      (by simp) (by simp) hb
  refine ⟨hm.indicator measurableSet_Ioi, (integrable_indicator_iff measurableSet_Ioi).mpr ?_, ?_⟩
  · refine ((Integrable.const_mul i₀ c).mono' hm.aestronglyMeasurable ?_)
    filter_upwards with e
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf e).1] using (hf e).2
  · rw [show (fun e => e * (Set.Ioi 0).indicator f e) =
        (Set.Ioi 0).indicator (fun e => e * f e) by
          funext e; by_cases h : e ∈ Set.Ioi (0 : ℝ) <;> simp [h]]
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    refine ((Integrable.const_mul i₁ c).mono'
      (measurable_id.mul hm).aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with e he
    have he' : 0 ≤ e := le_of_lt he
    change ‖e * f e‖ ≤ c * (e * Real.exp (-b * e))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg he' (hf e).1), mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (hf e).2 he'

def holes (f : Density) : Density := fun e => 1 - f (-e)
def Tails (f : Density) : Prop := Measurable f ∧ Tail f ∧ Tail (holes f)

theorem Tails.diff (hf : Tails f) (hg : Tails g) : Regular (f - g) := by
  have hm := hf.1.sub hg.1
  have hr := (Regular.diff hf.2.1 hg.2.1).plus (Regular.diff hf.2.2 hg.2.2).flip
  have hn : ∀ᵐ e : ℝ ∂volume, e ≠ 0 := by rw [ae_iff]; simp
  have heq : ((Set.Ioi 0).indicator f - (Set.Ioi 0).indicator g) +
      flip ((Set.Ioi 0).indicator (holes f) - (Set.Ioi 0).indicator (holes g))
      =ᵐ[volume] f - g := by
    filter_upwards [hn] with e he
    rcases lt_or_gt_of_ne he with h | h
    · simp [Set.indicator, flip, holes, h, h.not_gt]
    · simp [Set.indicator, flip, h, h.not_gt]
  refine ⟨hm, hr.m0.congr heq, hr.m1.congr ?_⟩
  filter_upwards [heq] with e h
  exact congrArg (e * ·) h

theorem tail_fermi (hl : 0 < L) (X : ℝ) : Tail (occupation L X) := by
  refine tail_of_exp (c := Real.exp (L*X)) hl
    (by unfold occupation fermi; fun_prop) ?_
  intro e
  refine ⟨(unit_fermi _).1, ?_⟩
  rw [← Real.exp_add, show L * X + -L * e = -(L*(e-X)) by ring, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (le_add_of_nonneg_left zero_le_one)

theorem tails_fermi (hl : 0 < L) (X : ℝ) : Tails (occupation L X) := by
  have heq : holes (occupation L X) = occupation L (-X) := by
    funext e
    simp only [holes, occupation]
    rw [show L * (-e-X) = -(L * (e - -X)) by ring, fermi_neg]
    ring
  exact ⟨by unfold occupation fermi; fun_prop, tail_fermi hl X,
    heq.symm ▸ tail_fermi hl (-X)⟩

theorem regular_flow (hd : FilterOK D N) (hl : 0 < L) (hr : 0 < R) (X Y : ℝ) :
    Regular (flow D (gap L X R Y)) :=
  ((tails_fermi hl X).diff (tails_fermi hr Y)).transmit hd

/-- A measurable zero-temperature step, including any value in [0,1]
at its chemical potential. -/
structure Step (f : Density) (X : ℝ) : Prop where
  meas : Measurable f
  unit : ∀ e, 0 ≤ f e ∧ f e ≤ 1
  lo : ∀ e, e < X → f e = 1
  hi : ∀ e, X < e → f e = 0

theorem Step.tail (hs : Step f X) : Tail f := by
  refine tail_of_exp (c := Real.exp X) zero_lt_one hs.meas ?_
  intro e
  refine ⟨(hs.unit e).1, ?_⟩
  rw [← Real.exp_add]
  rcases le_or_gt e X with h|h
  · exact (hs.unit e).2.trans (Real.one_le_exp_iff.mpr (by linarith))
  · rw [hs.hi e h]
    exact (Real.exp_pos _).le

theorem Step.tails (hs : Step f X) : Tails f := by
  refine ⟨hs.meas, hs.tail, Step.tail (X := -X) ?_⟩
  refine ⟨measurable_const.sub (hs.meas.comp measurable_id.neg), ?_, ?_, ?_⟩
  · intro e
    exact ⟨sub_nonneg.mpr (hs.unit (-e)).2, sub_le_self _ (hs.unit (-e)).1⟩
  · intro e he
    simp [holes, hs.hi (-e) (by linarith)]
  · intro e he
    simp [holes, hs.lo (-e) (by linarith)]

variable {U W : Density} {nL nR nM : ℕ}

theorem Ports.upper (ports : Ports D U W nL nR nM) : FilterOK U nL :=
  ⟨ports.mu, fun e => ⟨ports.nu e, (le_add_of_nonneg_left (ports.nd e)).trans (ports.left e)⟩⟩

theorem Ports.lower (ports : Ports D U W nL nR nM) : FilterOK W nR :=
  ⟨ports.mw, fun e => ⟨ports.nw e, (le_add_of_nonneg_left (ports.nd e)).trans (ports.right e)⟩⟩

end Probe
