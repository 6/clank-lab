import Probe.Fermi

open MeasureTheory
noncomputable section
namespace Probe


/-- Reflect transmissions in energy and reverse the signed particle density. -/
def rev (f : Density) : Density := fun e => f (-e)
def flip (f : Density) : Density := fun e => -f (-e)

local instance : (volume : Measure ℝ).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun x : ℝ => -x) volume = volume
    simpa using Real.map_volume_mul_left (a := -1) (by simp)

theorem mass_flip (f : Density) : mass (flip f) = -mass f := by
  unfold mass flip
  rw [integral_neg, integral_neg_eq_self]

theorem heat_flip (f : Density) : heat (flip f) = heat f := by
  simpa only [heat, flip, mul_neg, neg_mul] using
    integral_neg_eq_self (fun e : ℝ => e * f e) volume

variable {f D U W : Density} {nL nR nM : ℕ} {L X R Y N : ℝ}

theorem Regular.flip (h : Regular f) : Regular (Probe.flip f) := by
  have hr := Measure.measurePreserving_neg (volume : Measure ℝ)
  refine ⟨(h.meas.comp measurable_id.neg).neg,
    ((hr.integrable_comp h.m0.aestronglyMeasurable).mpr h.m0).neg, ?_⟩
  simpa only [Function.comp_def, neg_mul, mul_neg, Probe.flip] using
    (hr.integrable_comp h.m1.aestronglyMeasurable).mpr h.m1

theorem Ports.rev (h : Ports D U W nL nR nM) :
    Ports (Probe.rev D) (Probe.rev U) (Probe.rev W) nL nR nM :=
  ⟨h.md.comp measurable_id.neg, h.mu.comp measurable_id.neg, h.mw.comp measurable_id.neg,
    fun e => h.nd (-e), fun e => h.nu (-e), fun e => h.nw (-e),
    fun e => h.left (-e), fun e => h.right (-e), fun e => h.probe (-e)⟩

theorem FilterOK.rev (h : FilterOK D N) : FilterOK (Probe.rev D) N :=
  ⟨h.meas.comp measurable_id.neg, fun e => h.bounds (-e)⟩

theorem fermi_neg (x : ℝ) : fermi (-x) = 1 - fermi x := by
  unfold fermi
  rw [Real.exp_neg]
  have := Real.exp_pos x
  field_simp
  ring

theorem reverse_flow (D : Density) (L X R Y : ℝ) :
    flow (rev D) (gap L (-X) R (-Y)) = flip (flow D (gap L X R Y)) := by
  funext e
  simp only [flow, gap, rev, flip]
  rw [show L * (-e-X) = -(L * (e - -X)) by ring,
      show R * (-e-Y) = -(R * (e - -Y)) by ring, fermi_neg, fermi_neg]
  ring

theorem reverse_direct (D : Density) (L R Y : ℝ) :
    flow (rev D) (gap L 0 R (-Y)) = flip (flow D (gap L 0 R Y)) := by
  simpa only [neg_zero] using reverse_flow D L 0 R Y

theorem Replaces.rev {m q : ℝ} (h : Replaces (gap L 0 R (-Y)) N (-m) q) :
    Replaces (gap L 0 R Y) N m q := by
  obtain ⟨T,ht,hf,hm,hq⟩ := h
  refine ⟨Probe.rev T, ht.rev, ?_⟩
  have he := reverse_direct T L R (-Y)
  rw [neg_neg] at he
  rw [he, mass_flip, heat_flip, hm, neg_neg]
  exact ⟨hf.flip, rfl, hq⟩

end Probe
