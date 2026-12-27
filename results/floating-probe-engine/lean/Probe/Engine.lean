import Probe.Holes

open MeasureTheory
noncomputable section
namespace Probe


/-- At identical bias, hence also identical power, the elastic device
can use no more hot heat, and has at least the given efficiency. -/
def Dominates (L R V N m q : ℝ) : Prop :=
  ∃ T : Density, FilterOK T N ∧ Regular (flow T (gap L 0 R V)) ∧
    mass (flow T (gap L 0 R V)) = m ∧ V * mass (flow T (gap L 0 R V)) = V * m ∧
    0 < heat (flow T (gap L 0 R V)) ∧ heat (flow T (gap L 0 R V)) ≤ q ∧
    0 < q ∧ V * m / q ≤ V * mass (flow T (gap L 0 R V)) / heat (flow T (gap L 0 R V))

variable {D U W : Density} {nL nR nM : ℕ} {L R M B V K H N I J m q F : ℝ}

theorem Replaces.efficiency (h : Replaces (gap L 0 R V) N m q)
    (hL : 0 < L) (hR : L < R) (hp : 0 < V*m) (hleak : 0 ≤ F) :
    Dominates L R V N m (q + F) := by
  obtain ⟨T,ht,hf,hm,hq⟩ := h
  have ha := fermi_arm (fun e => (ht.bounds e).1) hf hm
    (J := heat (flow T (gap L 0 R V))) (by simp)
  have hh : 0 < heat (flow T (gap L 0 R V)) := by
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hR.le)
    linarith only [ha.balance, mul_pos (hL.trans hR) hp]
  have hc := hq.trans (le_add_of_nonneg_right hleak)
  refine ⟨T,ht,hf,hm,by rw [hm],hh,hc,hh.trans_le hc,?_⟩
  rw [hm]
  exact div_le_div_of_nonneg_left hp.le hh hc

/-- Orient the net current from hot to cold. This uses only the two
moment identities, the individual passive signs and the channel bounds. -/
private theorem oriented (ports : Ports D U W nL nR nM) (hR : L < R)
    (hd : Regular (flow D (gap L 0 R V)))
    (hu : Regular (flow U (gap L 0 M B))) (hw : Regular (flow W (gap M B R V)))
    (iu : mass (flow U (gap L 0 M B)) = I) (iw : mass (flow W (gap M B R V)) = I)
    (ku : 0 ≤ (M-L) * (J - heat (flow U (gap L 0 M B))))
    (kw : 0 ≤ (R-M) * (J - heat (flow W (gap M B R V))))
    (hi : 0 < mass (flow D (gap L 0 R V)) + I) :
    Replaces (gap L 0 R V) (budget nL nR) (mass (flow D (gap L 0 R V)) + I)
      (heat (flow D (gap L 0 R V)) + J) := by
  have hf := fermi_arm ports.nd hd rfl (J := heat (flow D (gap L 0 R V))) (by simp)
  refine replace ports.direct (meas_gap ..) ?_ (fermi_arm ports.nu hu iu ku)
    (fermi_arm ports.nw hw iw kw) hi (by linarith) (ports.room)
  convert hf using 1 <;> ring

/-- Single floating equilibrium probe at any finite positive temperature.
K is neutral heat from L to M, H from M to R and F a direct leak.
Both probe equations are imposed, including the probe chemical work term.
There is no low-power assumption. -/
theorem engine (ports : Ports D U W nL nR nM)
    (hL : 0 < L) (hR : L < R) (_hM : 0 < M)
    (hd : Regular (flow D (gap L 0 R V)))
    (hu : Regular (flow U (gap L 0 M B))) (hw : Regular (flow W (gap M B R V)))
    (charge : mass (flow U (gap L 0 M B)) = mass (flow W (gap M B R V)))
    (thermal : heat (flow U (gap L 0 M B)) - B * mass (flow U (gap L 0 M B)) + K =
      heat (flow W (gap M B R V)) - B * mass (flow W (gap M B R V)) + H)
    (hk : 0 ≤ (M-L) * K) (hh : 0 ≤ (R-M) * H) (hleak : 0 ≤ F)
    (hp : 0 < V * (mass (flow D (gap L 0 R V)) + mass (flow U (gap L 0 M B)))) :
    Dominates L R V (budget nL nR)
      (mass (flow D (gap L 0 R V)) + mass (flow U (gap L 0 M B)))
      (heat (flow D (gap L 0 R V)) + (heat (flow U (gap L 0 M B)) + K) + F) := by
  let j := heat (flow U (gap L 0 M B)) + K
  have ku : 0 ≤ (M-L) * (j - heat (flow U (gap L 0 M B))) := by simpa [j]
  rw [charge] at thermal
  have h : j = heat (flow W (gap M B R V)) + H := by unfold j; linarith only [thermal]
  have kw : 0 ≤ (R-M) * (j - heat (flow W (gap M B R V))) := by simpa [h]
  refine Replaces.efficiency ?_ hL hR hp hleak
  rcases mul_pos_iff.mp hp with hpos | hneg
  · exact oriented ports hR hd hu hw rfl charge.symm ku kw hpos.2
  · apply Replaces.rev
    rw [neg_add]
    have hr := oriented (M := M) (B := -B) (V := -V) (J := j)
      (I := -mass (flow U (gap L 0 M B))) ports.rev hR
    rw [reverse_direct, reverse_direct, reverse_flow, mass_flip, heat_flip, mass_flip,
      mass_flip, heat_flip, heat_flip] at hr
    exact hr hd.flip hu.flip hw.flip rfl (congrArg Neg.neg charge.symm) ku kw
      (by linarith only [hneg.2])

end Probe
