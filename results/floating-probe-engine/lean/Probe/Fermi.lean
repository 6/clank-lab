import Probe.Replacement

open MeasureTheory
noncomputable section
namespace Probe


/-- L, R, M denote inverse temperatures. Energies relative to the hot
chemical potential, h and the Boltzmann constant set to one. -/
def fermi (x : ℝ) := 1 / (1 + Real.exp x)

def gap (L X R Y : ℝ) : Density :=
  fun e => fermi (L * (e-X)) - fermi (R * (e-Y))

theorem meas_gap (L X R Y : ℝ) : Measurable (gap L X R Y) := by
  unfold gap fermi
  fun_prop

theorem decreasing : Antitone fermi := by
  intro x y h
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add le_rfl (Real.exp_le_exp.mpr h))

theorem unit_fermi (x : ℝ) : 0 ≤ fermi x ∧ fermi x ≤ 1 := by
  unfold fermi
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos x])⟩

variable {D U W : Density} {L R M B V X Y N I J : ℝ}

theorem gap_pos {e : ℝ} (h : 0 ≤ (R-L)*e + (L*X-R*Y)) :
    0 ≤ gap L X R Y e :=
  sub_nonneg.mpr (decreasing (by linarith))

theorem gap_neg {e : ℝ} (h : (R-L)*e + (L*X-R*Y) ≤ 0) :
    gap L X R Y e ≤ 0 :=
  sub_nonpos.mpr (decreasing (by linarith))

theorem fermi_arm (hd : ∀ e, 0 ≤ D e) (hf : Regular (flow D (gap L X R Y)))
    (hi : mass (flow D (gap L X R Y)) = I)
    (hk : 0 ≤ (R-L) * (J - heat (flow D (gap L X R Y)))) :
    Arm (flow D (gap L X R Y)) (R-L) (L*X-R*Y) I J :=
  ⟨hf, hi, fun e h => mul_nonneg (hd e) (gap_pos h),
   fun e h => mul_nonpos_of_nonneg_of_nonpos (hd e) (gap_neg h), hk⟩

/-- Pair transmissions D = LR, U = LM and W = MR are reciprocal.
Each pair sharing a port shares its channel budget at every energy. -/
structure Ports (D U W : Density) (nL nR nM : ℕ) : Prop where
  md : Measurable D
  mu : Measurable U
  mw : Measurable W
  nd : ∀ e, 0 ≤ D e
  nu : ∀ e, 0 ≤ U e
  nw : ∀ e, 0 ≤ W e
  left : ∀ e, D e + U e ≤ nL
  right : ∀ e, D e + W e ≤ nR
  probe : ∀ e, U e + W e ≤ nM

def budget (nL nR : ℕ) : ℝ := max (nL : ℝ) (nR : ℝ)

variable {nL nR nM : ℕ}

theorem Ports.direct (h : Ports D U W nL nR nM) : FilterOK D (budget nL nR) :=
  ⟨h.md, fun e => ⟨h.nd e, (le_add_of_nonneg_right (h.nu e)).trans
    ((h.left e).trans (le_max_left _ _))⟩⟩

theorem Ports.room (h : Ports D U W nL nR nM) (e : ℝ)
    (ha : 0 ≤ (M-L)*e + (L*0-M*B)) (hb : 0 ≤ (R-M)*e + (M*B-R*V)) :
    flow U (gap L 0 M B) e + flow W (gap M B R V) e ≤
      spare D (gap L 0 R V) (budget nL nR) e := by
  have hl : U e ≤ budget nL nR - D e := by
    linarith only [(h.left e).trans (le_max_left (nL : ℝ) (nR : ℝ)), show
      budget nL nR = max (nL : ℝ) (nR : ℝ) from rfl]
  have hr : W e ≤ budget nL nR - D e := by
    linarith only [(h.right e).trans (le_max_right (nL : ℝ) (nR : ℝ)), show
      budget nL nR = max (nL : ℝ) (nR : ℝ) from rfl]
  have hh : gap L 0 R V e = gap L 0 M B e + gap M B R V e := by
    unfold gap
    ring
  unfold flow spare
  rw [hh, max_eq_left (add_nonneg (gap_pos ha) (gap_pos hb)), mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hl (gap_pos ha))
    (mul_le_mul_of_nonneg_right hr (gap_pos hb))

end Probe
