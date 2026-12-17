import Sparse
import CuspCenters
import Wave

namespace KPR
open Filter Topology
noncomputable section

/-- On the translated line the only nonconstant term that survives the
limit is a fixed multiple of the conjugate Fourier series. -/
def line (f : Pair) (C : Phase) (u : ℂ) :=
  Complex.I * C false true * f true (Complex.I + u)

structure LocalFormula (h : ℝ) (f : Pair) (C : Phase) (A : ℕ → ℂ) : Prop where
  compact : CompactEstimate h f C
  hol : AnalyticOnNhd ℂ (fun u => f true (Complex.I + u)) (Metric.ball 0 1)
  nonconst : ∃ u ∈ Metric.ball (0 : ℂ) 1, f true (Complex.I + u) ≠ f true Complex.I
  cont : ∀ t : ℝ, ContinuousAt (fun u => f true (Complex.I + u)) (t : ℂ)
  error : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (t : ℝ) (w : ℕ → ℂ),
    Window (cuspCenter h ∘ j) w t →
    Tendsto (fun n => (Real.sqrt (w n).im : ℂ) *
      (f false (w n) - invertLead C f false (w n)) - A (j n)) atTop (𝓝 0)

variable {h : ℝ} {f : Pair} {C : Phase} {A : ℕ → ℂ}

theorem LocalFormula.centered (d : LocalFormula h f C A) (hp : 0 < h)
    (j : ℕ → ℕ) (hj : Tendsto j atTop atTop) (t : ℝ) (w : ℕ → ℂ)
    (win : Window (cuspCenter h ∘ j) w t) :
    Tendsto (fun n => normalize f false (w n) - A (j n) -
      line f C (-1 / w n - -1 / cuspCenter h (j n))) atTop (𝓝 0) := by
  have pos := fun n => cuspCenter_pos h (j n)
  have sm := (cuspCenter_small hp).comp hj
  have dir := (cuspCenter_dir hp).comp hj
  have off := win.limit sm
  obtain ⟨weight,_,re⟩ := cusp_multiplier_of_offset (z := cuspCenter h ∘ j)
    pos sm dir off
  have shifted := cusp_shift (z := cuspCenter h ∘ j) pos sm dir off
  have g := (d.cont t).tendsto.comp shifted
  have correction := ((weight.sub_const Complex.I).mul_const (C false true)).mul g
  have L := (d.error j hj t w win).add correction
  simp only [sub_self, zero_mul, add_zero] at L
  refine L.congr' ?_
  have per : Function.Periodic (f true) (h : ℂ) := d.compact.per true
  filter_upwards [re] with n hn
  have sideEq : side (w n) = true := by simp [side, hn]
  have perEq : f true (-1 / w n) =
      f true (Complex.I + (-1 / w n - -1 / cuspCenter h (j n))) := by
    rw [← per.sub_nat_mul_eq (x := Complex.I + (-1 / w n - -1 / cuspCenter h (j n))) (j n)]
    rw [cuspCenter_inversion]
    congr 1
    ring
  simp only [line, normalize, invertLead, sideEq, Bool.not_false, perEq, Function.comp_apply]
  ring

private theorem window_one {z w : ℕ → ℂ} {t : ℝ}
    (pos : ∀ n, 0 < (z n).im)
    (e : ∀ᶠ n in atTop, Near (z n) (w n) t) : Window z w t := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [e] with n hn
  simpa using distance_bound (pos n) hn

def LocalFormula.expansion (d : LocalFormula h f C A) (hp : 0 < h) :
    Expansion h (normalize f) where
  z := cuspCenter h
  H := line f C
  base := A
  pos := cuspCenter_pos h
  small := cuspCenter_small hp
  dir := cuspCenter_dir hp
  hol := analyticOnNhd_const.mul d.hol
  nonconst := by
    obtain ⟨u,hu,he⟩ := d.nonconst
    refine ⟨u,hu,?_⟩
    have hc : C false true ≠ 0 := norm_pos_iff.mp (by rw [d.compact.unit]; exact one_pos)
    simpa [line] using mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hc) |>.mt he
  cont t := continuousAt_const.mul (d.cont t)
  formula t w near _ := d.centered hp id tendsto_id t w (window_one (cuspCenter_pos h) near)
  atCusp := rfl
  along := d.centered hp

#print axioms LocalFormula.expansion
end
end KPR
