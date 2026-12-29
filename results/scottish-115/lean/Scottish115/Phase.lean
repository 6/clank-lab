import Scottish115.Motion
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Coordinates on the standard Hopf sphere. Time is measured in turns. -/
noncomputable section
open Set Complex
namespace Scottish115.Hopf

def phase (t : ℝ) : ℂ := exp (↑t * (2 * ↑Real.pi * I))

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  convert norm_exp_ofReal_mul_I (t * (2*Real.pi)) using 2
  unfold phase
  push_cast
  ring_nf

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase, ofReal_add, add_mul, exp_add]

theorem phase_pow (t : ℝ) (k : ℕ) : phase t ^ k = phase (k*t) := by
  simp only [phase, ← exp_nat_mul, ofReal_mul, ofReal_natCast, mul_assoc]

theorem phase_int (k : ℤ) : phase k = 1 := by
  simp [phase]

theorem phase_one {t : ℝ} (h : phase t = 1) : ∃ k : ℤ, t = k := by
  obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h
  have hn : (2 * (Real.pi:ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact ⟨k, ofReal_injective (by rw [ofReal_intCast]; exact mul_right_cancel₀ hn hk)⟩

theorem phase_quarter : phase (1/4) = I := by
  unfold phase
  convert exp_pi_div_two_mul_I using 2
  push_cast
  ring

theorem phase_half : phase (1/2) = -1 := by
  rw [show (1:ℝ)/2 = 1/4+1/4 by norm_num, phase_add, phase_quarter, I_mul_I]

theorem phase_mod {s t : ℝ} (h : Modulo 1 s t) : phase s = phase t := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_one, phase_add, phase_int, mul_one]

theorem phase_arg (z : ℂ) : (‖z‖:ℂ) * phase (z.arg / (2*Real.pi)) = z := by
  have hπ : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold phase
  convert norm_mul_exp_arg_mul_I z using 3
  push_cast
  field_simp

theorem phase_onto {z : ℂ} (hz : ‖z‖ = 1) : ∃ t : ℝ, phase t = z :=
  ⟨_, by simpa [hz] using phase_arg z⟩

theorem phase_match {z w : ℂ} (he : ‖z‖ = ‖w‖) : ∃ t : ℝ, phase t * z = w := by
  refine ⟨w.arg / (2*Real.pi) - z.arg / (2*Real.pi), ?_⟩
  have h := phase_arg z
  conv_lhs => arg 2; rw [← h]
  rw [he, mul_left_comm, ← phase_add, sub_add_cancel, phase_arg]

theorem rational_phase {z : ℂ} {k : ℕ} (hk : 0 < k) (h : z^k = 1) :
    ∃ a : ℕ, a < k ∧ phase (a / (k:ℝ)) = z := by
  have hn : ‖z‖ = 1 := by
    have hh : ‖z‖^k = 1 := by rw [← norm_pow, h, norm_one]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp (by simpa using hh)
  obtain ⟨t, ht⟩ := phase_onto hn
  obtain ⟨i, hi, _⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one t 0
  let r := t - i • (1:ℝ)
  have hr : 0 ≤ r := hi.1
  have hr' : r < 1 := by simpa [r] using hi.2
  have he : phase r = z := by
    rw [← ht]
    exact (phase_mod ⟨i, by unfold r; rw [zsmul_eq_mul]; ring⟩).symm
  rw [← he, phase_pow] at h
  obtain ⟨a, ha⟩ := phase_one h
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ha' : (0:ℝ) ≤ a := ha ▸ mul_nonneg hk'.le hr
  lift a to ℕ using (by exact_mod_cast ha' : 0 ≤ a)
  push_cast at ha
  have hv : a/(k:ℝ) = r := (div_eq_iff hk'.ne').mpr (by rw [← ha, mul_comm])
  refine ⟨a, ?_, hv ▸ he⟩
  exact_mod_cast (div_lt_one hk').mp (show a/(k:ℝ) < 1 by rw [hv]; linarith)

end Scottish115.Hopf
