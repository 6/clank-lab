import NBody.Window

noncomputable section
namespace SixSeven
open NBody Set MeasureTheory
open scoped ENNReal

variable [Setting]
local notation "d" => Setting.d

lemma square_to_radius {B : ℝ} (hb : 0 ≤ B) {x p : Space}
    (hp : ‖p‖^2 ≤ B / ‖x‖) : ‖p‖ ≤ √B * ‖x‖ ^ (-(1/2:ℝ)) := by
  rw [Real.rpow_neg (norm_nonneg x),← Real.sqrt_eq_rpow,← div_eq_mul_inv,← Real.sqrt_div hb]
  exact Real.le_sqrt_of_sq_le hp

omit [Setting] in
lemma half_power {B v : ℝ} (hb : 0 ≤ B) (hv : 0 < v) (k : ℕ) :
    (B / v^2) ^ ((k:ℝ)/2) = B ^ ((k:ℝ)/2) / v^k := by
  rw [Real.div_rpow hb (by positivity),← Real.rpow_two,← Real.rpow_mul hv.le,
    show (2:ℝ) * (k/2) = k by ring,Real.rpow_natCast]

/-- Appendix A. The interval location can vary arbitrarily with the relative
position. The width can be chosen separately for each application. -/
theorem pair_shell (hα : α = 1) {B : ℝ} (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → ∀ W : ℝ, 0 ≤ W →
      ∀ S : Set (Space × Space), MeasurableSet S → ∀ c : Space → ℝ,
      (∀ x p, (x,p) ∈ S → ‖x‖ ≤ B/v^2 ∧ ‖p‖^2 ≤ B/‖x‖ ∧
        c x ≤ ‖p‖^2 ∧ ‖p‖^2 ≤ c x + W) →
      ∫⁻ z in S, ENNReal.ofReal (1 + ‖z.2‖/v) ≤ ENNReal.ofReal (C * W / v^(d+2)) := by
  let K := windowConst * (√B)^(d-2) *
    (B^(((d+2:ℕ):ℝ)/2) + √B * B^(((d+1:ℕ):ℝ)/2))
  have hK : 0 ≤ K := by have := windowConst_nonneg; unfold K; positivity
  refine ⟨K+1,by positivity,fun v hv W hw S hs c h => ?_⟩
  have h' := pair_window (ρ := B/v^2) (b := √B) (κ := 1/v)
    (by positivity) (by positivity) hw (by positivity) hs c
    (fun x p hp => ⟨(h x p hp).1,by
      rw [hα]; exact square_to_radius hb (h x p hp).2.1,(h x p hp).2.2⟩)
  simp only [one_div, inv_mul_eq_div] at h'
  refine h'.trans (ENNReal.ofReal_le_ofReal (le_trans ?_
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show K ≤ K+1 by linarith) hw) (by positivity))))
  rw [show (d:ℝ) - α*(d-2)/2 = ((d+2:ℕ):ℝ)/2 by rw [hα]; push_cast; ring,
    show (d:ℝ) - α*(d-1)/2 = ((d+1:ℕ):ℝ)/2 by rw [hα]; push_cast; ring,
    half_power hb hv, half_power hb hv]
  unfold K
  rw [pow_add,pow_succ]
  apply le_of_eq
  field_simp
  ring

end SixSeven
