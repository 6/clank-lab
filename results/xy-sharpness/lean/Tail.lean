import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace Rotor.Five
open Real MeasureTheory Set
noncomputable section

/-- Chord on [0,π/4], applied at half the angle. -/
lemma cos_gap {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ π/2) :
    4 * x^2 / π^2 ≤ 1 - cos x := by
  have hp := Real.pi_pos
  let t := 2 * x / π
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, hp.le⟩)
    (show π/4 ∈ Icc (0:ℝ) π from ⟨by positivity, by linarith⟩)
    (sub_nonneg.mpr hu) ht (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_four] at h
  have e : t * (π / 4) = x / 2 := by unfold t; field_simp; ring
  rw [e] at h
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, div_pow (√2), Real.sq_sqrt (by norm_num)] at h2
  have c := cos_two_mul' (x/2)
  rw [show 2 * (x / 2) = x by ring] at c
  have ht2 : 4 * x^2 / π^2 = t^2 := by unfold t; ring
  rw [ht2]
  linarith [sin_sq_add_cos_sq (x/2)]

/-- One coordinate's exponential factor. -/
def factor (j x : ℝ) := exp (-(2*j/5) * (1 - cos x))

lemma gaussian_majorant {j x : ℝ} (hj : 400 ≤ j) (hx : x ∈ Icc 0 π) :
    factor j x ≤ exp (-(8*j/(5*π^2)) * x^2) + exp (-(2*j/5)) := by
  unfold factor
  rcases le_total x (π/2) with h | h
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (exp_pos _).le
    calc
      _ ≤ -(2*j/5) * (4 * x^2 / π^2) :=
        mul_le_mul_of_nonpos_left (cos_gap hx.1 h) (by linarith)
      _ = _ := by ring
  · refine le_add_of_nonneg_of_le (exp_pos _).le (Real.exp_le_exp.mpr ?_)
    have c := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hx.2, pi_pos])
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ j by linarith) c]

lemma small_exp {j : ℝ} (hj : 400 ≤ j) : exp (-(2*j/5)) ≤ 1 / (100 * √j) := by
  have jp : 0 < j := by linarith
  have rt : 20 ≤ √j := (Real.le_sqrt (by norm_num) jp.le).mpr (by linarith)
  have rj : 20 * √j ≤ j := by nlinarith [sq_sqrt jp.le]
  have e := pow_div_factorial_le_exp (2*j/5) (by positivity) 2
  norm_num [Nat.factorial] at e
  rw [exp_neg, one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hj jp.le]

lemma small_root {j : ℝ} (hj : 400 ≤ j) :
    √(π / (8*j/(5*π^2))) / 2 ≤ π * (71 / (100 * √j)) := by
  have jp : 0 < j := by linarith
  have pp := Real.pi_pos
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, div_pow, mul_pow, sq_sqrt jp.le]
  field_simp
  linarith [pi_lt_d2]

lemma factor_integral {j : ℝ} (hj : 400 ≤ j) :
    (∫ x in Ioc (0:ℝ) π, factor j x) ≤ π * (72 / (100 * √j)) := by
  let b := 8*j/(5*π^2)
  have jp : 0 < j := by linarith
  have bp : 0 < b := by unfold b; positivity
  have ci : IntegrableOn (factor j) (Ioc 0 π) :=
    (show Continuous (factor j) by unfold factor; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have gi := integrable_exp_neg_mul_sq bp
  have ei : IntegrableOn (fun _ : ℝ => exp (-(2*j/5))) (Ioc 0 π) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc
    _ ≤ ∫ x in Ioc (0:ℝ) π, exp (-b*x^2) + exp (-(2*j/5)) :=
      setIntegral_mono_on ci (gi.integrableOn.add ei) measurableSet_Ioc
        (fun _ hx => gaussian_majorant hj (Ioc_subset_Icc_self hx))
    _ = (∫ x in Ioc (0:ℝ) π, exp (-b*x^2)) + π * exp (-(2*j/5)) := by
      rw [integral_add gi.integrableOn ei, ← intervalIntegral.integral_of_le pi_pos.le,
        ← intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, intervalIntegral.integral_of_le pi_pos.le]
    _ ≤ (∫ x in Ioi (0:ℝ), exp (-b*x^2)) + π * (1/(100 * √j)) := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left (small_exp hj) pi_pos.le)
      exact setIntegral_mono_set gi.integrableOn (Filter.Eventually.of_forall fun x => (exp_pos _).le)
        (Filter.Eventually.of_forall fun _ hx => hx.1)
    _ ≤ _ := by
      rw [integral_gaussian_Ioi]
      unfold b
      apply (add_le_add (small_root hj) le_rfl).trans
      exact le_of_eq (by ring)

/-- Average over n independent angles, with a partial cosine sum x.
At n=5 and x=0 this is the five-dimensional even moment. -/
def moment (j : ℕ) : ℕ → ℝ → ℝ
  | 0, x => (x / 5)^(2*j)
  | n+1, x => (∫ a in Ioc (0:ℝ) π, moment j n (x + cos a)) / π

lemma moment_pos (j n : ℕ) (x : ℝ) : 0 ≤ moment j n x := by
  induction n generalizing x with
  | zero => rw [moment, pow_mul]; exact pow_nonneg (sq_nonneg _) _
  | succ n ih =>
    rw [moment]
    exact div_nonneg (integral_nonneg (fun _ => ih _)) pi_pos.le

lemma factor_flip (j : ℝ) :
    (∫ x in Ioc (0:ℝ) π, factor j (π-x)) = ∫ x in Ioc (0:ℝ) π, factor j x := by
  rw [← intervalIntegral.integral_of_le pi_pos.le, ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

def envelope (j : ℕ) (n : ℕ) (x : ℝ) :=
  exp (2 * j / 5 * (x - (5 - (n:ℝ)))) * (72 / (100 * √(j:ℝ)))^n

lemma integrate_env (j n : ℕ) (hj : 400 ≤ (j:ℝ)) (x : ℝ) :
    (∫ a in Ioc (0:ℝ) π, envelope j n (x + cos a) + envelope j n (-(x + cos a))) ≤
    (envelope j (n+1) x + envelope j (n+1) (-x)) * π := by
  let c := fun y : ℝ => exp (2 * j / 5 * (y - (5 - ((n+1:ℕ):ℝ)))) *
    (72 / (100 * √(j:ℝ)))^n
  have f (a : ℝ) : envelope j n (x + cos a) = c x * factor j a := by
    unfold envelope c factor
    rw [mul_right_comm _ _ (exp _), ← exp_add]
    push_cast
    ring_nf
  have g (a : ℝ) : envelope j n (-(x + cos a)) = c (-x) * factor j (π-a) := by
    unfold envelope c factor
    rw [cos_pi_sub, mul_right_comm _ _ (exp _), ← exp_add]
    push_cast
    ring_nf
  simp_rw [f, g]
  have u : IntegrableOn (fun a => c x * factor j a) (Ioc 0 π) :=
    (show Continuous (fun a => c x * factor j a) by unfold factor; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have v : IntegrableOn (fun a => c (-x) * factor j (π-a)) (Ioc 0 π) :=
    (show Continuous (fun a => c (-x) * factor j (π-a)) by unfold factor; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_add u v, integral_const_mul, integral_const_mul, factor_flip, ← add_mul]
  apply (mul_le_mul_of_nonneg_left (factor_integral hj) (show 0 ≤ c x + c (-x) by unfold c; positivity)).trans
  unfold envelope c
  rw [pow_succ]
  exact le_of_eq (by ring)

lemma moment_le (j n : ℕ) (hj : 400 ≤ (j:ℝ)) (x : ℝ) :
    moment j n x ≤ envelope j n x + envelope j n (-x) := by
  induction n generalizing x with
  | zero =>
    have aux (y : ℝ) (hy : 0 ≤ y) : (y/5)^(2*j) ≤ envelope j 0 y := by
      unfold envelope
      simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one]
      have h : y/5 ≤ exp (y/5-1) := by linarith [add_one_le_exp (y/5-1)]
      apply (pow_le_pow_left₀ (by positivity) h (2*j)).trans
      rw [← exp_nat_mul]
      push_cast
      exact le_of_eq (by ring_nf)
    rw [moment]
    rcases le_total 0 x with hx | hx
    · exact le_add_of_le_of_nonneg (aux x hx) (by unfold envelope; positivity)
    · have h := aux (-x) (by linarith)
      rw [neg_div, pow_mul, neg_sq, ← pow_mul] at h
      exact le_add_of_nonneg_of_le (by unfold envelope; positivity) h
  | succ n ih =>
    rw [moment, div_le_iff₀ pi_pos]
    apply le_trans _ (integrate_env j n hj x)
    have hi : IntegrableOn (fun a => envelope j n (x + cos a) + envelope j n (-(x + cos a))) (Ioc 0 π) :=
      (show Continuous (fun a => envelope j n (x + cos a) + envelope j n (-(x + cos a)))
        by unfold envelope; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => moment_pos j n _) hi
      (Filter.Eventually.of_forall fun _ => ih _)

lemma gaussian_return (j : ℕ) (hj : 400 ≤ (j:ℝ)) :
    moment j 5 0 ≤ (2/5) / (√(j:ℝ))^5 := by
  apply (moment_le j 5 hj 0).trans
  norm_num [envelope]
  have jp : 0 < (j:ℝ) := by linarith
  field_simp
  norm_num


/-- A telescoping majorant for the bubble tail, beginning with j=401. -/
def budget (n : ℕ) := (8/5) / √((n:ℝ)+400)
def remainder (n : ℕ) := moment (n+401) 5 0
def weighted (n : ℕ) := (2*((n:ℝ)+401)-1) * remainder n

/-- The rationalized difference of adjacent inverse roots dominates
half the inverse cube of the larger root. -/
lemma telescope {x y : ℝ} (hy : 0 < y) (hx : 0 < x) (h : x^2 = y^2 + 1) :
    (4/5) / x^3 ≤ (8/5) / y - (8/5) / x := by
  have a : y ≤ x := by nlinarith
  have c : (x - y) * (x + y) = 1 := by nlinarith
  have d : 1 ≤ (x - y) * (2*x) := by
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr a)]
  have e : y ≤ 2 * x^2 * (x-y) := by nlinarith [mul_le_mul_of_nonneg_left d hx.le]
  field_simp
  linarith

lemma weighted_step (n : ℕ) : weighted n ≤ budget n - budget (n+1) := by
  let j := n + 401
  have hj : 400 ≤ (j:ℝ) := by unfold j; push_cast; linarith
  have jp : 0 < (j:ℝ) := by linarith
  have w : weighted n = (2*(j:ℝ)-1) * moment j 5 0 := by
    unfold weighted remainder j
    push_cast
    rfl
  rw [w]
  calc
    _ ≤ (2*(j:ℝ)) * ((2/5) / (√(j:ℝ))^5) :=
      mul_le_mul (by linarith) (gaussian_return j hj) (moment_pos j 5 0) (by positivity)
    _ = (4/5) / (√(j:ℝ))^3 := by
      field_simp
      nlinarith [sq_sqrt jp.le]
    _ ≤ _ := by
      unfold budget
      rw [show ((n+1:ℕ):ℝ)+400 = (j:ℝ) by unfold j; push_cast; ring]
      apply telescope (by positivity) (by positivity)
      rw [sq_sqrt jp.le, sq_sqrt (by positivity)]
      unfold j
      push_cast
      ring

theorem gaussian_tails :
    (Summable weighted ∧ ∑' n, weighted n ≤ 2/25) ∧
    (Summable remainder ∧ ∑' n, remainder n ≤ 1/10000) := by
  have u (n) : 0 ≤ remainder n := moment_pos _ _ _
  have w (n) : 800 * remainder n ≤ weighted n := by
    unfold weighted
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) (u n)
  have v (n) : 0 ≤ weighted n := (mul_nonneg (by norm_num) (u n)).trans (w n)
  have p (n) : ∑ i ∈ Finset.range n, weighted i ≤ 2/25 := by
    apply (Finset.sum_le_sum (fun i _ => weighted_step i)).trans
    rw [Finset.sum_range_sub']
    have z : budget 0 = 2/25 := by
      norm_num [budget, show √(400:ℝ) = 20 by exact Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.mpr (by norm_num)]
    rw [z]
    exact sub_le_self _ (by unfold budget; positivity)
  have q (n) : ∑ i ∈ Finset.range n, remainder i ≤ 1/10000 := by
    have h := (Finset.sum_le_sum (s := Finset.range n) (fun i _ => w i)).trans (p n)
    rw [← Finset.mul_sum] at h
    linarith
  exact ⟨⟨summable_of_sum_range_le v p, Real.tsum_le_of_sum_range_le v p⟩,
    ⟨summable_of_sum_range_le u q, Real.tsum_le_of_sum_range_le u q⟩⟩

#print axioms gaussian_tails

end
end Rotor.Five
