import Flight.ShellSpeed
import Flight.Ordinary
import Flight.CutVolume
import Flight.PaymentState

/-! # Cutting the outer box by the actual closest distance -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter
open scoped RealInnerProductSpace

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : Config (Fin n)} {v H C R : ℝ}

include hm in
lemma mixed_norm (q u : Config (Fin n)) :
    |mixed m q u| ≤ (∑ i,m i)*‖q‖*‖u‖ := by
  unfold mixed
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_pos (hm i),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_le_pi_norm q i) (norm_le_pi_norm u i) (norm_nonneg _) (norm_nonneg _))) (hm i).le

include hm in
lemma norm_from_energy (hα : α = 1) (hH : 0 ≤ H) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ q u : Config (Fin n), ConservedBounds m H q u →
      0 < ‖d.x q‖ → ‖d.x q‖ ≤ 1 → OffPair d q ‖d.x q‖ →
        ‖(q,u)‖ ≤ L * ‖d.x q‖ ^ (-(1/2:ℝ)) := by
  obtain ⟨a,ha,hi⟩ := inertia_lower hm
  let M := ∑ i,m i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (hm i).le
  let F := H+M^2/2+m d.i*m d.j
  have hf : 0 ≤ F := add_nonneg (by positivity) (mul_pos (hm _) (hm _)).le
  let B := Real.sqrt (2*F/a)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  let L := max (max 1 B) ((H+2*H*M*B)/a)
  have hl : 1 ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hl' : H+2*H*M*B ≤ a*L := (div_le_iff₀' ha).mp (le_max_right _ _)
  refine ⟨L,hl,fun q u hc hp hx ho => ?_⟩
  let W := ‖d.x q‖ ^ (-(1/2:ℝ))
  have hw : 1 ≤ W := (cut_one (le_refl 1) hp hx).trans (min_le_right _ _)
  have hw' : 0 < W := zero_lt_one.trans_le hw
  have hu : ‖u‖ ≤ B * W := by
    have h₁ := (rest_bounds d hm hα hp ho).1
    have h₂ := (abs_le.mp hc.energy).2
    have h₃ : H ≤ H / ‖d.x q‖ := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hH hx)
    unfold restPotential at h₁
    unfold totalEnergy at h₂
    have he : kinetic m u ≤ F / ‖d.x q‖ := by
      unfold F M
      rw [add_div,add_div,div_div]
      linarith
    have hki : inertia m u = 2 * kinetic m u := by
      rw [inertia,kinetic, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    unfold B W
    rw [Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,← Real.sqrt_div (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [div_right_comm, le_div_iff₀' ha,mul_div_assoc]
    linarith [hi u]
  rw [Prod.norm_def,max_le_iff]
  refine ⟨?_,hu.trans (mul_le_mul_of_nonneg_right
    (le_trans (le_max_right _ _) (le_max_left _ _)) hw'.le)⟩
  by_contra! hq
  have hq' : 1 ≤ ‖q‖ := (one_le_mul_of_one_le_of_one_le hl hw).trans hq.le
  have hq₀ := zero_lt_one.trans_le hq'
  have h₁ := (hi q).trans hc.position
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h₁
  have h₂ := (mixed_norm hm q u).trans (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ M * ‖q‖ by positivity))
  change |mixed m q u| ≤ M * ‖q‖ * (B * W) at h₂
  have h₃ := le_mul_of_one_le_right hH (one_le_mul_of_one_le_of_one_le hq' hw)
  have h₄ := mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ ‖q‖*W)
  have h₅ := mul_lt_mul_of_pos_left hq (mul_pos ha hq₀)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hH,h₃,h₄,h₅]

lemma merged_norm (h : d.OuterBound hm q R) : ‖d.merged hm q‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h.1)]
  rintro (_|i)
  · exact h.1
  · exact h.2 _ i.property

lemma merged_moment (q : Config (Fin n)) :
    moment (d.mass hm) (d.merged hm q) = moment m q := by
  rw [moment,moment,d.split_sum,Fintype.sum_option]
  exact congrArg (· + ∑ i : d.Exterior, m i • q i) (d.center_eq hm q)

end SixSeven.Flight
