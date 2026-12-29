import Perturbation

/- One sequence of constants works for every seed, open set and derivative cutoff. -/
noncomputable section
open Set Filter
namespace KLPS

lemma carrier_scaled (q r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ x ∈ I,
      (order q s : ℝ)^q * |iteratedDeriv r (prim q (carrier s)) x| ≤
        C * (order q s : ℝ)^r := by
  rcases le_total q r with h | h
  · refine ⟨_, highCost_nn (r-q), ?_⟩
    filter_upwards [carrier_jets q (r-q)] with s hs x hx
    rw [prim_high (carrier_global _).continuous h]
    refine (mul_le_mul_of_nonneg_left (hs x hx) (by positivity)).trans ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le h]
  obtain ⟨C,hC,hc⟩ := carrier_prims q (q-r)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with s hs x hx
  have hn : 0 < (order q s : ℝ) := by exact_mod_cast order_pos q s
  rw [prim_low (carrier_global _).continuous h]
  refine (mul_le_mul_of_nonneg_left (hs x hx) (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_assoc,← pow_add,Nat.add_sub_of_le h,mul_comm]

def uniformCost (q r : ℕ) := 2^q + (carrier_scaled q r).choose

lemma uniformCost_nn (q r : ℕ) : 0 ≤ uniformCost q r :=
  add_nonneg (by positivity) (carrier_scaled q r).choose_spec.1

namespace Seed
variable {g : Fn}

lemma loss_scaled (hg : Seed g) (q r : ℕ) :
    ∀ᶠ s in atTop, ∀ x ∈ I,
      (order q s : ℝ)^q * |iteratedDeriv r (prim q (hg.loss s)) x| ≤ 2^q * amp s := by
  rcases le_total q r with h | h
  · filter_upwards [hg.loss_jets q (r-q)] with s hs x hx
    have hn : 0 < (order q s : ℝ) := by exact_mod_cast order_pos q s
    rw [prim_high (hg.loss_global _).continuous h]
    refine (mul_le_mul_of_nonneg_left (hs x hx) (by positivity)).trans ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    exact le_mul_of_one_le_left (amp_pos _).le (one_le_pow₀ (by norm_num))
  have hl := hg.loss_jets q 0
  simp only [iteratedDeriv_zero] at hl
  filter_upwards [hl] with s hs x hx
  have hn : 0 < (order q s : ℝ) := by exact_mod_cast order_pos q s
  rw [prim_low (hg.loss_global _).continuous h]
  refine (mul_le_mul_of_nonneg_left (prim_bound hs (q-r) x hx) (by positivity)).trans ?_
  rw [mul_left_comm,mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (amp_pos _).le

lemma difference (hg : Seed g) (q s : ℕ) :
    prim q (val (hg.trial s)) - prim q (hg.pert s) =
      prim q (hg.loss s) + amp s • prim q (carrier s) := by
  rw [pert,prim_sub (hg.trial_sub_global _).continuous
    (global_smul (carrier_global _) _).continuous, prim_smul,
    prim_sub (global_val _).continuous (hg.loss_global _).continuous]
  abel

lemma scaled_jets (hg : Seed g) (q r : ℕ) :
    ∀ᶠ s in atTop, ∀ x ∈ I,
      (order q s : ℝ)^q * |iteratedDeriv r (prim q (hg.pert s)) x -
        iteratedDeriv r (prim q (val (hg.trial s))) x| ≤
        uniformCost q r * ((order q s : ℝ)^r * amp s) := by
  filter_upwards [hg.loss_scaled q r, (carrier_scaled q r).choose_spec.2] with s hl hc x hx
  have h := mul_le_mul_of_nonneg_right (hc x hx) (amp_pos s).le
  have h' := mul_le_mul_of_nonneg_right (one_le_pow₀ (order_real q s) (n := r))
    (mul_nonneg (show (0 : ℝ) ≤ 2^q by positivity) (amp_pos s).le)
  rw [abs_sub_comm, ← jet_sub ((global_val _).prim _) ((hg.pert_global _).prim _),
    hg.difference, jet_add ((hg.loss_global _).prim _) (global_smul ((carrier_global _).prim _) _),
    jet_smul ((carrier_global _).prim _)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [abs_mul, abs_of_pos (amp_pos _),uniformCost]
  linarith [hl x hx]

end Seed
end KLPS

#print axioms KLPS.Seed.scaled_jets
