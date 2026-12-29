import Cutoffs

/- The approximating polynomial and the perturbation that lives in the cone. -/
noncomputable section
open Filter Set Polynomial
open scoped Topology
namespace KLPS

lemma global_smul {f : Fn} (hf : Global f) (c : ℝ) : Global (c • f) :=
  contDiff_const.mul hf

lemma eventually_square : Tendsto (fun s : ℕ => s^2) atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun s hs => hs.trans
    (Nat.le_self_pow (by decide) s)

lemma amp_small (q j : ℕ) (C : ℝ) (hC : 0 ≤ C) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ s in atTop, C * (order q s : ℝ)^j * amp s ≤ b := by
  filter_upwards [bound_of_rate q j C hC hb] with s hs
  exact (mul_le_mul_of_nonneg_left (amp_le s) (by positivity)).trans hs

namespace Seed

variable {g : Fn}

def trial (hg : Seed g) (s : ℕ) : Poly := hg.poly (s^2) + amp s • echo s

lemma trial_eq (hg : Seed g) (s : ℕ) :
    val (hg.trial s) = val (hg.poly (s^2)) + amp s • val (echo s) := by
  ext x
  simp [trial,val,smul_eq_C_mul]

lemma trial_degree (hg : Seed g) {q s : ℕ} (h : Good q s) :
    (hg.trial s).natDegree ≤ 2*s^2 :=
  (natDegree_add_le _ _).trans
    (max_le (hg.degree _) (natDegree_smul_le _ _ |>.trans h.ok.1))

def pert (hg : Seed g) (s : ℕ) : Fn :=
  val (hg.trial s) - hg.loss s - amp s • carrier s

lemma trial_sub_global (hg : Seed g) (s : ℕ) : Global (val (hg.trial s) - hg.loss s) :=
  (global_val _).sub (hg.loss_global _)

lemma pert_global (hg : Seed g) (s : ℕ) : Global (hg.pert s) :=
  ((global_val _).sub (hg.loss_global _)).sub (global_smul (carrier_global _) _)

lemma pert_apply (hg : Seed g) (s : ℕ) (x : ℝ) :
    hg.pert s x = (1-hg.inner x) * val (hg.poly (s^2)) x +
      (1-wide x) * (amp s * val (echo s) x) := by
  simp only [pert,trial_eq,loss,carrier,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul, Pi.mul_apply]
  ring

lemma pert_flat (hg : Seed g) (s : ℕ) (x : ℝ) (_ : x ∈ I) (hx : |x| ≤ radius) :
    hg.pert s x = 0 := by
  rw [hg.pert_apply,bump_one hg.inner hx,
    bump_one wide (hx.trans (by norm_num [radius,wide]))]
  ring

lemma poly_approx (hg : Seed g) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ x ∈ I,
      |iteratedDeriv j (val (hg.poly (s^2))) x - iteratedDeriv j g x| ≤ ε :=
  eventually_square.eventually (hg.limit j _ hε)

lemma pert_nn (hg : Seed g) (q : ℕ) : ∀ᶠ s in atTop, ∀ x ∈ I, 0 ≤ hg.pert s x := by
  have h₀ := hg.poly_approx 0 (half_pos hg.pos)
  have h₁ := echo_vanish q 0 (half_pos hg.pos)
  simp only [iteratedDeriv_zero] at h₀ h₁
  filter_upwards [h₀,h₁] with s hs ht x hx
  rw [hg.pert_apply]
  rcases le_total |x| (1/16) with h | h
  · rw [bump_one wide h, sub_self, zero_mul, add_zero]
    exact mul_nonneg (sub_nonneg.mpr hg.inner.le_one) (hg.poly_nn _ hx)
  have hz : hg.inner.rOut ≤ |x| := by
    change radius + hg.δ ≤ _
    unfold radius
    linarith [hg.small]
  rw [bump_zero _ hz,sub_zero,one_mul]
  have hb : |(1-wide x) * (amp s * val (echo s) x)| ≤ hg.δ/2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr wide.le_one), abs_mul, abs_of_pos (amp_pos s)]
    exact (mul_le_of_le_one_left (mul_nonneg (amp_pos s).le (abs_nonneg _))
      (sub_le_self _ wide.nonneg)).trans (ht x hx)
  linarith [(abs_le.mp hb).1, (abs_le.mp (hs x hx)).1, hg.margin x hx h]

lemma trial_band (hg : Seed g) (q : ℕ) :
    ∀ᶠ s in atTop, ∀ x ∈ I, weight x ≠ 0 →
      |val (hg.trial s) x - amp s * wave (freq s) x| ≤ amp s/12 := by
  have h₀ := hg.small_poly q 0 0 (b := 1/24) (by norm_num)
  have h₁ := bound_of_rate q 0 1 zero_le_one (b := 1/24) (by norm_num)
  simp only [pow_zero,one_mul,mul_one,iteratedDeriv_zero] at h₀ h₁
  filter_upwards [h₀,h₁,eventually_good q] with s hs ht h x hx hw
  have hw' := weight_support hw
  have ha := hs x ((weight_band x hx hw).trans hg.inner.rIn_lt_rOut.le)
  have hb := (h.band (show |x| ≤ 1/8 by linarith)).trans ht
  rw [trial_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_assoc, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (amp_pos s)]
  linarith [mul_le_mul_of_nonneg_left hb (amp_pos s).le]

lemma pert_limit (hg : Seed g) (q j : ℕ) :
    Approaches atTop (fun s => iteratedDeriv j (hg.pert s)) (iteratedDeriv j g) := by
  intro ε hε
  have he : 0 < ε/4 := by positivity
  have h₀ := amp_small q 0 1 zero_le_one he
  simp only [pow_zero, mul_one,one_mul] at h₀
  filter_upwards [hg.poly_approx j he, echo_vanish q j he, hg.loss_jets q j, h₀,
    carrier_jets q j, amp_small q j _ (highCost_nn j) he] with s hp ht hl ha hc hu x hx
  have hl' := (hl x hx).trans ((div_le_self (amp_pos _).le
    (one_le_pow₀ (order_real _ _))).trans ha)
  have ht' : |amp s * iteratedDeriv j (val (echo s)) x| ≤ ε/4 := by
    rw [abs_mul, abs_of_pos (amp_pos _)]; exact ht _ hx
  have hc' : |amp s * iteratedDeriv j (carrier s) x| ≤ ε/4 := by
    rw [abs_mul, abs_of_pos (amp_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_right (hc x hx) (amp_pos _).le).trans hu
  rw [pert, jet_sub (hg.trial_sub_global _) (global_smul (carrier_global _) _),
    jet_sub (global_val _) (hg.loss_global _),trial_eq,
    jet_add (global_val _) (global_smul (global_val _) _),
    jet_smul (global_val _),jet_smul (carrier_global _)]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hp x hx), abs_le.mp hl', abs_le.mp ht', abs_le.mp hc']

lemma plot_limit (hg : Seed g) (q : ℕ) :
    Tendsto (fun s => plot q (hg.pert s) (hg.pert_global s)) atTop
      (𝓝 (plot q g hg.smooth)) := by
  have hz : ∀ x ∈ I, |x| ≤ radius → g x = 0 :=
    fun x _ hx => hg.gap _ (hx.trans (le_add_of_nonneg_right (by have := hg.pos; positivity)))
  refine plot_tendsto (plot_mem q hg.smooth (fun x _ => hg.nn x) hz) _ ?_
  intro j
  exact (hg.pert_limit q j).congr (Eventually.of_forall (fun _ _ _ => rfl))
    (plot_top _ hg.smooth _)

end Seed
end KLPS

#print axioms KLPS.Seed.plot_limit
#print axioms KLPS.Seed.pert_nn
#print axioms KLPS.Seed.trial_band
