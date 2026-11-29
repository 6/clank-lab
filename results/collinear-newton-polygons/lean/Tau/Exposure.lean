import Tau.CandidateBase

namespace TauNewton

open Filter

private theorem eventually_positive_affine {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∀ᶠ n : ℤ in atTop, 0 < n * a + b := by
  filter_upwards [eventually_gt_atTop (max 0 (-b))] with n hn
  have hn0 : 0 ≤ n := by omega
  have hna : n ≤ n * a := le_mul_of_one_le_right hn0 (by omega)
  omega

private theorem eventually_nonzero_affine {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ n : ℤ in atTop, n * a + b ≠ 0 := by
  by_cases hz : a = 0
  · exact Eventually.of_forall fun n => by simpa [hz] using h.resolve_left (not_not.mpr hz)
  by_cases ha : 0 < a
  · exact (eventually_positive_affine ha b).mono fun _ hn => hn.ne'
  · have ha' : 0 < -a := by omega
    filter_upwards [eventually_positive_affine ha' (-b)] with n hn
    rw [mul_neg, ← neg_add] at hn
    exact (neg_pos.mp hn).ne

theorem expose_input {ι : Type} [Fintype ι] (d : ι → Point) (hd : ∀ i, d i ≠ 0)
    (S : Finset Point) (p : Point) (hp : IsVertex S p) :
    ∃ w, Admissible d w ∧ Exposes S p w := by
  obtain ⟨_, w₀, hw₀⟩ := hp
  have hgeneric : ∀ᶠ n : ℤ in atTop, Admissible d (1, n) := by
    simp only [Admissible, eventually_all]
    intro i
    have h : (d i).2 ≠ 0 ∨ (d i).1 ≠ 0 := by
      by_contra! hn
      exact hd i (Prod.ext hn.2 hn.1)
    simpa [wt, add_comm] using (eventually_nonzero_affine h)
  obtain ⟨v, hv⟩ := hgeneric.exists
  have hAdm : ∀ᶠ n : ℤ in atTop, Admissible d (n • w₀ + (1, v)) := by
    simp only [Admissible, eventually_all]
    intro i
    simp only [wt_add_weight, wt_smul_weight]
    exact eventually_nonzero_affine (Or.inr (hv i))
  have hExp : ∀ᶠ n : ℤ in atTop, Exposes S p (n • w₀ + (1, v)) := by
    simp only [Exposes, eventually_all_finset]
    intro q hq
    by_cases he : q = p
    · simp [he]
    · filter_upwards [eventually_positive_affine (sub_pos.mpr (hw₀ q hq he))
          (wt (1, v) q - wt (1, v) p)] with n hn _
      simp only [wt_add_weight, wt_smul_weight]
      rw [mul_sub] at hn
      linarith
  obtain ⟨n, hna, hne⟩ := (hAdm.and hExp).exists
  exact ⟨n • w₀ + (1, v), hna, hne⟩

end TauNewton
