import Planar.Reduction
import Planar.Energy

/-! Conservation for the event exactly as parametrized in Reduction. -/
set_option autoImplicit false
open Finset Set
namespace Planar
noncomputable section
variable (S : System)

theorem kinetic_difference (p : Phase) :
    energy S p = Energy.H S.m S.α (lift S p.1) (lift S p.2) := by
  unfold energy Energy.H Energy.K Energy.U
  simp only [radius, Energy.radius, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    sum_filter, Real.rpow_neg (Real.sqrt_nonneg _), div_eq_mul_inv]
  ring

theorem mass_accel (x : Five) (i : Fin 5) :
    S.m i • accel S x i = Energy.force S.m S.α x i := by
  unfold accel Energy.force
  rw [Finset.smul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ite_true, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_ite, smul_zero, Energy.pairForce, smul_smul]
  split
  · subst j
    simp
  · have r : radius (x j - x i) = Energy.radius (x i - x j) := by
      unfold radius Energy.radius
      simp only [Prod.fst_sub, Prod.snd_sub]
      rw [sub_sq_comm (x j).1, sub_sq_comm (x j).2]
    rw [r, show -S.α - 2 = -(S.α + 2) by ring,
      Real.rpow_neg (show 0 ≤ Energy.radius _ from Real.sqrt_nonneg _),
      ← neg_sub (x i) (x j), smul_neg, ← neg_smul]
    congr 1
    ring

theorem burst_conserved {W : ℝ} {p : Phase} (h : burst S W p) :
    ∃ (x v : ℝ → Five) (t a b : ℝ), |t| ≤ S.T ∧ 0 ∈ Ioo a b ∧ t ∈ Ioo a b ∧
      x 0 = lift S p.1 ∧ v 0 = lift S p.2 ∧ (∃ i, W < radius (v t i)) ∧
      Energy.Ordinary S.m S.α (Ioo a b) x v ∧
      ∀ s ∈ Ioo a b, Energy.H S.m S.α (x s) (v s) = energy S p ∧
        Energy.J S.m (x s) (v s) = angular S p := by
  obtain ⟨x,v,t,a,b,hw,h₀,ht,hx,hv,hit,eq⟩ := h
  have ord : Energy.Ordinary S.m S.α (Ioo a b) x v := by
    refine ⟨S.positive, isOpen_Ioo, convex_Ioo a b, ?_,
      fun s hs i => ((eq s hs).2 i).1, ?_⟩
    · exact fun s hs i j hij e => hij ((eq s hs).1 e)
    · intro s hs i
      rw [← mass_accel, inv_smul_smul₀ (S.positive i).ne']
      exact ((eq s hs).2 i).2
  refine ⟨x,v,t,a,b,hw,h₀,ht,hx,hv,hit,ord,?_⟩
  intro s hs
  rw [ord.energy_conserved hs h₀, ord.angular_momentum_conserved hs h₀, hx, hv,
    kinetic_difference]
  exact ⟨rfl, rfl⟩

end
end Planar
