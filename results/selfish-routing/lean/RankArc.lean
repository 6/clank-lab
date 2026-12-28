import Horizon

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

theorem cumulative_mono {f : ℝ → ℝ} (h : Network.Cumulative f) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : f a ≤ f b :=
  sub_nonneg.mp (h.2.choose_spec.2 a b ha hab).1

variable {A B : G.Curves} (svc : G.Service A B) (e : G.E)
include svc

theorem causal {x : ℝ} (hx : 0 ≤ x) : B e (x + G.delay e) ≤ A e x := by
  simpa using ((svc e).2.2.2 x hx).1 x hx le_rfl

theorem serviceCap {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    B e b - B e a ≤ G.cap e * (b-a) := by
  rcases le_total b (G.delay e) with hb | hb
  · rw [(svc e).2.2.1 b (ha.trans hab) hb, (svc e).2.2.1 a ha (hab.trans hb), sub_self]
    exact mul_nonneg (G.capPos e).le (sub_nonneg.mpr hab)
  have service (t : ℝ) (ht : G.delay e ≤ t) :=
    (svc e).2.2.2 (t-G.delay e) (sub_nonneg.mpr ht)
  have h := (service b hb).1
  rw [sub_add_cancel] at h
  rcases le_total a (G.delay e) with h₀ | h₀
  · rw [(svc e).2.2.1 a ha h₀, sub_zero]
    have k := h 0 le_rfl (sub_nonneg.mpr hb)
    rw [(svc e).1.1, zero_add, sub_zero] at k
    exact k.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h₀ _) (G.capPos e).le)
  obtain ⟨r, hr, hra, eq⟩ := (service a h₀).2
  rw [sub_add_cancel] at eq
  linarith only [h r hr (hra.trans (sub_le_sub_right hab _)), eq]

theorem exit_ge {x : ℝ} (hx : 0 ≤ x) :
    x + G.delay e ≤ G.exitAt A B e x := by
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (causal svc e hx)) (G.capPos e).le)

theorem fifo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    G.exitAt A B e a ≤ G.exitAt A B e b := by
  have h := serviceCap svc e (add_nonneg ha (G.delayNN e)) (add_le_add hab (le_refl _))
  have h' := cumulative_mono (svc e).1 ha hab
  unfold Network.exitAt
  apply (mul_le_mul_iff_left₀ (G.capPos e)).mp
  rw [add_mul (a + _), add_mul (b + _), div_mul_cancel₀ _ (G.capPos e).ne',
    div_mul_cancel₀ _ (G.capPos e).ne']
  linarith only [h, h']

theorem rankBounds {x y x' y' : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ x') (hy' : y ≤ y')
    (ha : A e x = B e y) (hb : A e x' = B e y')
    (exit : y' ≤ G.exitAt A B e x') :
    Bounds (G.cap e) (G.delay e) x y x' y' (A e x' - A e x) := by
  have hmon : MonotoneOn (B e) (Ici 0) := fun _ ha _ _ h => cumulative_mono (svc e).2.1 ha h
  refine ⟨sub_nonneg.mpr (cumulative_mono (svc e).1 hx hx'), ?_, ?_⟩
  · have hm : 0 ≤ max y (x + G.delay e) := hy.trans (le_max_left ..)
    have hB : B e (max y (x + G.delay e)) ≤ A e x := by
      rcases le_total y (x + G.delay e) with h | h
      · rw [max_eq_right h]; exact causal svc e hx
      rw [max_eq_left h, ha]
    rw [hb]
    rcases le_total (max y (x + G.delay e)) y' with h | h
    · exact (sub_le_sub_left hB _).trans ((serviceCap svc e hm h).trans
        (mul_le_mul_of_nonneg_left (le_max_right ..) (G.capPos e).le))
    exact (sub_nonpos.mpr ((hmon (hy.trans hy') hm h).trans hB)).trans
      (mul_nonneg (G.capPos e).le (le_max_left ..))
  · unfold Network.exitAt at exit
    have hh := (le_div_iff₀ (G.capPos e)).mp (sub_le_iff_le_add'.mpr exit)
    have hc := serviceCap svc e (add_nonneg (hx.trans hx') (G.delayNN e))
      (le_max_right y (x' + G.delay e))
    have hB := hmon hy (hy.trans (le_max_left ..)) (le_max_left y (x' + G.delay e))
    linarith only [hh, hc, hB, ha]

end
end Traffic.Forever

#print axioms Traffic.Forever.serviceCap
#print axioms Traffic.Forever.fifo
#print axioms Traffic.Forever.rankBounds
