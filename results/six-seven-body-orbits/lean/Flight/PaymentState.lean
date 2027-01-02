import Flight.FastCost
import Flight.Window
import Flight.Discharge

/-! # State tests for the visit majorant

The spatial estimate can discard the fast torque contribution only
where the endpoint bound applies. Even there it must still pay the other
rates. All momentum restrictions disappear below h. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped Topology ENNReal

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {d : Triple n} {a b t H R J D E C K v : ℝ} {q u : ℝ → Config (Fin n)}

structure VisitState (H C v : ℝ) (d : Triple n) (x y : Config (Fin n)) : Prop where
  conserved : ConservedBounds m H x y
  free : Function.Injective x
  radius : d.S hm x ≤ 2*s n v
  sep : d.Qge hm x (qScale n v)
  position : d.OuterBound hm x (C*v)
  speed : d.OuterBound hm y (C*v)
  spin : ∀ i j, |d.spin hm x y i j| ≤ C*lam n v
  momentum : h n v ≤ d.S hm x → ∀ w, d.Same w → w.Closest x → ‖w.p hm y‖ ≤ C*v

def FarFast (D v : ℝ) (d : Triple n) (x y : Config (Fin n)) : Prop :=
  h n v ≤ d.S hm x ∧ ∃ w, d.Same w ∧ w.Closest x ∧
    D < d.S hm x * ‖w.p hm y‖^2 ∧ v ^ (0.32:ℝ) ≤ separation d hm x * ‖w.p hm y‖

structure Payments (H C D K v : ℝ) (G : FullPhase (Fin n) → ℝ≥0∞) : Prop where
  window : ∀ d x y, Ordinary hm v x y → ConservedBounds m H x y → Function.Injective x →
    nearContact d hm v x → ENNReal.ofReal (K*v^3) ≤ G (x,y)
  accel : ∀ d x y, VisitState hm H C v d x y →
    ENNReal.ofReal (accelerationRate m (separation d hm x)/v) ≤ G (x,y)
  work : ∀ d x y, VisitState hm H C v d x y →
    ENNReal.ofReal (variationCost m C v (separation d hm x)) ≤ G (x,y)
  crossing : ∀ d x y, VisitState hm H C v d x y →
    separation d hm x ∈ Icc (qScale n v) (2*qScale n v) →
    ENNReal.ofReal (2*(C*v)/qScale n v) ≤ G (x,y)
  torque : ∀ d x y, VisitState hm H C v d x y → ¬ FarFast hm D v d x y →
    ENNReal.ofReal (spinRate m (d.S hm x) (separation d hm x)/lam n v) ≤ G (x,y)

def VisitMajorant (H C D K T : ℝ) : Prop :=
  ∃ (G : ℝ → FullPhase (Fin n) → ℝ≥0∞) (B A : ℝ → ℝ),
    Tendsto B atTop (𝓝 0) ∧ Tendsto A atTop (𝓝 0) ∧
    ∀ᶠ v in atTop, 0 ≤ B v ∧ Measurable (G v) ∧
      (∫⁻ z, G v z) * ENNReal.ofReal T ≤ ENNReal.ofReal (A v) ∧
      Payments hm H C D K v (fun z => G v z + ENNReal.ofReal (B v))

lemma fast_payment (hv : 1 ≤ v) (hj : lam n v ≤ J) (hf : FastTimes hm H D E v)
    (hr : Regular m q u (Icc a b)) (hc : WithinCaps d hm v R (2*J) q u (Icc a b))
    (hs : ∀ t ∈ Icc a b, VisitState hm H C v d (q t) (u t)) (ht : t ∈ Icc a b)
    (h : FarFast hm D v d (q t) (u t)) :
    spinRate m (d.S hm (q t)) (separation d hm (q t))/J ≤
      fastCost m C E v * endWeight (v/s n v) a b t := by
  obtain ⟨hh,w,hw,hcl,hg,hq⟩ := h
  have hv₀ := zero_lt_one.trans_le hv
  have hd := hf d R (2*J) a b t q u hr hc (fun x hx => (hs x hx).conserved.energy) ht w hw hcl hg
  have hp := (hs t ht).momentum hh w hw hcl
  have hQ := (le_separation d hm).mpr ⟨qScale_le_one n hv,hc.sep t ht⟩
  exact spin_by_cube hm hv₀ ((Real.rpow_pos_of_pos hv₀ _).trans_le hQ) (d.S_nonneg hm _)
    (hc.radius t ht) hj hq (cube_weight hv₀ (Real.rpow_pos_of_pos hv₀ _) (norm_nonneg _) hp ht hd)

theorem budget_of_payments (hv : 1 ≤ v) (hC : 0 < C) (hR : v ≤ R) (hR' : 2*R ≤ C*v)
    (hJ : lam n v ≤ J) (hf : FastTimes hm H D E v)
    (ht : fastCost m C E v * (2*Real.pi) < 1/2)
    (hab : a ≤ b) (hr : Regular m q u (Icc a b))
    (hc : WithinCaps d hm v (2*R) (2*J) q u (Icc a b))
    (hs : ∀ t ∈ Icc a b, VisitState hm H C v d (q t) (u t))
    {G : FullPhase (Fin n) → ℝ≥0∞} (hg : Payments hm H C D K v G)
    (hi : (∫⁻ t in Ioc a b, G (q t,u t)) < ENNReal.ofReal (1/2)) :
    capBudget d hm v R J q u a b := by
  have hv₀ := zero_lt_one.trans_le hv
  have hl : 0 < lam n v := mul_pos hv₀ (Real.rpow_pos_of_pos hv₀ _)
  have hk : 0 < v/s n v := div_pos hv₀ (Real.rpow_pos_of_pos hv₀ _)
  let L := fun t => fastCost m C E v * endWeight (v/s n v) a b t
  have hL : Continuous L := continuous_const.mul ((kernel_cont _ a).add (kernel_cont _ b))
  refine ⟨fun t => G (q t,u t) + ENNReal.ofReal (L t),?_,?_⟩
  · rw [lintegral_add_right _ hL.measurable.ennreal_ofReal]
    have h₁ := (weight_integral hab hk (fastCost_nonneg hm hC hv₀ E)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1/2)).mpr ht)
    exact (ENNReal.add_lt_add hi h₁).trans_eq (by rw [← ENNReal.ofReal_add
      (by norm_num) (by norm_num),add_halves,ENNReal.ofReal_one])
  intro t hx
  have hx' := Ioc_subset_Icc_self hx
  have h := hs t hx'
  have hm₀ := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hm i).le
  refine ⟨le_add_right ((ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left (by unfold accelerationRate; positivity) hv₀ hR)).trans
      (hg.accel _ _ _ h)),fun he => le_add_right ((ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR' two_pos.le)
          (Real.rpow_pos_of_pos hv₀ _).le)).trans (hg.crossing _ _ _ h he)),?_⟩
  intro i j _
  by_cases h' : FarFast hm D v d (q t) (u t)
  · exact le_add_left (ENNReal.ofReal_le_ofReal (fast_payment hm hv hJ hf hr hc hs hx' h'))
  have hQ := (le_separation d hm).mpr ⟨qScale_le_one n hv,hc.sep t hx'⟩
  have hQ₀ := (Real.rpow_pos_of_pos hv₀ _).trans_le hQ
  exact le_add_right ((ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left
    (by unfold spinRate; positivity) hl hJ)).trans (hg.torque _ _ _ h h'))

end SixSeven.Flight
