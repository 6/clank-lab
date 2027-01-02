import Flight.RateTests
import Flight.AngularVisit
import Flight.VisitReduction

/-! # Assembling the visit majorant from isolation and the four rates -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped Topology ENNReal

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T H C D K : ℝ}

def IsolationLaw (H K : ℝ) : Prop :=
  ∃ G : ℝ → FullPhase (Fin n) → ℝ≥0∞, SmallRate G ∧
    ∀ᶠ v in atTop, ∀ d x y, Ordinary hm v x y → ConservedBounds m H x y →
      Function.Injective x → nearContact d hm v x → ENNReal.ofReal (K*v^3) ≤ G v (x,y)

theorem visit_majorant (hα : α = 1) (hl : Low n Setting.d)
    (hH : 1 ≤ H) (hc : 1 ≤ C) (hi : IsolationLaw hm H K) : VisitMajorant hm H C D K T := by
  classical
  let : Fintype (Triple n) := Fintype.ofFinite _
  obtain ⟨F,hF,hiso⟩ := hi
  obtain ⟨L,hL⟩ := Charge.large_exists m C
  let R := fun d : Triple n => Charge.total d hm H C D L
  have hR : ∀ d, SmallRate (R d) := fun d => small_sum
    (Charge.small_payment d hm hl (angular_visit d hm hα hl hH hc)
      (Charge.allowance_one d hm C D) hL.pos)
  let G := fun v z => F v z + ∑ d, R d v z
  obtain ⟨A,ha,hg⟩ : SmallRate G := hF.add (small_sum hR)
  refine ⟨G,Charge.flat n L,fun v => A*v^(-0.02:ℝ)*T,Charge.flat_limit n L,?_,?_⟩
  · simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.02)).const_mul A).mul_const T
  filter_upwards [hg,hiso,eventually_ge_atTop 1] with v hg hi hv
  have hv₀ := zero_lt_one.trans_le hv
  refine ⟨Charge.flat_nonneg n hL.pos hv₀,hg.1,?_,?_⟩
  · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A*v^(-0.02:ℝ))]
    exact mul_le_mul_left hg.2 _
  let W := fun z => G v z + ENNReal.ofReal (Charge.flat n L v)
  have pay : ∀ d x y, VisitState hm H C v d x y →
      ENNReal.ofReal (accelerationRate m (separation d hm x)/v) ≤ W (x,y) ∧
      ENNReal.ofReal (variationCost m C v (separation d hm x)) ≤ W (x,y) ∧
      (separation d hm x ≤ 2*qScale n v → ENNReal.ofReal (2*(C*v)/qScale n v) ≤ W (x,y)) ∧
      (¬ FarFast hm D v d x y →
        ENNReal.ofReal (spinRate m (d.S hm x) (separation d hm x)/lam n v) ≤ W (x,y)) := by
    intro d x y hs
    obtain ⟨w,he,hc⟩ := d.closest_exists x
    have hS := he.S_eq hm x
    obtain ⟨ha,hb,hc',hd⟩ := Charge.rate_tests (D := D) w hm hv hL
      (zone_of_visit d hm hs he hc) (same_separation d hm he x)
      (fun hh => hs.momentum (hh.trans hS.ge) w he hc)
    have hw : R w v (x,y) + ENNReal.ofReal (Charge.flat n L v) ≤ W (x,y) :=
      add_le_add_left (le_trans (Finset.single_le_sum (f := fun i => R i v (x,y))
        (fun _ _ => zero_le) (Finset.mem_univ w)) (le_add_self)) _
    refine ⟨ha.trans hw,hb.trans hw,fun h => (hc' h).trans hw,fun hn => ?_⟩
    rw [hS]
    apply le_trans (hd _) hw
    intro hh
    by_contra! hf
    exact hn ⟨hh.trans hS.ge,w,he,hc,hS.symm ▸ hf.1,hf.2.le⟩
  exact ⟨fun d x y ho hb hf hn => (hi d x y ho hb hf hn).trans
      (le_self_add.trans le_self_add),
    fun d x y hs => (pay d x y hs).1,fun d x y hs => (pay d x y hs).2.1,
    fun d x y hs hq => (pay d x y hs).2.2.1 hq.2,fun d x y hs => (pay d x y hs).2.2.2⟩

theorem visits_of_isolation (hα : α = 1) (hl : Low n Setting.d) (hM : 0 < M) (hT : 0 ≤ T)
    (hd : ∀ c C : ℝ, 0 < c → 0 < C → DepartureEstimate hm M T c C)
    (hi : ∀ H K : ℝ, 1 ≤ H → 0 < K → IsolationLaw hm H K) :
    VisitsEstimate hm M T :=
  visits_of_majorants hm hα (by unfold Low at hl; omega) hM hT hd fun H C _ K hH hC _ hK =>
    visit_majorant hm hα hl hH hC (hi H K hH hK)

end SixSeven.Flight
