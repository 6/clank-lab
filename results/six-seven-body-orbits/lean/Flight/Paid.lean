import Flight.PaymentState
import Flight.Momentum
import Flight.ContactBounds
import Flight.Selection
import Flight.TailNull
import Flight.Excursion

/-! # State bounds on truncated visits

Before contact one can use ordinary estimates at each point. After contact
we go all the way back to the entry for the high momentum test, relabelling
the entire corridor with a pair closest at the test point. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped ENNReal

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {H C F R D K L T v l t x : ℝ} {d : Triple n} {z : FullPhase (Fin n)}
    {q u : ℝ → Config (Fin n)} {G : FullPhase (Fin n) → ℝ≥0∞}

def OrdinaryCaps (H R v : ℝ) : Prop :=
  ∀ (q u : Config (Fin n)) (d : Triple n),
    Ordinary hm v q u → ConservedBounds m H q u → Function.Injective q →
    d.S hm q ≤ 2*s n v → d.Qge hm q (qScale n v) →
    d.OuterBound hm q (R*v) ∧ d.OuterBound hm u (R*v) ∧
    (∀ w : Triple n, d.Same w → w.Closest q → ‖w.p hm u‖ ≤ R*v) ∧
    (d.S hm q = h n v → ∀ i j, |d.spin hm q u i j| ≤ R * lam n v)

structure Paid (H C F R D K L T v : ℝ) (z : FullPhase (Fin n))
    (q u : ℝ → Config (Fin n)) (G : FullPhase (Fin n) → ℝ≥0∞) : Prop where
  large : 1 ≤ v
  base : 1 ≤ R
  middle : 2*R ≤ F
  room : (1+T)*(2*R) ≤ F
  upper : 16*F ≤ C
  time : L ≤ T
  ending : ¬ Reaches m z L
  start : (q 0,u 0) = z
  reg : Regular m q u (Ico 0 L)
  conserv : ∀ t ∈ Ico 0 L, ConservedBounds m H (q t) (u t)
  caps : OrdinaryCaps hm H R v
  mom : MomentumCap hm F H T v z
  pay : Payments hm H C D K v G
  cost : ∀ t ∈ Ico 0 L, (∫⁻ x in Icc 0 t, G (q x,u x)) < ENNReal.ofReal (1/2)

variable {hm}
namespace Paid

variable (p : Paid hm H C F R D K L T v z q u G)
include p

lemma regular (hl : 0 ≤ l) (ht : t < L) : Regular m q u (Icc l t) :=
  p.reg.mono fun _ hy => ⟨hl.trans hy.1,hy.2.trans_lt ht⟩

lemma price (hl : 0 ≤ l) (hlt : l ≤ t) (ht : t < L) :
    (∫⁻ x in Ioc l t, G (q x,u x)) < ENNReal.ofReal (1/2) :=
  (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hl))).trans_lt
    (p.cost t ⟨hl.trans hlt,ht⟩)

lemma state (hx : x ∈ Ico 0 L) (hs : d.S hm (q x) ≤ 2*s n v)
    (he : d.Qge hm (q x) (qScale n v)) (hq : d.OuterBound hm (q x) (F*v))
    (hu : d.OuterBound hm (u x) (2*(R*v)))
    (hj : ∀ i j, |d.spin hm (q x) (u x) i j| ≤ 2*(R*lam n v))
    (hp : h n v ≤ d.S hm (q x) → ∀ w, d.Same w → w.Closest (q x) → ‖w.p hm (u x)‖ ≤ C*v) :
    VisitState hm H C v d (q x) (u x) := by
  have hv := zero_lt_one.trans_le p.large
  have hL : 0 < lam n v := mul_pos hv (Real.rpow_pos_of_pos hv _)
  have hf : F ≤ C := by linarith only [p.middle,p.base,p.upper]
  refine ⟨p.conserv x hx,p.reg.free x hx,hs,he,(outer_iff d hm).mpr fun i =>
    ((outer_iff d hm).mp hq i).trans (by gcongr),(outer_iff d hm).mpr fun i =>
      ((outer_iff d hm).mp hu i).trans ?_,fun i j => (hj i j).trans ?_,hp⟩
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (p.middle.trans hf) hv.le
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (p.middle.trans hf) hL.le

lemma before (hl : 0 ≤ l) (ht : t < L) (hi : Incoming hm v q u d l t)
    (hxl : l ≤ x) (hc : WithinCaps d hm v (2*(R*v)) (2*(R*lam n v)) q u (Icc x t)) :
    ∀ y ∈ Icc x t, VisitState hm H C v d (q y) (u y) := by
  intro y hy
  have hy' : y ∈ Ico 0 L := ⟨hl.trans (hxl.trans hy.1),hy.2.trans_lt ht⟩
  have h := p.caps _ _ d (hi.ordinary y ⟨hxl.trans hy.1,hy.2⟩) (p.conserv y hy')
    (p.reg.free y hy') (hc.radius y hy) (hc.sep y hy)
  have hv := zero_lt_one.trans_le p.large
  refine p.state hy' (hc.radius y hy) (hc.sep y hy) ((outer_iff d hm).mpr fun i =>
    ((outer_iff d hm).mp h.1 i).trans ?_) (hc.speed y hy) (hc.spin y hy)
    (fun _ w hw he => (h.2.2.1 w hw he).trans ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith only [p.base,p.middle]) hv.le
  exact mul_le_mul_of_nonneg_right (by linarith only [p.base,p.middle,p.upper]) hv.le

lemma from_entry (hl : 0 ≤ l) (hx : x < L) (hi : Incoming hm v q u d l t)
    (hc : WithinCaps d hm v (2*(R*v)) (2*(R*lam n v)) q u (Icc l x)) :
    ∀ y ∈ Icc l x, VisitState hm H C v d (q y) (u y) := by
  intro y hy
  have hl' := left_mem_Icc.mpr (hy.1.trans hy.2)
  have hl₀ : l ∈ Ico 0 L := ⟨hl,(hy.1.trans hy.2).trans_lt hx⟩
  have h := p.caps _ _ d (hi.ordinary l (left_mem_Icc.mpr hi.lt.le)) (p.conserv l hl₀)
    (p.reg.free l hl₀) (hc.radius l hl') (hc.sep l hl')
  have hv := zero_lt_one.trans_le p.large
  have hR := zero_lt_one.trans_le p.base
  have hF : R*v ≤ F*v := mul_le_mul_of_nonneg_right (by linarith only [p.middle,hR]) hv.le
  have hpos (a) (ha : a ∈ Icc l x) : d.OuterBound hm (q a) (F*v) := by
    rw [outer_iff]
    intro i
    have hd := outer_displacement d hm ha.1 (p.regular hl (ha.2.trans_lt hx))
      (fun s hs => hc.speed s (Icc_subset_Icc_right ha.2 hs)) i
    have hd' := hd.trans (mul_le_mul_of_nonneg_right
      (show a-l ≤ T by linarith only [ha.2,hx,p.time,hl]) (by positivity))
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hd' ((outer_iff d hm).mp h.1 i)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right p.room hv.le,mul_pos hR hv]))
  refine p.state ⟨hl.trans hy.1,hy.2.trans_lt hx⟩ (hc.radius y hy) (hc.sep y hy) (hpos y hy)
    (hc.speed y hy) (hc.spin y hy) ?_
  intro hh w hw he
  have hcorr : Corridor hm F v w q u l y := by
    have hs : Icc l y ⊆ Icc l x := Icc_subset_Icc_right hy.2
    refine ⟨fun a ha => ?_,fun a ha => hw.separated hm (hc.sep a (hs ha)),fun a ha =>
      same_outer hm hw ((outer_iff d hm).mpr fun i => ((outer_iff d hm).mp
        (hc.speed a (hs ha)) i).trans ?_),fun a ha => same_outer hm hw (hpos a (hs ha)),
      fun hcl => (h.2.2.1 w hw hcl).trans hF⟩
    · rw [← hw.S_eq hm]; exact hc.radius a (hs ha)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right p.middle hv.le
  rw [hw.S_eq hm] at hh
  exact (p.mom L p.time p.ending q u p.start p.reg (fun a ha => (p.conserv a ha).energy)
    w l y hl hy.1 (hy.2.trans_lt hx) hcorr hh he).trans (mul_le_mul_of_nonneg_right p.upper hv.le)

end Paid
end SixSeven.Flight
