import Flight.Parameters

/-! # Uniform bounds for the time delay, binary dipole and velocity remainder -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter
open scoped Classical
variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}

structure Bin (p : Scene d hm) (v z : ℝ) : Prop where
  lo : 0.40 ≤ z
  hi : z ≤ 1
  lower : Down v p.w (z-0.0001)
  upper : Up v p.w (z+0.0001)
  radius : Down v p.r (-a n-0.0001)
  small : p.r ≤ 1

namespace Fixed
variable (f : Fixed d hm)

lemma delay : ∀ᶠ v in atTop, ∀ z (p : Scene d hm), Bin p v z →
    p.delay (f.plan v z) ≤ (f.plan v z).F / (f.plan v z).Z := by
  have hp := (d.my hm).total_pos
  filter_upwards [eventual_base,up_const f.T f.time,up_const 4 (by norm_num),
    up_const (4*(d.my hm).total) (by positivity)] with v h ht hf hμ z p hb
  obtain ⟨_,_,_,_,ha,he⟩ := exponents n hb.lo
  have hr : 0 < p.r := p.escape.rpos
  have hw : 0 < p.w := p.escape.wpos
  have hR : p.r + f.T*p.w ≤ v^(2:ℝ) :=
    h.le (h.plus (show Up v p.r 0 from ⟨hr.le,hb.small.trans h.u1.2⟩)
      (h.um ht hb.upper)) (h.down _) (by rw [add_comm,←le_sub_iff_add_le,max_le_iff]; constructor <;>
        linarith only [hb.hi])
  have hl := Real.log_le_log hr (le_add_of_nonneg_right (mul_nonneg f.time hw.le))
  have hU := Real.log_le_log (hr.trans_le (le_add_of_nonneg_right (mul_nonneg f.time hw.le))) hR
  have hL := Real.log_le_log (Real.rpow_pos_of_pos h.pos _)
    (show v^(-1:ℝ) ≤ p.r from h.lower hb.radius (by linarith))
  rw [Real.log_rpow h.pos] at hL hU
  have log : Up v (Real.log (p.r + f.T*p.w) - Real.log p.r) (0.0001+0.0001) :=
    ⟨sub_nonneg.mpr hl,le_trans (by linarith only [hL,hU,h.log.1]) (h.um hf h.log).2⟩
  exact h.le (h.um (h.ud hμ (h.ds hb.lower)) log)
    (h.dd (h.down (beta n z)) (h.up 1.02) (Real.rpow_pos_of_pos h.pos _)) (by linarith only [hb.lo, (exponents n hb.lo).2.2.1])

lemma dip : ∀ᶠ v in atTop, ∀ z, Up v ((f.plan v z).dip (Fintype.card (Node d))) (-1.57) := by
  filter_upwards [eventual_base,up_const (Fintype.card (Node d) : ℝ) (by positivity),
    up_const f.M f.mp.le,up_const 2304 (by norm_num)] with v h hc hm' hD z
  exact h.upper (h.um hc (h.um (h.um hm'
    (h.um (h.um hD (h.us h.high)) (h.us (h.up (-1.99))))) (h.up 0.40))) (by norm_num)

lemma residual : ∀ᶠ v in atTop, ∀ z (p : Scene d hm), Bin p v z →
    let l := f.plan v z
    l.dip (Fintype.card (Node d)) ≤ l.O/l.Z ∧ p.residue l ≤ l.F/l.Z ∧
      p.residue l ≤ 1/l.F := by
  filter_upwards [eventual_base, f.dip,up_const (d.my hm).total (d.my hm).total_pos.le,
    up_const 20480 (by norm_num)] with v h hd hμ hc z p hb
  obtain ⟨hδ,_,hg,hu,ha,he⟩ := exponents n hb.lo
  have hR := h.plus (hd z) (h.um hμ (h.ud (h.um hc (h.up (0.001-beta n z)))
    (h.dm (h.ds hb.lower) hb.radius)))
  have hZ := h.up 1.02
  refine ⟨h.le (hd z) (h.dd (h.down (-delta n)) hZ (Real.rpow_pos_of_pos h.pos _))
    (by linarith),h.le hR (h.dd (h.down (beta n z)) hZ (Real.rpow_pos_of_pos h.pos _)) ?_,
    h.le hR (h.dd h.d1 (h.up (beta n z)) (Real.rpow_pos_of_pos h.pos _)) ?_⟩
  all_goals rw [add_comm,←le_sub_iff_add_le,max_le_iff]; constructor <;>
    linarith only [he,hg,hu,ha,hb.lo]

end Fixed
end SixSeven.Flight
