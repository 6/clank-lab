import Flight.Errors

/-! # Starting a valid comparison on every sufficiently large speed shell -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter
open scoped Classical
variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}

namespace Fixed
variable (f : Fixed d hm)

lemma growth {v z : ℝ} (p : Scene d hm) (hv : Base v)
    (hs : p.shift ≤ v^(0.50:ℝ)) :
    let l := f.plan v z
    2*(l.C+l.T*(l.C+l.L)) ≤ l.R ∧ 2*(l.C+l.L+p.shift) ≤ l.R := by
  have hl := hv.le (hv.up 0.50) hv.low (by norm_num)
  have hv' := hv.pos
  have ht := f.time
  have hc := f.speed
  dsimp only [plan,R]
  constructor
  · linarith only [hv',mul_le_mul_of_nonneg_left hl ht]
  · linarith only [hl,hs,show 0 ≤ f.T*(f.C+1)*v by positivity]

lemma work : ∀ᶠ v in atTop, ∀ z, let l := f.plan v z
    (∑ i, m i)*l.C*l.L + (∑ i, m i)^2/(2*l.sep) < l.E := by
  have hS := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hm i).le)
  filter_upwards [eventual_base,up_const (∑ i, m i) hS,up_const f.C f.speed.le,
    down_const f.E f.binding] with v h hs hc he z
  have hd : Down v 2 0 := h.d1.trans (by norm_num : (1:ℝ) ≤ 2)
  exact h.lt (h.plus (h.um (h.um hs (h.um hc h.high)) (h.up 0.50))
    (h.ud (h.us hs) (h.dm hd (h.down (-1.40))))) (h.dm he (h.ds h.low)) (by norm_num)

set_option maxHeartbeats 1000000 in
lemma valid (hα : α = 1) : ∀ᶠ v in atTop, ∀ z (p : Scene d hm), Bin p v z →
    (∀ i, ‖node d hm (p.u 0) i‖ ≤ f.C*v) →
    (∀ i, ‖node d hm (p.q 0) i‖ ≤ f.C*v) →
    d.e hm (p.q 0) (p.u 0) ≤ -(2*(f.E*v^2)) →
    p.net.start.Safe (v^(-delta n)) (v^(beta n z)) (v^(0.04:ℝ))
      (v^(0.42:ℝ)) (speedCut v) (v^(1.02:ℝ)) → Valid p (f.plan v z) := by
  have hp := (d.my hm).total_pos
  have hR := zero_lt_one.trans_le f.rp
  have ht := turn_pos
  have hP := f.pp
  filter_upwards [eventual_base,f.residual,f.delay,f.margin,f.work,
    up_const (2*(turnFactor*f.R)) (by positivity),up_const 4 (by norm_num),
    up_const 16 (by norm_num),up_const (2*f.P) (by positivity),
    up_const (m d.i*m d.j) (mul_pos (hm _) (hm _)).le, down_const f.E f.binding,
    up_const f.A f.ap.le,up_const (4*(d.my hm).total) (by positivity),
    up_const 8 (by norm_num)] with v h hres htail hmargin hwork htr hf hg hq hm' he ha hμ he' z p hb hu hx hen hsafe
  obtain ⟨hδ,hd,hb',_,hn,_⟩ := exponents n hb.lo
  have hv := h.pos
  have hshift := h.ud hμ (h.dm hb.lower hb.radius)
  have hl := h.le hshift (h.down 0.50) (by linarith only [hb.lo,hn])
  have htr' : Up v (2*(turnFactor*(f.R*v))) (0.0001+1) := by
    rw [←mul_assoc turnFactor,←mul_assoc]
    exact h.um htr h.high
  have hF := h.down (beta n z)
  have hO := h.down (-delta n)
  obtain ⟨hi,hr,hs⟩ := hres z p hb
  obtain ⟨hgr,hcap⟩ := f.growth (z := z) p h hl
  refine ⟨hα,hmargin z hb.lo,h.le (h.up _) hF (by linarith),rfl,f.total,f.mass,f.pull,hv,
    h.le htr' (h.dm h.low hF) (by linarith),h.le hf (h.dm h.low hb.radius) (by linarith),
    h.le (h.ud hg (h.dm hb.lower hb.radius)) (h.down 0.40) (by linarith only [hb.lo,hn]),
    h.le (h.ud hq hF) (h.down 0.40) (by linarith),mul_pos f.binding (by positivity),
    h.le (h.ud hm' (h.dm he (h.ds h.low))) (h.down (-1.99)) (by norm_num),
    h.le (h.um (h.um h.two h.high) (h.up (-1.99))) h.d1 (by norm_num),
    h.lt (h.um h.two (h.um ha (h.ud h.u1 hF))) (h.down (0.001-beta n z)) (by linarith),
    h.le (h.um hf (h.up (0.001-beta n z))) hb.lower (by linarith only [hb.lo,hb']),
    hi,hr,hs,htail z p hb,hb.small,hu,hx,hen,?_,hgr,hcap,Real.rpow_pos_of_pos hv _,
    h.le (h.um (h.um h.two (h.up (-1.40))) htr') hO (by linarith),
    h.le (h.um he' (h.up (-1.40))) hb.radius (by linarith),
    h.le (h.up (-1.99)) (h.down (-1.40)) (by norm_num),hwork z,hsafe⟩
  apply h.le (h.plus (h.um ha (h.ud h.u1 hO)) (h.um h.two hshift)) (h.down 0.50)
  rw [add_comm,←le_sub_iff_add_le,max_le_iff]
  constructor <;> linarith only [hδ,hb.lo,hn]

end Fixed
end SixSeven.Flight
