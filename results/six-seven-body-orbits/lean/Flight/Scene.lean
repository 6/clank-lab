import Flight.Guard
import Flight.PositiveTail

/-! # The physical motion and the comparison problem on a common clock -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter Network
open scoped Topology Classical

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}

structure Scene (d : Triple n) (hm : ∀ i, 0 < m i) where
  q : ℝ → Config (Fin n)
  u : ℝ → Config (Fin n)
  Y : ℝ → Space
  U : ℝ → Space
  V : Space
  escape : Escape (d.my hm).total Y U
  first : d.y hm (q 0) = Y 0
  second : d.y hm (u 0) = U 0
  limit : Tendsto U atTop (𝓝 V)

namespace Scene
variable (p : Scene d hm)

def net : Network d.Exterior where
  mass := nodeMass d hm
  x t := node d hm (p.q t)
  u t := corrected d hm (p.u t) (p.V - p.U t)
  z t := corrected d hm (p.q t) (p.Y 0 + t • p.V - p.Y t)
  err t := remainderF d hm (p.q t) (p.Y t)
  tail t i := arm d hm i • (p.V - p.U t)
  center := d.cm hm (p.q 0)

def r := ‖p.Y 0‖
def w := ‖p.U 0‖

lemma motion {b} (hr : Regular m p.q p.u (Icc 0 b)) : p.net.Motion b := by
  constructor
  · intro t ht i
    exact (node_deriv d hm (hr.position t ht) i).congr_deriv (by simp [net,corrected])
  · exact fun t ht => corrected_deriv d hm hr ht (p.escape.vel t ht.1) p.V
  · exact fun t ht => corrected_position d hm (hr.position t ht) (p.escape.pos t ht.1) p.V
  funext i
  simp [net,corrected]

lemma relative (t : ℝ) :
    diff p.net.u (.inr true) (.inr false) t = d.y hm (p.u t) + (p.V - p.U t) := by
  have he : arm d hm (.inr true) - arm d hm (.inr false) = 1 := by
    rw [arm,arm,PairMass.l,PairMass.r,neg_neg,sub_neg_eq_add,←add_div]
    exact div_self (d.my hm).total_pos.ne'
  simp only [diff,net,corrected]
  rw [add_sub_add_comm,←sub_smul,he,one_smul]
  rfl

lemma relative_change (t : ℝ) :
    diff p.net.u (.inr true) (.inr false) t -
      diff p.net.u (.inr true) (.inr false) 0 = d.y hm (p.u t)-p.U t := by
  rw [p.relative,p.relative,p.second]; abel

lemma near_center (h : p.r ≤ 1) (i : Node d) (hi : ¬exterior i) :
    ‖p.net.start.x i - p.net.center‖ ≤ 1 := by
  change ‖node d hm (p.q 0) i - d.cm hm (p.q 0)‖ ≤ 1
  rw [node_eq d hm _ _ hi,add_sub_cancel_left,p.first,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (arm_le d hm i)).trans h

lemma tail_at (hα : α = 1) (t : ℝ) (ht : 0 ≤ t) (i : Node d) :
    ‖p.net.tail t i‖ ≤ 4*(d.my hm).total / (p.w*p.r) := by
  obtain ⟨v,hv,h⟩ := p.escape.limit hα
  rw [tendsto_nhds_unique hv p.limit] at h
  change ‖arm d hm i • _‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  have hw := p.escape.wpos
  have hr := p.escape.rpos
  exact (mul_le_of_le_one_left (norm_nonneg _) (arm_le d hm i)).trans <| (h t ht).trans <|
    div_le_div_of_nonneg_left (by have := p.escape.mass; positivity) (mul_pos hw hr)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hw.le)

lemma exterior_tail {i : Node d} (hi : exterior i) (t : ℝ) : p.net.tail t i = 0 := by
  rcases i with i|i
  · simp [net,arm]
  exact False.elim hi

lemma tail_bound {b B : ℝ} (hb : 0 ≤ b)
    (h : Cost b (fun t => p.V - p.U t) B) (i j : Node d) :
    Cost b (diff p.net.tail i j) (2*B) := by
  have he (k : Node d) : Cost b (fun t => p.net.tail t k) B :=
    h.dominated fun t _ => by
      change ‖arm d hm k • _‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (arm_le d hm k)
  exact ((he i).sub (he j) hb).mono (by linarith)

lemma err_bound {b B E : ℝ} (hb : 0 ≤ b) (i : Node d)
    (h : Cost b (fun t => ∑ j, defect d hm (p.q t) i j) E)
    (hc : Cost b (fun t => grav (d.y hm (p.q t)) - grav (p.Y t)) B) :
    Cost b (fun t => p.net.err t i) (E + (d.my hm).total*B) := by
  have he := hc.smul (-(d.my hm).total)
  rw [abs_neg,abs_of_pos p.escape.mass] at he
  refine h.add (he.dominated (u := fun t => arm d hm i • (-(d.my hm).total •
    (grav (d.y hm (p.q t)) - grav (p.Y t)))) ?_) hb
  intro t _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (arm_le d hm i)

lemma exterior_err {b E : ℝ} {i : Node d} (hi : exterior i)
    (h : Cost b (fun t => ∑ j, defect d hm (p.q t) i j) E) :
    Cost b (fun t => p.net.err t i) E := by
  rcases i with i|i
  · simpa only [net,remainderF,arm,zero_smul,add_zero] using h
  exact False.elim hi

end Scene
end SixSeven.Flight
