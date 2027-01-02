import Flight.Plan

/-! # Paying for the force errors on a provisional prefix -/

noncomputable section
namespace SixSeven.Flight.Prefix
open NBody Set Network
open scoped Classical

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}
  {p : Scene d hm} {a : Plan} {b : ℝ} {i j : Node d} (h : Prefix p a b)
include h

lemma track_cost :
    (∀ t ∈ Icc 0 b, (p.r+t*p.w)/4 ≤ ‖d.y hm (p.q t)‖) ∧
    Cost b (fun t => NBody.grav (d.y hm (p.q t))) (16/(p.w*p.r)) ∧
    Cost b (fun t => NBody.grav (d.y hm (p.q t)) - NBody.grav (p.Y t)) (20480*a.B/(p.w^2*p.r)) :=
  p.escape.tracking h.alpha h.track.le h.absorb h.time.1 p.first
    (fun _ ht => y_deriv d hm h.regular ht) fun t ht => (h.bounds t ht).2.1

lemma binary_size {t} (ht : t ∈ Icc 0 b) : ‖d.x (p.q t)‖ ≤ a.X := by
  have he := (h.bounds t ht).1
  have hh := hard_pair d hm h.alpha (h.regular.free t ht) zero_lt_one h.binding
    (by simpa using he)
  simpa using hh.1.trans (by simpa using h.size : m d.i*m d.j/(a.E*1^2) ≤ a.X)

lemma center_cost (i : Node d) (hi : i ≠ .inr false) :
    (∀ t ∈ Icc 0 b, 1 ≤ a.G*‖node d hm (p.q t) i - d.g hm (p.q t)‖) ∧
    Cost b (fun t => NBody.grav (node d hm (p.q t) i - d.g hm (p.q t))) a.N := by
  rcases i with i|(_|_)
  · have hl : link (Sum.inl i) (.inr false) := ⟨by simp,.inl trivial⟩
    have hj := h.safe.target _ _ hl (fun e => e.2)
    refine ⟨fun t ht => ?_,(h.grav hl).mono ((div_le_div_of_nonneg_left
      (by have := h.price; positivity) h.margin.target hj.le).trans h.other)⟩
    have hf := ((h.bounds t ht).2.2 _ _ hl).floor
    apply le_of_mul_le_mul_left _ h.margin.target
    change _ ≤ a.F*(a.G*‖diff p.net.x (.inl i) (.inr false) t‖)
    nlinarith only [hj,hf,mul_le_mul_of_nonneg_right h.edge
      (norm_nonneg (diff p.net.x (.inl i) (.inr false) t))]
  · exact False.elim (hi rfl)
  refine ⟨fun t ht => ?_,h.track_cost.2.1.mono h.force⟩
  change _ ≤ a.G * ‖d.y hm (p.q t)‖
  have hw : 0 ≤ t*p.w := mul_nonneg ht.1 p.escape.wpos.le
  nlinarith only [h.inner,mul_le_mul_of_nonneg_left (h.track_cost.1 t ht) h.inverse.le,
    mul_nonneg h.inverse.le hw]

lemma finite_size (i : Node d) :
    Cost b (fun t => ∑ j, defect d hm (p.q t) i j) (a.dip (Fintype.card (Node d))) :=
  defect_cost d hm h.alpha h.time.1
    ((div_pos (by norm_num) (mul_pos p.escape.wpos p.escape.rpos)).le.trans h.force)
    h.inverse h.width.le h.small (fun _ => h.binary_size) (fun i hi => (h.center_cost i hi).1)
    (fun i hi => (h.center_cost i hi).2) h.total i

lemma error (i : Node d) : Cost b (fun t => p.net.err t i) (p.residue a) :=
  p.err_bound h.time.1 i (h.finite_size i) h.track_cost.2.2

lemma local_error (hl : link i j) :
    Cost b (fun t => p.net.err t i) (p.net.start.J i j/a.Z) := by
  by_cases hi : exterior i
  · exact (p.exterior_err hi (h.finite_size i)).mono
      (h.dipole.trans (div_le_div_of_nonneg_right (h.minimum hl).le h.margin.product.le))
  exact (h.error i).mono (h.residual.trans (div_le_div_of_nonneg_right
    (h.safe.target i j hl (fun e => hi e.1)).le h.margin.product.le))

lemma delay (hl : link i j) :
    Cost b (diff p.net.tail i j) (2*(p.net.start.J i j/a.Z)) := by
  by_cases he : ordinaryEdge i j
  · unfold diff; simp only [p.exterior_tail he.1,p.exterior_tail he.2,sub_self]
    exact Cost.zero b (by have := h.pos hl;have := h.margin.product;positivity)
  apply p.tail_bound h.time.1
  refine (p.escape.tail_cost h.alpha p.limit h.time.1).mono (le_trans ?_
    (h.tail.trans (div_le_div_of_nonneg_right (h.safe.target _ _ hl he).le h.margin.product.le)))
  have hw := p.escape.wpos
  have hr := p.escape.rpos
  have hb := h.time.1
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (Real.log_le_log (by positivity) (add_le_add_right
      (mul_le_mul_of_nonneg_right h.time.2 hw.le) _)) le_rfl) (by have := p.escape.mass; positivity)

lemma velocity (i : Node d) {R} (hR : 0 < R) (hh : R ≤ a.F)
    (hu : ∀ j, link i j → R < p.net.start.J i j) :
    ‖p.net.u b i - p.net.u 0 i‖ ≤ a.A*(1/R) := by
  have he := (h.error i).mono (h.budget.trans (one_div_le_one_div_of_le hR hh))
  rw [←h.count]
  exact (h.pulls.all h.time.1 h.margin.pos (by positivity)
    (fun j hj => one_div_le_one_div_of_le hR (hu j hj).le) he).change
    (g := fun t => p.net.u t i) h.time.1 fun t ht => (p.motion h.regular).velocity t ht i

lemma improves_track : ‖d.y hm (p.u b)-p.U b‖ < a.B := by
  have hc (k : Bool) := h.velocity (.inr k) h.margin.target le_rfl
    (fun j hj => h.safe.target _ _ hj fun e => e.1)
  rw [←p.relative_change]
  exact (sub_change (hc true) (hc false)).trans_lt h.tracking

end SixSeven.Flight.Prefix
