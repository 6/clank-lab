import Flight.Expenses

/-! # Recovering the raw velocities and closing the graph bounds -/

noncomputable section
namespace SixSeven.Flight.Prefix
open NBody Set Network
open scoped Classical

variable [Setting] {n : ℕ} {m : Fin n → ℝ} {d : Triple n} {hm : ∀ i, 0 < m i}
  {p : Scene d hm} {a : Plan} {b : ℝ} (h : Prefix p a b)
include h

lemma raw_change (i : Node d) :
    ‖node d hm (p.u b) i - node d hm (p.u 0) i‖ ≤ a.L := by
  have hu := h.velocity i h.margin.ordinary h.order fun j hj => h.minimum hj
  have he : node d hm (p.u b) i - node d hm (p.u 0) i =
      p.net.u b i - p.net.u 0 i - (p.net.tail b i - p.net.tail 0 i) := by
    simp only [Scene.net,corrected]; abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add hu ((norm_sub_le _ _).trans
    (add_le_add (p.tail_at h.alpha b h.time.1 i) (p.tail_at h.alpha 0 le_rfl i)))).trans ?_)
  change a.A * (1/a.O) + (p.shift + p.shift) ≤ _
  linarith only [h.change]

lemma raw_cap (i : Node d) : ‖node d hm (p.u b) i‖ ≤ a.C+a.L := by
  linarith only [h.raw_change i,h.speed i,norm_sub_norm_le
    (node d hm (p.u b) i) (node d hm (p.u 0) i)]

lemma pos_cap (i : Node d) : ‖p.net.x b i‖ ≤ a.C+a.T*(a.C+a.L) := by
  have hd := change_le_const h.time.1 (C := a.C+a.L) (f := fun t => node d hm (p.q t) i)
    (fun t ht => ⟨_,node_deriv d hm (h.regular.position t ht) i,(h.restrict ht).raw_cap i⟩)
  change ‖node d hm (p.q b) i‖ ≤ _
  linarith only [h.position i,hd,norm_sub_norm_le (node d hm (p.q b) i) (node d hm (p.q 0) i),
    mul_le_mul_of_nonneg_right h.time.2 (add_nonneg h.toValid.velocity h.raw.le)]

lemma vel_cap (i : Node d) : ‖p.net.u b i‖ ≤ a.C+a.L+p.shift :=
  (norm_add_le _ _).trans (add_le_add (h.raw_cap i) (p.tail_at h.alpha b h.time.1 i))

lemma control :
    p.net.Control b a.K a.O a.F a.H a.D a.W a.Z a.A a.R := by
  refine ⟨p.motion h.regular,h.safe,p.near_center h.init,h.count,fun _ ht => (h.restrict ht).pulls,
    fun _ ht _ _ hl => (h.restrict ht).delay hl,fun t _ _ hi => p.exterior_tail hi t,
    fun _ ht _ _ hl => (h.restrict ht).local_error hl,
    fun _ ht i => ((h.restrict ht).error i).mono h.budget,?_⟩
  intro t ht i j _
  have e := h.restrict ht
  exact ⟨(norm_sub_le _ _).trans ((add_le_add (e.pos_cap i) (e.pos_cap j)).trans
      (by linarith only [h.growth])),
    (norm_sub_le _ _).trans ((add_le_add (e.vel_cap i) (e.vel_cap j)).trans
      (by linarith only [h.cap]))⟩

lemma improved_edge (i j : Node d) (hl : link i j) :
    EdgeBudget (diff p.net.x i j) b (p.net.start.J i j) (turnFactor*a.R) a.P :=
  h.control.improve h.margin hl h.time

end SixSeven.Flight.Prefix
