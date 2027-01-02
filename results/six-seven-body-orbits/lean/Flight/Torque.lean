import Flight.Spin
import Flight.Geometry
import Flight.Stability

/-! # Tidal torque

The inner force has zero torque on the centered triple. For the remaining
field use a first difference, then sum against the centered inertia. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped Classical

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Config (Fin n)} {Q : ℝ}

def innerMass (m : Fin n → ℝ) (i : Fin n) := if d.Outside i then 0 else m i
def outerMass (m : Fin n → ℝ) (i : Fin n) := if d.Outside i then m i else 0

omit hm in
lemma split_force (m : Fin n → ℝ) (q : Config (Fin n)) (i : Fin n) :
    force m q i = force (innerMass d m) q i + force (outerMass d m) q i := by
  unfold force field
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold innerMass outerMass
  split <;> simp

lemma spin_add (x u w : Config (Fin n)) (i j : Fin Setting.d) :
    d.spin hm x (fun k => u k + w k) i j = d.spin hm x u i j + d.spin hm x w i j := by
  simp only [spin_centered,minor,PiLp.add_apply]
  ring

lemma torque_cancel (x : Config (Fin n)) (i j : Fin Setting.d) :
    d.spin hm x (force (innerMass d m) x) i j = 0 := by
  have h := internal_torque (innerMass d m) (fun k => x k - d.cm hm x)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have he : force (innerMass d m) (fun k => x k - d.cm hm x) = force (innerMass d m) x := by
    funext k; simp only [force,field,sub_sub_sub_cancel_right]
  rw [he,totalSpin,d.sum_inside _ (by intro k hk; simp [innerMass,hk])] at h
  rw [spin_centered]
  simp only [minor_wedge]
  simpa [innerMass,Triple.Outside] using h

lemma outer_distance (hs : d.Qge hm q Q) {i : Fin n}
    (hi : ‖q i - d.cm hm q‖ ≤ Q/2) {j : Fin n} (hj : d.Outside j) :
    Q/2 ≤ ‖q j-q i‖ := by
  linarith [hs.1 j hj,norm_sub_le_norm_sub_add_norm_sub (q j) (q i) (d.cm hm q)]

lemma tidal_field (hα : α = 1) (hp : 0 < Q) (hs : d.Qge hm q Q) {i : Fin n}
    (hi : ‖q i - d.cm hm q‖ ≤ Q/2) :
    ‖force (outerMass d m) q i - field (outerMass d m) q (d.cm hm q)‖ ≤
      (∑ j, m j) * (320/(Q/2)^3 * ‖q i-d.cm hm q‖) := by
  unfold force field
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,outerMass]
  split
  next hj =>
    rw [abs_of_pos (hm j)]
    have h := grav_diff hα (half_pos hp) (outer_distance d hm hs hi hj)
      ((half_le_self hp.le).trans (hs.1 j hj))
    rw [sub_sub_sub_cancel_left,norm_sub_rev (d.cm hm q)] at h
    exact mul_le_mul_of_nonneg_left h (hm j).le
  rw [abs_zero,zero_mul]
  exact mul_nonneg (hm j).le (by positivity)

theorem torque_bound (hα : α = 1) (hp : 0 < Q) (hs : d.Qge hm q Q)
    (hx : ∀ i, ¬d.Outside i → ‖q i-d.cm hm q‖ ≤ Q/2) (i j : Fin Setting.d) :
    |d.spin hm q (force m q) i j| ≤ 5120 * (∑ k, m k) * (d.S hm q)^2 / Q^3 := by
  let a := field (outerMass d m) q (d.cm hm q)
  let f := fun k => force (outerMass d m) q k - a
  have he : force m q = fun k => force (innerMass d m) q k + force (outerMass d m) q k :=
    funext (split_force d m q)
  rw [he,spin_add,torque_cancel,zero_add,← spin_shift i j d hm q _ a,spin_centered]
  have hb (k) (hk : ¬ d.Outside k) :
      |m k * minor (q k-d.cm hm q) (f k) i j| ≤
        5120*(∑ l, m l)*(m k * ‖q k-d.cm hm q‖^2) / Q^3 := by
    rw [abs_mul,abs_of_pos (hm k)]
    refine (mul_le_mul_of_nonneg_left ((minor_bound _ _ i j).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (tidal_field d hm hα hp hs (hx k hk)) (norm_nonneg _)) two_pos.le)) (hm k).le).trans_eq ?_
    field_simp
    ring
  rw [d.S_sq hm,← centered_inertia]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (hb d.i (by simp [Triple.Outside])) (hb d.j (by simp [Triple.Outside]))))
    (hb d.k (by simp [Triple.Outside]))).trans_eq ?_)
  ring

end SixSeven.Flight
