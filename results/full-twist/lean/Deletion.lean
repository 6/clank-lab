/- Extending an identity of pairings from generators, then deleting a vertex. -/
import Kernels

namespace Spokes
noncomputable section

theorem extend_pair (L R A B : EndF) (φ : F → F)
    (left : ∀ t u, φ (t * A u) = φ t * L u)
    (right : ∀ t v, φ (B v * t) = R v * φ t)
    (base : ∀ i j f, E (L (X i)) (R (X j)) f = E (A (X i)) (B (X j)) (fun z => f (φ z)))
    (u v : F) (f : Test) : E (L u) (R v) f = E (A u) (B v) (fun z => f (φ z)) := by
  induction u using FreeGroup.induction_on generalizing f with
  | one => simp
  | of i =>
    induction v using FreeGroup.induction_on generalizing f with
    | one => simp
    | of j => exact base i j f
    | inv_of j ih =>
      simp only [map_inv, E_inv', ih]
      simp only [← map_inv, right]
    | mul x y hx hy => simp only [map_mul, E_mul', hx, hy, right]
  | inv_of i ih =>
    simp only [map_inv, E_inv, ih]
    simp only [← map_inv, left]
  | mul x y hx hy => simp only [map_mul, E_mul, hx, hy, left]

@[simp] theorem H_del (k : ℕ) (v : F) : H k (del k v) = H k v := by
  suffices h : (H k).comp (del k) = H k from DFunLike.congr_fun h v
  apply FreeGroup.ext_hom
  intro i
  change H k (del k (X i)) = H k (X i)
  rw [del_X]
  split <;> simp [*, H_X]

theorem H_J (k : ℕ) (u : F) : H k u * (X k)⁻¹ = (X k)⁻¹ * J k u := by
  induction u using FreeGroup.induction_on with
  | one => simp
  | of i =>
    change H k (X i) * _ = _ * J k (X i)
    rcases lt_trichotomy i k with h|h|h
    · simp [H_X, J_X, h, h.ne, not_lt_of_ge h.le, ← mul_assoc]
    · simp [h, H_X, J_X]
    · simp [H_X, J_X, h, h.ne', not_lt_of_ge h.le, mul_assoc]
  | inv_of i ih =>
    rw [map_inv, map_inv]
    apply (mul_left_cancel (a := H k (X i)))
    rw [← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc, ih]
    simp [mul_assoc]
  | mul a b ha hb =>
    rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

private theorem below (k i j : ℕ) (hi : i < k) (hj : j < k) (f : Test) :
    E (J k (X i)) (H k (X j)) f =
      E (del k (X i)) (del k (X j)) (fun t => f (H k t * (X k)⁻¹)) := by
  simp only [J_X, H_X, del_X, ite_eq_right hi.ne, ite_eq_right hj.ne,
    ite_eq_left hi, ite_eq_right (not_lt_of_ge hj.le), E_mul, E_inv, E_XX, entry,
    ite_eq_right hj.ne', map_mul, map_one, ite_eq_right (not_lt_of_ge hi.le), mul_assoc, one_mul]
  split_ifs <;> simp_all

private theorem above (k i j : ℕ) (hi : k < i) (hj : k < j) (f : Test) :
    E (J k (X i)) (H k (X j)) f =
      E (del k (X i)) (del k (X j)) (fun t => f (H k t * (X k)⁻¹)) := by
  simp only [J_X, H_X, del_X, ite_eq_right hi.ne', ite_eq_right hj.ne',
    ite_eq_right (not_lt_of_ge hi.le), ite_eq_left hj, E_mul', E_inv', E_XX, entry,
    map_mul, map_one, ite_eq_left hi, mul_assoc, mul_one, one_mul, mul_inv_cancel,
    mul_inv_cancel_left]
  split_ifs <;> simp_all

theorem delete_pair (k : ℕ) (u v : F) (f : Test) :
    E (J k u) (H k v) f = E (del k u) (del k v) (fun t => f (H k t * (X k)⁻¹)) := by
  apply extend_pair (J k) (H k) (del k) (del k) (fun t => H k t * (X k)⁻¹)
  · intro t a
    rw [map_mul, H_del, mul_assoc, H_J, mul_assoc]
  · intro t a
    simp only [map_mul, H_del, mul_assoc]
  intro i j g
  by_cases hi : i = k
  · simp [hi, J_X, del_X]
  by_cases hj : j = k
  · simp [hj, H_X, del_X]
  rcases lt_or_gt_of_ne hi with a|a <;> rcases lt_or_gt_of_ne hj with b|b
  · exact below k i j a b g
  · have ij := a.trans b
    simp [J_X, H_X, del_X, hi, hj, a, b, ij, not_lt_of_ge a.le, ij.ne, b.ne,
      E_mul, E_inv, E_mul', E_inv', E_XX, entry, mul_assoc]
    abel
  · simp [J_X, H_X, del_X, hi, hj, (b.trans a).ne', not_lt_of_ge a.le,
      not_lt_of_ge b.le, not_lt_of_ge (b.trans a).le, E_XX, entry]
  · exact above k i j a b g

theorem Z_delete {u v : F} {k : ℕ} (hu : Z u (X k)) (hv : Z (X k) v)
    (h : Z (del k u) (del k v)) : Z u v := by
  intro f
  exact ((congrArg₂ (fun a b => E a b f) ((Z_J k u).mp hu) ((Z_H k v).mp hv)).trans
    (delete_pair k u v f)).trans (h _)

#print axioms Z_delete
end
end Spokes
