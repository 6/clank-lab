/-
The two kernels of E. Testing with a coset indicator makes each sum
telescope. This replaces the reduced path argument in the hand proof.
-/
import Fox

namespace Spokes
noncomputable section

def del (k : ℕ) : EndF := FreeGroup.lift fun i => if i = k then 1 else X i
def H (k : ℕ) : EndF := FreeGroup.lift fun i =>
  if i = k then 1 else if k < i then (X k)⁻¹ * X i * X k else X i
def J (k : ℕ) : EndF := FreeGroup.lift fun i =>
  if i = k then 1 else if i < k then X k * X i * (X k)⁻¹ else X i

theorem del_X (k i : ℕ) : del k (X i) = if i = k then 1 else X i := FreeGroup.lift_apply_of
theorem H_X (k i : ℕ) : H k (X i) =
    if i = k then 1 else if k < i then (X k)⁻¹ * X i * X k else X i := FreeGroup.lift_apply_of
theorem J_X (k i : ℕ) : J k (X i) =
    if i = k then 1 else if i < k then X k * X i * (X k)⁻¹ else X i := FreeGroup.lift_apply_of

@[simp] theorem H_H (k : ℕ) (v : F) : H k (H k v) = H k v := by
  suffices h : (H k).comp (H k) = H k from DFunLike.congr_fun h v
  apply FreeGroup.ext_hom
  intro i
  change H k (H k (X i)) = H k (X i)
  rw [H_X]
  split_ifs <;> simp [H_X, *]

@[simp] theorem J_J (k : ℕ) (v : F) : J k (J k v) = J k v := by
  suffices h : (J k).comp (J k) = J k from DFunLike.congr_fun h v
  apply FreeGroup.ext_hom
  intro i
  change J k (J k (X i)) = J k (X i)
  rw [J_X]
  split_ifs <;> simp [J_X, *]

theorem E_H (k : ℕ) (v : F) : Z (X k) (H k v) := by
  unfold Z
  induction v using FreeGroup.induction_on with
  | one => simp
  | of i =>
    intro f
    change E (X k) (H k (X i)) f = 0
    rcases lt_trichotomy i k with h|h|h
    · simp [H_X, h.ne, not_lt_of_ge h.le, E_XX, entry, h.ne']
    · simp [h, H_X]
    · simp [H_X, h.ne', h.ne, h, E_mul', E_inv', E_XX, entry, ← mul_assoc]
      abel
  | inv_of i ih => simp only [map_inv, E_inv', ih, neg_zero, implies_true]
  | mul a b ha hb => simp only [map_mul, E_mul', ha, hb, zero_add, implies_true]

theorem E_J (k : ℕ) (v : F) : Z (J k v) (X k) := by
  unfold Z
  induction v using FreeGroup.induction_on with
  | one => simp
  | of i =>
    intro f
    change E (J k (X i)) (X k) f = 0
    rcases lt_trichotomy i k with h|h|h
    · simp [J_X, h.ne, h, E_mul, E_inv, E_XX, entry, mul_assoc]
      abel
    · simp [h, J_X]
    · simp [J_X, h.ne', not_lt_of_ge h.le, E_XX, entry]
  | inv_of i ih => simp only [map_inv, E_inv, ih, neg_zero, implies_true]
  | mul a b ha hb => simp only [map_mul, E_mul, ha, hb, zero_add, implies_true]

theorem test_H (k : ℕ) (v : F) (f : Test) (hf : ∀ a t, f (a * H k t) = f a) :
    E (X k) v f = f 1 - f v := by
  induction v using FreeGroup.induction_on generalizing f with
  | one => simp
  | of i =>
    change E (X k) (X i) f = _
    rcases lt_trichotomy i k with h|h|h
    · have h' := hf 1 (X i)
      simp [H_X, h.ne, not_lt_of_ge h.le] at h'
      simp [E_XX, entry, h.ne', not_lt_of_ge h.le, ← show X i = FreeGroup.of i from rfl, h']
    · simp [E_XX, h, entry, X]
    · have h' := hf (X k) (X i)
      simp [H_X, h.ne', h, ← mul_assoc] at h'
      simp [E_XX, entry, h.ne, h, h', ← show X i = FreeGroup.of i from rfl]
      abel
  | inv_of i ih =>
    rw [E_inv', ih _ (by intro a t; simp only [← mul_assoc, hf])]
    simp
  | mul a b ha hb =>
    rw [E_mul', ha f hf, hb _ (by intro x t; simp only [← mul_assoc, hf])]
    simp only [mul_one]
    abel

theorem test_J (k : ℕ) (v : F) (f : Test) (hf : ∀ a t, f (J k t * a) = f a) :
    E v (X k) f = f 1 - f v := by
  induction v using FreeGroup.induction_on generalizing f with
  | one => simp
  | of i =>
    change E (X i) (X k) f = _
    rcases lt_trichotomy i k with h|h|h
    · have h' := hf (X k) (X i)
      simp [J_X, h.ne, h, mul_assoc] at h'
      simp [E_XX, entry, h.ne, h, h', ← show X i = FreeGroup.of i from rfl]
    · simp [E_XX, h, entry, X]
    · have h' := hf 1 (X i)
      simp [J_X, h.ne', not_lt_of_ge h.le] at h'
      simp [E_XX, entry, h.ne', not_lt_of_ge h.le, ← show X i = FreeGroup.of i from rfl, h']
  | inv_of i ih =>
    rw [E_inv, ih _ (by intro a t; simp only [mul_assoc, hf])]
    simp
  | mul a b ha hb =>
    rw [E_mul, ha _ (by intro x t; simp only [mul_assoc, hf]), hb f hf]
    simp only [one_mul]
    abel

theorem Z_H (k : ℕ) (v : F) : Z (X k) v ↔ v = H k v := by
  classical
  constructor
  · intro hz
    let f : Test := fun a => if a = H k a then 1 else 0
    have h := (test_H k v f (by intro a t; simp [f])).symm.trans (hz f)
    by_contra ne
    simp [f, ne] at h
  · intro h
    exact h.symm ▸ E_H k v

theorem Z_J (k : ℕ) (v : F) : Z v (X k) ↔ v = J k v := by
  classical
  constructor
  · intro hz
    let f : Test := fun a => if a = J k a then 1 else 0
    have h := (test_J k v f (by intro a t; simp [f])).symm.trans (hz f)
    by_contra ne
    simp [f, ne] at h
  · intro h
    exact h.symm ▸ E_J k v

end
end Spokes
