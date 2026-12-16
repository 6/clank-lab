import Route

namespace Potts

private theorem prod_le_pow_of_le (xs : List Nat) (A : Nat)
    (h : ∀ x ∈ xs, x ≤ A) : xs.prod ≤ A ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≤ A := h x (by simp)
    have hxs : xs.prod ≤ A ^ xs.length :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simpa [List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm] using
      Nat.mul_le_mul hx hxs

private theorem balance_pair {x A y : Nat} (hx : x ≤ A) (hy : A ≤ y) :
    x * y ≤ A * (x + y - A) := by
  have hy' : A + (y - A) = y := Nat.add_sub_of_le hy
  have hbalance : x + y - A = x + (y - A) := by omega
  calc
    x * y = x * A + x * (y - A) := by rw [← Nat.mul_add, hy']
    _ ≤ A * x + A * (y - A) := by
      rw [Nat.mul_comm x A]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right (y - A) hx) (A * x)
    _ = A * (x + y - A) := by rw [hbalance, Nat.mul_add]

private theorem prod_le_pow_of_sum (xs : List Nat) (A : Nat)
    (hsum : xs.sum = A * xs.length) : xs.prod ≤ A ^ xs.length := by
  suffices h : ∀ n (ys : List Nat), ys.length = n →
      ys.sum = A * ys.length → ys.prod ≤ A ^ ys.length from
    h xs.length xs rfl hsum
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys hn hsum
    by_cases hnil : ys = []
    · simp [hnil]
    let x := ys.min hnil
    let y := ys.max hnil
    by_cases hmax : y ≤ A
    · exact prod_le_pow_of_le ys A
        (fun z hz => Nat.le_trans (List.le_max_of_mem hz) hmax)
    have hy : A < y := Nat.lt_of_not_ge hmax
    have hx : x ≤ A := by
      apply Nat.le_of_mul_le_mul_right _ (List.length_pos_iff.mpr hnil)
      rw [← hsum]
      exact List.min_mul_length_le_sum_nat hnil
    have hmemx : x ∈ ys := List.min_mem hnil
    have hmemy : y ∈ ys.erase x :=
      (List.mem_erase_of_ne (show y ≠ x by omega)).mpr (List.max_mem hnil)
    let rest := (ys.erase x).erase y
    have hp : ys.Perm (x :: y :: rest) :=
      (List.perm_cons_erase hmemx).trans ((List.perm_cons_erase hmemy).cons x)
    have hlen : ys.length = (rest.length + 1) + 1 := hp.length_eq
    have hpairSum : x + (y + rest.sum) = A * (rest.length + 1) + A := by
      calc
        x + (y + rest.sum) = ys.sum := hp.sum_nat.symm
        _ = A * ys.length := hsum
        _ = A * (rest.length + 1) + A := by
          rw [hlen]
          exact Nat.mul_succ A (rest.length + 1)
    let zs := (x + y - A) :: rest
    have hzs : zs.sum = A * zs.length := by
      change x + y - A + rest.sum = A * (rest.length + 1)
      omega
    have hzlen : zs.length < n := by
      change rest.length + 1 < n
      omega
    calc
      ys.prod = (x * y) * rest.prod := by
        rw [hp.prod_nat]
        simp only [List.prod_cons, Nat.mul_assoc]
      _ ≤ A * zs.prod := by
        change (x * y) * rest.prod ≤ A * ((x + y - A) * rest.prod)
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right rest.prod (balance_pair hx (Nat.le_of_lt hy))
      _ ≤ A * A ^ zs.length := Nat.mul_le_mul_left A (ih zs.length hzlen zs rfl hzs)
      _ = A ^ ys.length := by
        rw [hlen, Nat.pow_succ, Nat.mul_comm]
        rfl

private theorem sum_scale (xs : List Nat) (k : Nat) :
    (xs.map (k * ·)).sum = k * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem prod_scale (xs : List Nat) (k : Nat) :
    (xs.map (k * ·)).prod = k ^ xs.length * xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ, ih]
    ac_rfl

theorem natMean (xs : List Nat) :
    xs.length^xs.length * xs.prod ≤ xs.sum^xs.length := by
  have hsum : (xs.map (xs.length * ·)).sum =
      xs.sum * (xs.map (xs.length * ·)).length := by
    rw [sum_scale, List.length_map, Nat.mul_comm]
  simpa only [prod_scale, List.length_map] using
    prod_le_pow_of_sum (xs.map (xs.length * ·)) xs.sum hsum

end Potts
