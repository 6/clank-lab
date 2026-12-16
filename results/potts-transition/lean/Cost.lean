import Route

/- Bits reserved at a crossing after all its forks. -/
namespace Potts

def bits (d k : Nat) := (32 + 2 * (d / 10000) + 3*k + 3) * d

theorem bits_base {d : Nat} (hd : 1000000000 ≤ d) :
    bits d 0 ≤ d^2/1000 := by
  have h : 1000 * (32 + 2 * (d / 10000) + 3*0 + 3) ≤ d := by omega
  unfold bits
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 1000), Nat.pow_two,
    Nat.mul_comm _ 1000, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem bits_gt {d : Nat} (hd : 1000000000 ≤ d) (k : Nat) : k < bits d k := by
  unfold bits
  have h := Nat.mul_le_mul_left (32 + 2 * (d / 10000) + 3*k + 3)
    (show 1 ≤ d by omega)
  omega

theorem bits_step {d : Nat} (hd : 1000000000 ≤ d) (k : Nat) :
    (2*(4*R d k)+1)^d * 2^bits d (k+1) ≤ 2^bits d k * 2^bits d k := by
  let n := d / 10000
  have hd' : d ≤ 2^(14+n) := by
    rw [Nat.pow_add]
    have h : n < 2^n := Nat.lt_two_pow_self
    change d ≤ 16384 * 2^n
    unfold n at *
    omega
  have hside : 2*(4*R d k)+1 ≤ 2^(32+2*n+3*k) := by
    have hr : 0 < R d k := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
    calc
      _ ≤ 16 * R d k := by omega
      _ ≤ 16 * ((2^(14+n))^2 * 8^k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd' _))
      _ = 2^(4+(14+n)*2+3*k) := by
        rw [Nat.pow_add 2 (4+_), Nat.pow_add 2 4, Nat.pow_mul 2 (14+n), Nat.pow_mul 2 3, Nat.mul_assoc]
        <;> rfl
      _ = _ := by congr 1; omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hside d)) ?_
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold bits
  rw [← Nat.add_mul, ← Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold n
  omega

end Potts
