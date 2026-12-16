import Moment
import Thermal

/- Pressure arithmetic after the two AM–GM bounds. -/
namespace Potts
namespace Pressure
variable {d q V Z : Nat} {t : Odds}

theorem three (hV : 0 < V)
    (lo : 3^(6*V) * (t.u+t.v)^(3*(d*V)) * t.v^(3*(d*V)) ≤ 2^(2*V)*Z^6)
    (hi : Z^174 ≤ 3^(174*V) * (t.u+t.v)^(59*(d*V)) * t.v^((174-59)*(d*V))) :
    (t.u+t.v)^(2*d*7) ≤ 2^29 * t.v^(2*d*7) := by
  let A := t.u+t.v
  let m := d*V
  have hp : 0 < A := Nat.add_pos_right _ t.hv
  have h := Nat.pow_le_pow_left lo 29
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h
  have e₁ : 6*V*29 = 174*V := by omega
  have e₂ : 3*(d*V)*29 = 87*m := by unfold m; omega
  rw [e₁, e₂] at h
  have h' := Nat.le_trans h (Nat.mul_le_mul_left _ hi)
  apply (Nat.pow_le_pow_iff_left (by omega : 2*V ≠ 0)).mp
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
    show 2*d*7*(2*V) = 28*m by unfold m; grind,
    show 29*(2*V) = 2*V*29 by omega]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^(174*V)*A^(59*m)*t.v^(87*m) from
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hp)) (Nat.pow_pos t.hv))
  calc
    _ = 3^(174*V) * A^(87*m) * t.v^(87*m) := by
      conv => rhs; arg 1; arg 2; rw [show 87*m = 59*m+28*m by omega, Nat.pow_add]
      unfold A
      ac_rfl
    _ ≤ _ := h'
    _ = _ := by
      rw [show (174-59)*(d*V) = 87*m+28*m by unfold m; omega, Nat.pow_add]
      unfold A m
      ac_rfl

theorem many (hV : 0 < V)
    (lo : (t.u+t.v)^(d*V) ≤ Z)
    (hi : Z^27 ≤ q^(27*V) * (t.u+t.v)^(7*(d*V)) * t.v^((27-7)*(d*V))) :
    (t.u+t.v)^(2*d*10) ≤ q^27 * t.v^(2*d*10) := by
  have h := Nat.le_trans (Nat.pow_le_pow_left lo 27) hi
  rw [← Nat.pow_mul, show d*V*27 = 7*(d*V)+20*(d*V) by omega, Nat.pow_add] at h
  apply (Nat.pow_le_pow_iff_left (by omega : V ≠ 0)).mp
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
    show 2*d*10*V = 20*(d*V) by grind]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (t.u+t.v)^(7*(d*V)) from
    Nat.pow_pos (Nat.add_pos_right _ t.hv))
  exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

def LowEnergy (d q : Nat) (t : Odds) (N : Nat) (hq : 0 < q) :=
  let M := d*(cube d N).length * part d q t N hq
  let E := thermal d q t N hq
  (q = 3 → 174*E ≤ 59*M) ∧ (4 ≤ q → 27*E ≤ 7*M)

theorem cheap {n k : Nat} (h : (t.u+t.v)^(2*d) ≤ q*t.v^(2*d)) (hk : q^n ≤ k) :
    (t.u+t.v)^(2*d*n) ≤ k*t.v^(2*d*n) := by
  have := Nat.pow_le_pow_left h n
  rw [Nat.mul_pow] at this
  rw [Nat.pow_mul _ (2*d) n, Nat.pow_mul t.v (2*d) n]
  exact Nat.le_trans this (Nat.mul_le_mul_right _ hk)

#print axioms three
#print axioms many
end Pressure
end Potts
