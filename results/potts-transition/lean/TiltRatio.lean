import Growth

/- Arithmetic of the finite rim comparison.
   h is the reciprocal tilt, D bounds the reciprocal crossing probability,
   K counts disjoint local tests and R counts pinned sites. -/
namespace Potts

private theorem amplify {x y c L q : Nat} (hy : 0 < y) (hc : 0 < c)
    (h : (c+1)*y ≤ c*x) (hl : c*q ≤ L) : q * y^L < x^L := by
  have he := Nat.pow_le_pow_left h L
  rw [Nat.mul_pow, Nat.mul_pow] at he
  apply Nat.lt_of_mul_lt_mul_left (a := c*c^L)
  calc
    _ = ((c*q)*c^L) * y^L := by ac_rfl
    _ < ((c+L)*c^L) * y^L := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hc)) (Nat.pow_pos hy)
    _ ≤ (c*(c+1)^L) * y^L := Nat.mul_le_mul_right _ (grow c L)
    _ = c*((c+1)^L * y^L) := by ac_rfl
    _ ≤ c*(c^L*x^L) := Nat.mul_le_mul_left c he
    _ = _ := by ac_rfl

theorem tiltContradiction {A Z B T h D L K R q : Nat}
    (hz : 0 < Z) (ht : 0 < T) (hh : 0 < h) (hq : 0 < q)
    (hle : B ≤ T) (hlo : T ≤ D*B)
    (hl : (h+1)*D*q ≤ L) (hk : L*(R+1) ≤ K)
    (hprod : ((h*Z+A)*T)^K ≤ q^R * ((h*T+B)*Z)^K) :
    A*T ≤ 2*B*Z := by
  apply Nat.le_of_not_gt
  intro hbad
  let x := (h*Z+A)*T
  let y := (h*T+B)*Z
  let c := (h+1)*D
  have hd : 0 < D := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le ht hlo)
  have hc : 0 < c := Nat.mul_pos (by omega) hd
  have hy : 0 < y := Nat.mul_pos (Nat.add_pos_left (Nat.mul_pos hh ht) _) hz
  have hj : y + B*Z ≤ x := by
    unfold x y
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm h T Z, Nat.mul_assoc 2] at *
    omega
  have hxy : y ≤ x := by omega
  have hb : y ≤ c*(B*Z) := by
    unfold y c
    rw [← Nat.mul_assoc, Nat.mul_assoc (h+1) D B]
    apply Nat.mul_le_mul_right
    apply Nat.le_trans _ (Nat.mul_le_mul_left (h+1) hlo)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hj' : (c+1)*y ≤ c*x := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left c hj)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega
  have hu := amplify hy hc hj' hl
  have hp := Nat.pow_lt_pow_left hu (show R+1 ≠ 0 by omega)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp
  let j := K-L*(R+1)
  have hK : K = L*(R+1)+j := by unfold j; omega
  change x^K ≤ q^R*y^K at hprod
  rw [hK, Nat.pow_add x, Nat.pow_add y, ← Nat.mul_assoc] at hprod
  have hq' : q^R ≤ q^(R+1) := Nat.pow_le_pow_right hq (by omega)
  exact Nat.not_lt_of_ge hprod (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hq') (Nat.pow_le_pow_left hxy j))
    (Nat.mul_lt_mul_of_pos_right hp (Nat.pow_pos (Nat.lt_of_lt_of_le hy hxy))))

#print axioms tiltContradiction
end Potts
