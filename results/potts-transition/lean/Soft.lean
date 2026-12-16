import Route

namespace Potts

private theorem softPowerBound {k q n a x y c b S : Nat}
    (hk : 0 < k) (hq : 0 < q) (hy : 0 < y) (hyx : y ≤ x)
    (ha : a ≤ n) (ht : a * (k*q) ≤ n * (q+k))
    (hb : c^k * x^n ≤ (b*q)^k * y^n)
    (hmean : q^q * (x*y^(q-1))^n ≤ S^q) :
    c * (x^a * y^(n-a)) ≤ b*S := by
  let m := k*q
  let r := n*q + n*k
  let s := (q-1)*(n*k)
  have hexponent : a*m ≤ r := by
    simpa only [m, r, Nat.mul_add] using ht
  have htotal : r+s = n*m+n*q := by
    calc
      r+s = n*q + (q-1+1)*(n*k) := by
        dsimp only [r, s]
        rw [Nat.add_mul, Nat.one_mul]
        ac_rfl
      _ = n*m+n*q := by
        rw [show q-1+1 = q by omega]
        dsimp only [m]
        ac_rfl
  have hsplit : (n-a)*m+a*m = n*m := by
    rw [← Nat.add_mul, show n-a+a = n by omega]
  have hshift : (n-a)*m+n*q = (r-a*m)+s := by omega
  have hfill : a*m+(r-a*m) = r := by omega
  have hweights :
      x^(a*m) * y^((n-a)*m) * y^(n*q) ≤ x^r * y^s := by
    calc
      _ = x^(a*m) * (y^(r-a*m) * y^s) := by
        rw [Nat.mul_assoc, ← Nat.pow_add, hshift, Nat.pow_add]
      _ ≤ x^(a*m) * (x^(r-a*m) * y^s) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hyx _))
      _ = _ := by rw [← Nat.mul_assoc, ← Nat.pow_add, hfill]
  have hbranch : c^m * x^(n*q) ≤ b^m * q^m * y^(n*q) := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul, m] using Nat.pow_le_pow_left hb q
  have hmeanRaised : q^m * (x^(n*k) * y^s) ≤ S^m := by
    calc
      _ = (q^q * (x*y^(q-1))^n)^k := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul]
        rw [Nat.mul_comm q k]
      _ ≤ (S^q)^k := Nat.pow_le_pow_left hmean k
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm q k]
  have hcombined : c^m * (x^r * y^s) ≤ (b*S)^m * y^(n*q) := by
    calc
      _ = (c^m * x^(n*q)) * (x^(n*k) * y^s) := by
        dsimp only [r]
        rw [Nat.pow_add]
        ac_rfl
      _ ≤ (b^m * q^m * y^(n*q)) * (x^(n*k) * y^s) := Nat.mul_le_mul_right _ hbranch
      _ = (b^m * y^(n*q)) * (q^m * (x^(n*k) * y^s)) := by ac_rfl
      _ ≤ (b^m * y^(n*q)) * S^m := Nat.mul_le_mul_left _ hmeanRaised
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  have hpowered : (c * (x^a * y^(n-a)))^m ≤ (b*S)^m := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := n*q) hy)
    calc
      _ = c^m * (x^(a*m) * y^((n-a)*m) * y^(n*q)) := by
        simp only [Nat.mul_pow, ← Nat.pow_mul]
        ac_rfl
      _ ≤ c^m * (x^r * y^s) := Nat.mul_le_mul_left _ hweights
      _ ≤ _ := hcombined
  exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt (Nat.mul_pos hk hq))).mp hpowered

theorem softNumerical {d q a S P : Nat} {t : Odds}
    (hq : 3 ≤ q) (ha : a ≤ 2*d) (ht : 125*q*a ≤ 2*d*(125+q))
    (hb : Branch d q t) (hp : P = ((t.u+t.v)*t.v^(q-1))^(2*d))
    (hmean : q^q * P ≤ S^q) :
    100*2*d*t.u * ((t.u+t.v)^a * t.v^(2*d-a)) ≤ 99*(t.u+t.v) * S := by
  refine softPowerBound (k := 125) (q := q) (by decide) (by omega) t.hv
    (Nat.le_add_left _ _) ha ?_ ?_ ?_
  · calc
      a*(125*q) = 125*q*a := by ac_rfl
      _ ≤ 2*d*(125+q) := ht
      _ = 2*d*(q+125) := by rw [Nat.add_comm 125 q]
  · unfold Branch at hb
    rwa [show 99*q*(t.u+t.v) = (99*(t.u+t.v))*q by ac_rfl] at hb
  · rw [← hp]
    exact hmean

end Potts
