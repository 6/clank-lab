import Route


namespace Potts

private theorem pressurePowCancel {a b k : Nat} (hk : k ≠ 0)
    (h : a^k ≤ b^k) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact False.elim ((Nat.not_lt_of_ge h) (Nat.pow_lt_pow_left (by omega) hk))

/-- The linear terms of the binomial expansion, in a form that also allows a zero base. -/
private theorem pressureBernoulli (a b m : Nat) :
    (a+m*b)*a^m ≤ (a+b)^m*a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (a+(m+1)*b)*a ≤ (a+m*b)*(a+b) := calc
      _ = (a+m*b)*a + a*b := by
        rw [Nat.add_mul m 1 b, Nat.one_mul, ← Nat.add_assoc, Nat.add_mul]
        ac_rfl
      _ ≤ (a+m*b)*a + (a+m*b)*b :=
        Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_add_right a (m*b))) _
      _ = _ := (Nat.mul_add ..).symm
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      (a+(m+1)*b)*(a^m*a) = ((a+(m+1)*b)*a)*a^m := by ac_rfl
      _ ≤ ((a+m*b)*(a+b))*a^m := Nat.mul_le_mul_right _ hstep
      _ = ((a+m*b)*a^m)*(a+b) := by ac_rfl
      _ ≤ ((a+b)^m*a)*(a+b) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

/-- Use 256 blocks of length `n/256` and account for rounding by `10*n ≤ 2561*(n/256)`. -/
private theorem pressureBlockCap {n l c : Nat} (t : Odds)
    (hn : 2000000000 ≤ n)
    (hcap : (t.u+t.v)^(n*l) ≤ c*t.v^(n*l)) :
    (2561*(t.u+t.v)+10*(n*t.u))^(256*l) ≤ c*(2561*(t.u+t.v))^(256*l) := by
  let s := t.u+t.v
  let m := n/256
  let w := 2561*s+10*(n*t.u)
  have hsv : t.v ≤ s := Nat.le_add_left _ _
  have hfloor : 10*n ≤ 2561*m := by
    have hmod := Nat.div_add_mod n 256
    have hr := Nat.mod_lt n (by decide : 0 < 256)
    dsimp [m]
    omega
  have hw : w ≤ 2561*(s+m*t.u) := by
    change 2561*s+10*(n*t.u) ≤ 2561*(s+m*t.u)
    rw [Nat.mul_add 2561 s, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hfloor) _
  have hb : (s+m*t.u)*t.v^m ≤ s*s^m := by
    have h := pressureBernoulli t.v t.u (m+1)
    have he : t.v+(m+1)*t.u = s+m*t.u := by
      rw [Nat.add_mul m 1 t.u, Nat.one_mul]
      dsimp [s]
      ac_rfl
    rw [he, Nat.pow_succ t.v, ← Nat.mul_assoc, Nat.add_comm t.v t.u, Nat.pow_succ] at h
    have h' := Nat.le_of_mul_le_mul_right h t.hv
    rw [Nat.mul_comm s (s^m)]
    exact h'
  have hwv : w*t.v^m ≤ (2561*s)*s^m := calc
    _ ≤ (2561*(s+m*t.u))*t.v^m := Nat.mul_le_mul_right _ hw
    _ = 2561*((s+m*t.u)*t.v^m) := Nat.mul_assoc ..
    _ ≤ 2561*(s*s^m) := Nat.mul_le_mul_left _ hb
    _ = _ := (Nat.mul_assoc ..).symm
  have hp := Nat.pow_le_pow_left hwv (256*l)
  rw [Nat.mul_pow w, Nat.mul_pow (2561*s), ← Nat.pow_mul, ← Nat.pow_mul] at hp
  have hkm : m*256 ≤ n := by
    have hh := Nat.div_add_mod n 256
    rw [Nat.mul_comm m]
    dsimp [m]
    omega
  have hkl : m*(256*l) ≤ n*l := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hkm
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkl
  have hc : w^(256*l)*t.v^(n*l) ≤ (2561*s)^(256*l)*s^(n*l) := by
    rw [hr, Nat.pow_add t.v, Nat.pow_add s,
      ← Nat.mul_assoc (w^(256*l)), ← Nat.mul_assoc ((2561*s)^(256*l))]
    exact Nat.mul_le_mul hp (Nat.pow_le_pow_left hsv _)
  change w^(256*l) ≤ c*(2561*s)^(256*l)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos t.hv : 0 < t.v^(n*l))
  calc
    _ ≤ (2561*s)^(256*l)*s^(n*l) := hc
    _ ≤ (2561*s)^(256*l)*(c*t.v^(n*l)) := Nat.mul_le_mul_left _ hcap
    _ = _ := by ac_rfl

/-- A pressure cap and the corresponding coefficient cap imply the branch bound. -/
private theorem pressureCombine {n q l c : Nat} (t : Odds) (hl : l ≠ 0)
    (hcap : (t.u+t.v)^(n*l) ≤ c*t.v^(n*l))
    (hcoeff : (100*(n*t.u))^(125*l)*c ≤ (99*q*(t.u+t.v))^(125*l)) :
    (100*(n*t.u))^125*(t.u+t.v)^n ≤ (99*q*(t.u+t.v))^125*t.v^n := by
  apply pressurePowCancel hl
  rw [Nat.mul_pow ((100*(n*t.u))^125), Nat.mul_pow ((99*q*(t.u+t.v))^125),
    ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  calc
    _ ≤ (100*(n*t.u))^(125*l)*(c*t.v^(n*l)) := Nat.mul_le_mul_left _ hcap
    _ = ((100*(n*t.u))^(125*l)*c)*t.v^(n*l) := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hcoeff

set_option exponentiation.threshold 3000

private theorem pressureSmallCoefficient {x s : Nat} (hs : 0 < s)
    (h : (2561*s+10*x)^1792 ≤ 2^29*(2561*s)^1792) :
    (100*x)^875*2^29 ≤ (297*s)^875 := by
  have hx : 10*x ≤ 29*s := by
    by_cases hle : 10*x ≤ 29*s
    · exact hle
    · exfalso
      have hw : 25900*s ≤ 10*(2561*s+10*x) := by omega
      have hlower := Nat.pow_le_pow_left hw 1792
      have hupper := Nat.mul_le_mul_left (10^1792) h
      rw [Nat.mul_pow, Nat.mul_pow] at hlower
      have hh := Nat.le_trans hlower hupper
      rw [Nat.mul_pow] at hh
      have hh' : 25900^1792*s^1792 ≤ (2^29*25610^1792)*s^1792 := by
        calc
          _ ≤ 10^1792*(2^29*(2561^1792*s^1792)) := hh
          _ = (2^29*(10^1792*2561^1792))*s^1792 := by ac_rfl
          _ = _ := by rw [← Nat.mul_pow 10 2561]
      have hbad := Nat.le_of_mul_le_mul_right hh' (Nat.pow_pos hs)
      exact (Nat.not_lt_of_ge hbad) (by decide)
  have hx' : 100*x ≤ 290*s := by omega
  calc
    _ ≤ (290*s)^875*2^29 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx' _)
    _ = (290^875*2^29)*s^875 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 297^875*s^875 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := (Nat.mul_pow ..).symm

/-- Above the reference value, each group of 85 blocks supplies one linear factor. -/
private theorem pressureTangent (s z : Nat) (hs : 0 < s) :
    (12995*s)^85*(19*s+z) ≤ (12995*s+10*z)^85*(19*s) := by
  let a := 12995*s
  let b := 19*s
  change a^85*(b+z) ≤ (a+10*z)^85*b
  have ha : 0 < a := by dsimp [a]; omega
  have hab : a ≤ 850*b := by dsimp [a,b]; omega
  have hlin : a*(b+z) ≤ (a+85*(10*z))*b := by
    rw [Nat.mul_add a, Nat.add_mul a]
    apply Nat.add_le_add_left
    calc
      a*z ≤ (850*b)*z := Nat.mul_le_mul_right _ hab
      _ = (85*(10*z))*b := by rw [← Nat.mul_assoc 85 10]; ac_rfl
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    (a^85*(b+z))*a = (a*(b+z))*a^85 := by ac_rfl
    _ ≤ ((a+85*(10*z))*b)*a^85 := Nat.mul_le_mul_right _ hlin
    _ = ((a+85*(10*z))*a^85)*b := by ac_rfl
    _ ≤ ((a+10*z)^85*a)*b := Nat.mul_le_mul_right _ (pressureBernoulli a (10*z) 85)
    _ = _ := by ac_rfl

/-- At `x/s = 19/5`, the block bound already exceeds the cap at `q = 4`.
Above that reference, three tangents give a cubic lower bound. -/
private theorem pressureLargeGrowth {q x s : Nat} (hq : 4 ≤ q) (hs : 0 < s)
    (h : (2561*s+10*x)^2560 ≤ q^27*(2561*s)^2560) :
    (5*x)^10*4^9 ≤ (19*s)^10*q^9 := by
  let a := 5*x
  let b := 19*s
  let w := 2561*s+10*x
  let a₀ := 12995*s
  change a^10*4^9 ≤ b^10*q^9
  by_cases hab : a ≤ b
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left hab _) (Nat.pow_le_pow_left hq _)
  have hba : b ≤ a := by omega
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hba
  have hw : 5*w = a₀+10*z := by
    dsimp [a,b] at hz
    dsimp [w,a₀]
    omega
  have ht : a₀^85*a ≤ (5*w)^85*b := by
    rw [hw, hz]
    exact pressureTangent s z hs
  have hbase : a₀ ≤ 5*w := by
    rw [hw]
    exact Nat.le_add_right _ _
  have ht3 := Nat.pow_le_pow_left ht 3
  rw [Nat.mul_pow (a₀^85), Nat.mul_pow ((5*w)^85), ← Nat.pow_mul, ← Nat.pow_mul] at ht3
  have ht256 : a₀^256*a^3 ≤ (5*w)^256*b^3 := calc
    _ = (a₀^(85*3)*a^3)*a₀ := by rw [Nat.pow_succ a₀ 255]; ac_rfl
    _ ≤ ((5*w)^(85*3)*b^3)*(5*w) := Nat.mul_le_mul ht3 hbase
    _ = _ := by rw [Nat.pow_succ (5*w) 255]; ac_rfl
  have hp := Nat.pow_le_pow_left ht256 10
  rw [Nat.mul_pow (a₀^256), Nat.mul_pow ((5*w)^256), ← Nat.pow_mul, ← Nat.pow_mul,
    ← Nat.pow_mul, ← Nat.pow_mul] at hp
  have href : 4^27*(12805*s)^2560 ≤ a₀^2560 := calc
    _ = (4^27*12805^2560)*s^2560 := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ 12995^2560*s^2560 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := (Nat.mul_pow ..).symm
  have hupper : (5*w)^2560 ≤ q^27*(12805*s)^2560 := calc
    _ = 5^2560*w^2560 := Nat.mul_pow ..
    _ ≤ 5^2560*(q^27*(2561*s)^2560) := Nat.mul_le_mul_left _ h
    _ = q^27*(5*(2561*s))^2560 := by rw [Nat.mul_pow 5 (2561*s)]; ac_rfl
    _ = _ := by rw [← Nat.mul_assoc 5 2561]
  have hcancel : (a^30*4^27)*(12805*s)^2560 ≤
      (b^30*q^27)*(12805*s)^2560 := calc
    _ = (4^27*(12805*s)^2560)*a^30 := by ac_rfl
    _ ≤ a₀^2560*a^30 := Nat.mul_le_mul_right _ href
    _ ≤ (5*w)^2560*b^30 := hp
    _ ≤ (q^27*(12805*s)^2560)*b^30 := Nat.mul_le_mul_right _ hupper
    _ = _ := by ac_rfl
  apply pressurePowCancel (by decide : 3 ≠ 0)
  rw [Nat.mul_pow (a^10), Nat.mul_pow (b^10), ← Nat.pow_mul, ← Nat.pow_mul,
    ← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.le_of_mul_le_mul_right hcancel (Nat.pow_pos (Nat.mul_pos (by decide) hs))

private theorem pressureLargeCoefficient {q x s : Nat} (hq : 4 ≤ q)
    (h : (5*x)^10*4^9 ≤ (19*s)^10*q^9) :
    (100*x)^1250*q^27 ≤ (99*q*s)^1250 := by
  have hp := Nat.pow_le_pow_left h 125
  rw [Nat.mul_pow ((5*x)^10), Nat.mul_pow ((19*s)^10), ← Nat.pow_mul,
    ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hp
  have hx : (100*x)^1250*4^1125 ≤ (380*s)^1250*q^1125 := calc
    _ = (20*(5*x))^1250*4^1125 := by rw [← Nat.mul_assoc 20 5]
    _ = 20^1250*((5*x)^1250*4^1125) := by
      rw [Nat.mul_pow 20 (5*x), Nat.mul_assoc]
    _ ≤ 20^1250*((19*s)^1250*q^1125) := Nat.mul_le_mul_left _ hp
    _ = (20*(19*s))^1250*q^1125 := by
      rw [Nat.mul_pow 20 (19*s), Nat.mul_assoc]
    _ = _ := by rw [← Nat.mul_assoc 20 19]
  have hc : (380*s)^1250 ≤ (99*s)^1250*(4^98*4^1125) := calc
    _ = 380^1250*s^1250 := Nat.mul_pow ..
    _ ≤ (99^1250*4^1223)*s^1250 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by
      rw [Nat.mul_pow 99 s, ← Nat.pow_add 4 98 1125]
      change (99^1250*4^1223)*s^1250 = (99^1250*s^1250)*4^1223
      ac_rfl
  have hqpow : 4^98*q^1152 ≤ q^1250 := calc
    _ ≤ q^98*q^1152 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq _)
    _ = _ := (Nat.pow_add q 98 1152).symm
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 4^1125)
  calc
    _ = ((100*x)^1250*4^1125)*q^27 := by ac_rfl
    _ ≤ ((380*s)^1250*q^1125)*q^27 := Nat.mul_le_mul_right _ hx
    _ = (380*s)^1250*q^1152 := by rw [Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ ((99*s)^1250*(4^98*4^1125))*q^1152 := Nat.mul_le_mul_right _ hc
    _ = ((99*s)^1250*(4^98*q^1152))*4^1125 := by ac_rfl
    _ ≤ ((99*s)^1250*q^1250)*4^1125 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqpow)
    _ = _ := by
      have he : (99*s)*q = 99*q*s := by ac_rfl
      rw [← Nat.mul_pow (99*s) q, he]

theorem branch_of_cap {d q : Nat} {t : Odds}
    (hd : 1000000000 ≤ d) (hq : 3 ≤ q)
    (h3 : q = 3 → (t.u+t.v)^(2*d*7) ≤ 2^29*t.v^(2*d*7))
    (h4 : 4 ≤ q → (t.u+t.v)^(2*d*10) ≤ q^27*t.v^(2*d*10)) :
    Branch d q t := by
  have hn : 2000000000 ≤ 2*d := by omega
  have hs : 0 < t.u+t.v := by have := t.hv; omega
  unfold Branch
  rw [Nat.mul_assoc 100 2 d, Nat.mul_assoc 100 (2*d) t.u]
  by_cases hq3 : q = 3
  · have hcap := h3 hq3
    subst q
    exact pressureCombine t (by decide : 7 ≠ 0) hcap
      (pressureSmallCoefficient hs (pressureBlockCap t hn hcap))
  · have hq4 : 4 ≤ q := by omega
    have hcap := h4 hq4
    exact pressureCombine t (by decide : 10 ≠ 0) hcap
      (pressureLargeCoefficient hq4
        (pressureLargeGrowth hq4 hs (pressureBlockCap t hn hcap)))

end Potts
