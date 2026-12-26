import Congestion.Game

namespace Congestion

private noncomputable def unitDenominator (d : ℕ) : ℝ :=
  if d = 2 then 33 else if d = 3 then 60 else (2 * (d : ℝ) + 5) * (d + 1)

private noncomputable def centerNumerator (d : ℕ) : ℝ :=
  if d = 2 then 51 else if d = 3 then 93
  else (2 * (d : ℝ) + 5) * (d + 1) + d * (2 * (d : ℝ) + 1)

private noncomputable def leafNumerator (d : ℕ) : ℝ :=
  if d = 2 then 50 else if d = 3 then 91 else (2 * (d : ℝ) + 1) * (2 * d + 3)

private noncomputable def presNumerator (d : ℕ) : ℝ :=
  if d = 2 then 119 else if d = 3 then 279
  else (2 * (d : ℝ) + 1) * ((d : ℝ)^2 + 5 * d + 5)

noncomputable def u (d : ℕ) : ℝ := centerNumerator d / unitDenominator d

noncomputable def v (d : ℕ) : ℝ := leafNumerator d / unitDenominator d

private theorem denominator_pos (d : ℕ) : 0 < unitDenominator d := by
  unfold unitDenominator
  split_ifs <;> positivity

private theorem unitPres_eq_div (d : ℕ) :
    unitPres d = presNumerator d / unitDenominator d := by
  unfold unitPres presNumerator unitDenominator
  split_ifs <;> norm_num

private structure UnitCertificate (d A B U V G : ℝ) : Prop where
  center_pos : 0 < A
  leaf_pos : 0 < B
  center_le : U ≤ G
  leaf_le : V ≤ G
  center_sq : U^2 ≤ 4 * A * (G - U)
  leaf_sq : V^2 ≤ 4 * B * (G - V)
  leaf_center_sq : d * U^2 ≤ 2 * B * (2 * G - U)
  center_leaf_sq : d * V^2 ≤ 2 * A * (2 * G - V)
  leaf_peak_left : B ≤ U
  leaf_peak_right : U ≤ 3 * B
  leaf_peak_value : (d + 1) * U ≤ G + d * B
  center_peak_left : (2 * d + 1) * A ≤ d * V
  center_peak_right : d * V ≤ (2 * d + 3) * A
  center_peak_value : d * V * (d + 2) ≤ d * G + A * (d + 1)^2

private theorem unitCertificate (d : ℕ) (hd : 2 ≤ d) :
    UnitCertificate d (centerNumerator d - unitDenominator d)
      (leafNumerator d - unitDenominator d) (centerNumerator d)
      (leafNumerator d) (presNumerator d) := by
  by_cases h2 : d = 2
  · subst d
    constructor <;> norm_num [centerNumerator, leafNumerator, presNumerator, unitDenominator]
  by_cases h3 : d = 3
  · subst d
    constructor <;> norm_num [centerNumerator, leafNumerator, presNumerator, unitDenominator]
  have h4 : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  let x : ℝ := (d : ℝ) - 4
  have hx : 0 ≤ x := sub_nonneg.mpr h4
  have hdx : (d : ℝ) = x + 4 := by dsimp [x]; ring
  simp only [centerNumerator, leafNumerator, presNumerator, unitDenominator, ite_eq_right h2, ite_eq_right h3]
  rw [hdx]
  constructor
  · have h : 0 < 2*x^2 + 17*x + 36 := by positivity
    linear_combination h
  · have h : 0 < 2*x^2 + 17*x + 34 := by positivity
    linear_combination h
  · have h : 0 ≤ 2*x^3 + 31*x^2 + 159*x + 268 := by positivity
    linear_combination h
  · have h : 0 ≤ 2*x^3 + 31*x^2 + 159*x + 270 := by positivity
    linear_combination h
  · have h : 0 ≤ 16*x^5 + 368*x^4 + 3348*x^3 + 15012*x^2 + 33040*x + 28391 := by positivity
    linear_combination h
  · have h : 0 ≤ 16*x^5 + 368*x^4 + 3332*x^3 + 14796*x^2 + 32064*x + 26919 := by positivity
    linear_combination h
  · have h : 0 ≤ 16*x^4 + 260*x^3 + 1496*x^2 + 3481*x + 2512 := by positivity
    linear_combination h
  · have h : 0 ≤ 16*x^4 + 292*x^3 + 1992*x^2 + 6021*x + 6804 := by positivity
    linear_combination h
  · have h : 0 ≤ 2*x^2 + 23*x + 67 := by positivity
    linear_combination h
  · have h : 0 ≤ 2*x^2 + 11*x + 1 := by positivity
    linear_combination h
  · apply le_of_eq
    ring
  · have h : 0 ≤ 4*x^2 + 34*x + 72 := by positivity
    linear_combination h
  · apply le_of_eq
    ring
  · apply le_of_eq
    ring

theorem one_le_u (d : ℕ) (hd : 2 ≤ d) : 1 ≤ u d := by
  have h := (unitCertificate d hd).center_pos.le
  rw [u, le_div_iff₀ (denominator_pos d), one_mul]
  exact sub_nonneg.mp h

theorem one_le_v (d : ℕ) (hd : 2 ≤ d) : 1 ≤ v d := by
  have h := (unitCertificate d hd).leaf_pos.le
  rw [v, le_div_iff₀ (denominator_pos d), one_mul]
  exact sub_nonneg.mp h

theorem u_le_unitPres (d : ℕ) (hd : 2 ≤ d) : u d ≤ unitPres d := by
  rw [u, unitPres_eq_div]
  exact div_le_div_of_nonneg_right (unitCertificate d hd).center_le (denominator_pos d).le

theorem v_le_unitPres (d : ℕ) (hd : 2 ≤ d) : v d ≤ unitPres d := by
  rw [v, unitPres_eq_div]
  exact div_le_div_of_nonneg_right (unitCertificate d hd).leaf_le (denominator_pos d).le

private theorem quadratic_nonneg {p q r : ℝ} (hp : 0 < p)
    (h : q^2 ≤ 4 * p * r) (x y : ℝ) : 0 ≤ p*x^2 - q*y*x + r*y^2 := by
  have hs := sq_nonneg (2*p*x - q*y)
  have ht := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)
  have hc : 0 ≤ (4*p) * (p*x^2 - q*y*x + r*y^2) := by
    linear_combination hs + ht
  exact nonneg_of_mul_nonneg_right hc (by positivity : 0 < 4*p)

private theorem integer_peak {p q : ℝ} (hp : 0 ≤ p) (k : ℕ)
    (hl : (2*(k : ℝ) - 1)*p ≤ q) (hr : q ≤ (2*(k : ℝ) + 1)*p) (x : ℕ) :
    q*x - p*(x : ℝ)^2 ≤ q*k - p*(k : ℝ)^2 := by
  rcases lt_trichotomy x k with hx | rfl | hx
  · have hx' : (x : ℝ) + 1 ≤ k := by exact_mod_cast (show x + 1 ≤ k by omega)
    have hdiff : 0 ≤ (k : ℝ) - x := by linarith
    have hsum : (x + (k : ℝ))*p ≤ (2*(k : ℝ) - 1)*p :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    have h := mul_nonneg hdiff (sub_nonneg.mpr (hsum.trans hl))
    linear_combination h
  · rfl
  · have hx' : (k : ℝ) + 1 ≤ x := by exact_mod_cast (show k + 1 ≤ x by omega)
    have hdiff : 0 ≤ (x : ℝ) - k := by linarith
    have hsum : (2*(k : ℝ) + 1)*p ≤ (x + (k : ℝ))*p :=
      mul_le_mul_of_nonneg_right (by linarith) hp
    have h := mul_nonneg hdiff (sub_nonneg.mpr (hr.trans hsum))
    linear_combination h

private theorem same_axis {p q g : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hsq : q^2 ≤ 4*p*(g-q)) (x y : ℕ) :
    0 ≤ p*(x : ℝ)^2 - q*y*(x + 1) + g*(y : ℝ)^2 := by
  by_cases hy : y = 0
  · subst y
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    positivity
  · have hy' : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
    have h := quadratic_nonneg hp hsq x y
    have ht := mul_nonneg (mul_nonneg hq (Nat.cast_nonneg y)) (sub_nonneg.mpr hy')
    linear_combination h + ht

private theorem cross_axis {p q r g : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hsq : q^2 ≤ 4*p*(g-r/2)) (k : ℕ)
    (hleft : (2*(k : ℝ)-1)*p ≤ q) (hright : q ≤ (2*(k : ℝ)+1)*p)
    (hpeak : q*k + r ≤ g + p*(k : ℝ)^2) (x y : ℕ) :
    0 ≤ p*(x : ℝ)^2 - (q*y*x + r*y) + g*(y : ℝ)^2 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0)]
    positivity
  rcases eq_or_ne y 1 with rfl | hy1
  · have h := integer_peak hp.le k hleft hright x
    simp only [Nat.cast_one, mul_one, one_pow]
    linear_combination h + hpeak
  · have hy : (2 : ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
    have h := quadratic_nonneg hp hsq x y
    have ht := mul_nonneg (mul_nonneg (show 0 ≤ r/2 by positivity) (Nat.cast_nonneg y))
      (sub_nonneg.mpr hy)
    linear_combination h + ht

/-- The slack of one leaf group after assigning it a (1/d) share of the
    center-only terms. -/
noncomputable def unitSlack (d A B U V G a b c e : ℝ) : ℝ :=
  A*a^2/d + B*b^2 + (A+B)*a*b - U*c*(a/d+b+1/d)
    - V*e*(a+b+1) + G*(c^2/d+e^2+2*c*e)

/-- At fixed equilibrium total, subtract the endpoint chord after
    multiplying by the total to avoid dividing by a possibly zero load. -/
theorem unitSlack_equilibrium_split (d A B U V G a b c e : ℝ) :
    (a+b) * unitSlack d A B U V G a b c e =
      a * unitSlack d A B U V G (a+b) 0 c e +
      b * unitSlack d A B U V G 0 (a+b) c e +
      (a+b) * (1-1/d) * A * a * b := by
  unfold unitSlack
  ring

/-- The corresponding endpoint chord at fixed comparator total. -/
theorem unitSlack_comparator_split (d A B U V G a b c e : ℝ) :
    (c+e) * unitSlack d A B U V G a b c e =
      c * unitSlack d A B U V G a b (c+e) 0 +
      e * unitSlack d A B U V G a b 0 (c+e) +
      (c+e) * (1-1/d) * G * c * e := by
  unfold unitSlack
  ring

private theorem unitSlack_least_axes {d A B U V G : ℝ}
    (hd : 1 ≤ d) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hcc : ∀ a c : ℕ, 0 ≤ unitSlack d A B U V G a 0 c 0)
    (hbc : ∀ b c : ℕ, 0 ≤ unitSlack d A B U V G 0 b c 0)
    (hae : ∀ a e : ℕ, 0 ≤ unitSlack d A B U V G a 0 0 e)
    (hbe : ∀ b e : ℕ, 0 ≤ unitSlack d A B U V G 0 b 0 e)
    (a b c e : ℕ) : 0 ≤ unitSlack d A B U V G a b c e := by
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hcurvature : 0 ≤ 1-1/d := sub_nonneg.mpr ((div_le_iff₀ hdpos).2 (by simpa using hd))
  have comp (a b : ℝ) (c e : ℕ)
      (hc : 0 ≤ unitSlack d A B U V G a b (c+e : ℕ) 0)
      (he : 0 ≤ unitSlack d A B U V G a b 0 (c+e : ℕ)) :
      0 ≤ unitSlack d A B U V G a b c e := by
    push_cast at hc he
    by_cases htotal : c+e = 0
    · have hc0 : c = 0 := by omega
      have he0 : e = 0 := by omega
      simpa [hc0, he0] using hc
    · have hpos : (0 : ℝ) < (c : ℝ) + e := by
        exact_mod_cast (show 0 < c+e by omega)
      apply nonneg_of_mul_nonneg_right _ hpos
      rw [unitSlack_comparator_split]
      exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg c) hc)
        (mul_nonneg (Nat.cast_nonneg e) he)) (by positivity)
  have ha := comp ((a+b : ℕ) : ℝ) 0 c e (hcc (a+b) (c+e)) (hae (a+b) (c+e))
  have hb := comp 0 ((a+b : ℕ) : ℝ) c e (hbc (a+b) (c+e)) (hbe (a+b) (c+e))
  push_cast at ha hb
  by_cases htotal : a+b = 0
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simpa [ha0, hb0] using ha
  · have hpos : (0 : ℝ) < (a : ℝ) + b := by
      exact_mod_cast (show 0 < a+b by omega)
    apply nonneg_of_mul_nonneg_right _ hpos
    rw [unitSlack_equilibrium_split]
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg a) ha)
      (mul_nonneg (Nat.cast_nonneg b) hb)) (by positivity)

private theorem certificate_slack (d : ℕ) (hd : 1 ≤ d) {A B U V G : ℝ}
    (cert : UnitCertificate d A B U V G) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (a b c e : ℕ) : 0 ≤ unitSlack d A B U V G a b c e := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by positivity
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  apply unitSlack_least_axes hd' cert.center_pos.le (hU.trans cert.center_le) _ _ _ _ a b c e
  · intro a c
    have h := div_nonneg (same_axis cert.center_pos hU cert.center_sq a c) hdpos.le
    convert h using 1
    unfold unitSlack
    ring
  · intro b c
    have hsq : ((d : ℝ)*U)^2 ≤ 4*((d : ℝ)*B)*(G-U/2) := by
      convert mul_le_mul_of_nonneg_right cert.leaf_center_sq hdpos.le using 1 <;> ring
    have hleft : (2*(1 : ℝ)-1)*((d : ℝ)*B) ≤ (d : ℝ)*U := by
      convert mul_le_mul_of_nonneg_left cert.leaf_peak_left hdpos.le using 1
      ring
    have hright : (d : ℝ)*U ≤ (2*(1 : ℝ)+1)*((d : ℝ)*B) := by
      convert mul_le_mul_of_nonneg_left cert.leaf_peak_right hdpos.le using 1
      ring
    have hpeak : (d : ℝ)*U*1 + U ≤ G + (d : ℝ)*B*1^2 := by
      convert cert.leaf_peak_value using 1 <;> ring
    have h := cross_axis (mul_pos hdpos cert.leaf_pos) hU hsq 1
      (by simpa using hleft) (by simpa using hright) (by simpa using hpeak) b c
    have hn := div_nonneg h hdpos.le
    convert hn using 1
    unfold unitSlack
    (field_simp [hdne]; ring)
  · intro a e
    have hsq : ((d : ℝ)*V)^2 ≤ 4*A*((d : ℝ)*G-(d : ℝ)*V/2) := by
      convert mul_le_mul_of_nonneg_right cert.center_leaf_sq hdpos.le using 1 <;> ring
    have hleft : (2*((d : ℝ)+1)-1)*A ≤ (d : ℝ)*V := by
      convert cert.center_peak_left using 1
      ring
    have hright : (d : ℝ)*V ≤ (2*((d : ℝ)+1)+1)*A := by
      convert cert.center_peak_right using 1
      ring
    have hpeak : (d : ℝ)*V*((d : ℝ)+1) + (d : ℝ)*V ≤ (d : ℝ)*G + A*((d : ℝ)+1)^2 := by
      convert cert.center_peak_value using 1
      ring
    have h := cross_axis cert.center_pos (mul_nonneg hdpos.le hV) hsq (d+1)
      (by simpa using hleft) (by simpa using hright) (by simpa using hpeak) a e
    have hn := div_nonneg h hdpos.le
    convert hn using 1
    unfold unitSlack
    (field_simp [hdne]; ring)
  · intro b e
    have h := same_axis cert.leaf_pos hV cert.leaf_sq b e
    convert h using 1
    unfold unitSlack
    ring

private theorem unitSlack_div (d A B U V G a b c e D : ℝ) :
    unitSlack d (A/D) (B/D) (U/D) (V/D) (G/D) a b c e =
      unitSlack d A B U V G a b c e / D := by
  unfold unitSlack
  ring

theorem unitSlack_nonneg (d : ℕ) (hd : 2 ≤ d) (a b c e : ℕ) :
    0 ≤ unitSlack d (u d - 1) (v d - 1) (u d) (v d) (unitPres d) a b c e := by
  have cert := unitCertificate d hd
  have hD := denominator_pos d
  have hU : 0 ≤ centerNumerator d := hD.le.trans (sub_nonneg.mp cert.center_pos.le)
  have hV : 0 ≤ leafNumerator d := hD.le.trans (sub_nonneg.mp cert.leaf_pos.le)
  have h := certificate_slack d (by omega) cert hU hV a b c e
  have hu : u d - 1 = (centerNumerator d - unitDenominator d) / unitDenominator d := by
    rw [u, sub_div, div_self hD.ne']
  have hv : v d - 1 = (leafNumerator d - unitDenominator d) / unitDenominator d := by
    rw [v, sub_div, div_self hD.ne']
  rw [hu, hv, u, v, unitPres_eq_div, unitSlack_div]
  exact div_nonneg h hD.le

/-- The unit-weight Pres resource inequality for one leaf group. -/
theorem unit_axis_inequality (d : ℕ) (hd : 2 ≤ d) (a b c e : ℕ) :
    u d * c * ((a : ℝ) / d + b + 1 / d) +
        v d * e * ((a : ℝ) + b + 1) ≤
      (u d - 1) * (a : ℝ)^2 / d + (v d - 1) * (b : ℝ)^2 +
        ((u d - 1) + (v d - 1)) * a * b +
        unitPres d * ((c : ℝ)^2 / d + (e : ℝ)^2 + 2 * (c : ℝ) * e) := by
  have h := unitSlack_nonneg d hd a b c e
  unfold unitSlack at h
  linarith only [h]

/-- The corresponding inequality for the affine intercept. -/
theorem unit_axis_intercept (d : ℕ) (hd : 2 ≤ d) (a b c e : ℕ) :
    u d * (c : ℝ) / d + v d * e ≤
      (u d - 1) * (a : ℝ) / d + (v d - 1) * b +
        unitPres d * ((c : ℝ) / d + e) := by
  have hU := sub_nonneg.mpr (one_le_u d hd)
  have hV := sub_nonneg.mpr (one_le_v d hd)
  have hc := mul_le_mul_of_nonneg_right (u_le_unitPres d hd)
    (show 0 ≤ (c : ℝ) / d by positivity)
  have he := mul_le_mul_of_nonneg_right (v_le_unitPres d hd) (Nat.cast_nonneg e)
  have ha : 0 ≤ (u d - 1) * (a : ℝ) / d := by positivity
  have hb : 0 ≤ (v d - 1) * (b : ℝ) := by positivity
  linear_combination hc + he + ha + hb

end Congestion
