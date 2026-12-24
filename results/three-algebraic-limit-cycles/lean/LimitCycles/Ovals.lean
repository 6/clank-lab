import LimitCycles.Box
import LimitCycles.Cert1
import LimitCycles.Cert1b
import LimitCycles.Cert2
import LimitCycles.Cert3

/-! The three ovals. -/

open MvPolynomial

namespace AlgebraicLimitCycles

noncomputable def w1 : MvPolynomial (Fin 2) ℝ :=
  C (1563 / 250) * X 1 ^ 1 + C (-(881 / 125)) * X 1 ^ 2 + C (-(7443 / 1000)) * X 1 ^ 3 + C (-(5167 / 250)) * X 0 ^ 1 + C (2817 / 1000) * X 0 ^ 1 * X 1 ^ 1 + C (-(121 / 50)) * X 0 ^ 1 * X 1 ^ 2 + C (-(6879 / 500)) * X 0 ^ 2 + C (-(3921 / 1000)) * X 0 ^ 2 * X 1 ^ 1 + C (-(5083 / 1000)) * X 0 ^ 3

theorem w1_u (u v : ℝ) : eval ![u, v] (pderiv 0 w1) = (-(5167 / 250)) + (2817 / 1000) * v + (-(121 / 50)) * v ^ 2 + (-(6879 / 250)) * u + (-(3921 / 500)) * u * v + (-(15249 / 1000)) * u ^ 2 := by
  simp [w1, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem w1_v (u v : ℝ) : eval ![u, v] (pderiv 1 w1) = (1563 / 250) + (-(1762 / 125)) * v + (-(22329 / 1000)) * v ^ 2 + (2817 / 1000) * u + (-(121 / 25)) * u * v + (-(3921 / 1000)) * u ^ 2 := by
  simp [w1, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

noncomputable def B1 : BoxData (-(171 / 20)) (101 / 20) (417 / 1000) (-(51 / 1000)) (9 / 200) where
  rx_pos := by norm_num
  ry_pos := by norm_num
  u₀ := (-(108 / 125))
  v₀ := (149 / 1000)
  hu₀ := by norm_num
  hv₀ := by norm_num
  s := (-(1))
  right := Oval1.right
  left := Oval1.left
  top := Oval1.top
  bottom := Oval1.bottom
  centre := by unfold fR; norm_num
  turn := by
    intro u v hu hv h
    have e1 : ((-(171 / 20)) + (101 / 20) * (-(108 / 125)) : ℝ) = (-(32283 / 2500)) := by norm_num
    have e2 : ((417 / 1000) + (-(51 / 1000)) * ((101 / 20) * (-(108 / 125))) + (9 / 200) * (149 / 1000) : ℝ) = (3231141 / 5000000) := by norm_num
    rw [e1, e2]
    exact Oval1.turn u v hu hv h
  σ := (-(1))
  side := by
    intro u v hu hv
    have hu' := abs_le.1 ((sq_le_one_iff_abs_le_one u).1 hu)
    have hv' := abs_le.1 ((sq_le_one_iff_abs_le_one v).1 hv)
    have hx : 0 < ((-(171 / 20)) + (101 / 20) * u) ^ 2 - 1 := by nlinarith [hu'.1, hu'.2]
    have hy : 0 < ((417 / 1000) + (-(51 / 1000)) * ((101 / 20) * u) + (9 / 200) * v) := by linarith [hu'.1, hu'.2, hv'.1, hv'.2]
    nlinarith [mul_pos hx hy]
  w := w1
  positive := by
    intro u v hu hv h
    rw [w1_u, w1_v]
    exact Oval1.positive u v hu hv h

noncomputable def w2 : MvPolynomial (Fin 2) ℝ :=
  C (-(21 / 500)) * X 1 ^ 1 + C (-(8603 / 500)) * X 1 ^ 2 + C (1303 / 500) * X 1 ^ 3 + C (3443 / 500) * X 0 ^ 1 + C (-(12463 / 500)) * X 0 ^ 1 * X 1 ^ 1 + C (2651 / 1000) * X 0 ^ 1 * X 1 ^ 2 + C (-(17599 / 1000)) * X 0 ^ 2 + C (2483 / 200) * X 0 ^ 2 * X 1 ^ 1 + C (1911 / 1000) * X 0 ^ 3

theorem w2_u (u v : ℝ) : eval ![u, v] (pderiv 0 w2) = (3443 / 500) + (-(12463 / 500)) * v + (2651 / 1000) * v ^ 2 + (-(17599 / 500)) * u + (2483 / 100) * u * v + (5733 / 1000) * u ^ 2 := by
  simp [w2, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem w2_v (u v : ℝ) : eval ![u, v] (pderiv 1 w2) = (-(21 / 500)) + (-(8603 / 250)) * v + (3909 / 500) * v ^ 2 + (-(12463 / 500)) * u + (2651 / 500) * u * v + (2483 / 200) * u ^ 2 := by
  simp [w2, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

noncomputable def B2 : BoxData (-(327 / 400)) (71 / 400) (-(27 / 200)) 0 (1 / 8) where
  rx_pos := by norm_num
  ry_pos := by norm_num
  u₀ := (3759 / 5000)
  v₀ := (-(2151 / 2500))
  hu₀ := by norm_num
  hv₀ := by norm_num
  s := (-(1))
  right := Oval2.right
  left := Oval2.left
  top := Oval2.top
  bottom := Oval2.bottom
  centre := by unfold fR; norm_num
  turn := by
    intro u v hu hv h
    have e1 : ((-(327 / 400)) + (71 / 400) * (3759 / 5000) : ℝ) = (-(1368111 / 2000000)) := by norm_num
    have e2 : ((-(27 / 200)) + 0 * ((71 / 400) * (3759 / 5000)) + (1 / 8) * (-(2151 / 2500)) : ℝ) = (-(4851 / 20000)) := by norm_num
    rw [e1, e2]
    exact Oval2.turn u v hu hv h
  σ := (-(1))
  side := by
    intro u v hu hv
    have hu' := abs_le.1 ((sq_le_one_iff_abs_le_one u).1 hu)
    have hv' := abs_le.1 ((sq_le_one_iff_abs_le_one v).1 hv)
    have hx : ((-(327 / 400)) + (71 / 400) * u) ^ 2 - 1 < 0 := by nlinarith [hu'.1, hu'.2]
    have hy : ((-(27 / 200)) + 0 * ((71 / 400) * u) + (1 / 8) * v) < 0 := by linarith [hu'.1, hu'.2, hv'.1, hv'.2]
    nlinarith [mul_pos_of_neg_of_neg hx hy]
  w := w2
  positive := by
    intro u v hu hv h
    rw [w2_u, w2_v]
    exact Oval2.positive u v hu hv h

noncomputable def w3 : MvPolynomial (Fin 2) ℝ :=
  C (-(2537 / 1000)) * X 1 ^ 1 + C (143 / 125) * X 1 ^ 2 + C (-(2173 / 1000)) * X 0 ^ 1 + C (839 / 1000) * X 0 ^ 1 * X 1 ^ 1 + C (111 / 250) * X 0 ^ 2

theorem w3_u (u v : ℝ) : eval ![u, v] (pderiv 0 w3) = (-(2173 / 1000)) + (839 / 1000) * v + (111 / 125) * u := by
  simp [w3, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

theorem w3_v (u v : ℝ) : eval ![u, v] (pderiv 1 w3) = (-(2537 / 1000)) + (286 / 125) * v + (839 / 1000) * u := by
  simp [w3, pderiv_X, Derivation.leibniz, Derivation.leibniz_pow]
  ring

noncomputable def B3 : BoxData (33 / 40) (31 / 200) (27 / 200) 0 (23 / 200) where
  rx_pos := by norm_num
  ry_pos := by norm_num
  u₀ := (-(1071 / 5000))
  v₀ := (7807 / 10000)
  hu₀ := by norm_num
  hv₀ := by norm_num
  s := 1
  right := Oval3.right
  left := Oval3.left
  top := Oval3.top
  bottom := Oval3.bottom
  centre := by unfold fR; norm_num
  turn := by
    intro u v hu hv h
    have e1 : ((33 / 40) + (31 / 200) * (-(1071 / 5000)) : ℝ) = (791799 / 1000000) := by norm_num
    have e2 : ((27 / 200) + 0 * ((31 / 200) * (-(1071 / 5000))) + (23 / 200) * (7807 / 10000) : ℝ) = (449561 / 2000000) := by norm_num
    rw [e1, e2]
    exact Oval3.turn u v hu hv h
  σ := 1
  side := by
    intro u v hu hv
    have hu' := abs_le.1 ((sq_le_one_iff_abs_le_one u).1 hu)
    have hv' := abs_le.1 ((sq_le_one_iff_abs_le_one v).1 hv)
    have hx : ((33 / 40) + (31 / 200) * u) ^ 2 - 1 < 0 := by nlinarith [hu'.1, hu'.2]
    have hy : 0 < ((27 / 200) + 0 * ((31 / 200) * u) + (23 / 200) * v) := by linarith [hu'.1, hu'.2, hv'.1, hv'.2]
    nlinarith [mul_neg_of_neg_of_pos hx hy]
  w := w3
  positive := by
    intro u v hu hv h
    rw [w3_u, w3_v]
    exact Oval3.positive u v hu hv h

end AlgebraicLimitCycles
