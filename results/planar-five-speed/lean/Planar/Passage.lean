import Planar.Invariants

/-! A high speed forces a short distance at the very same witness.
The constants are written with arbitrary positive mass bounds. -/
set_option autoImplicit false
open Set Finset
noncomputable section
namespace Planar
variable (S : System) {m₀ m₁ : ℝ} (lo : ∀ i, m₀ ≤ S.m i)
  (hi : ∀ i, S.m i ≤ m₁)

include lo in
theorem kinetic_lower (v : Five) (i : Fin 5) :
    m₀ * radius (v i) ^ 2 ≤ 2 * Energy.K S.m v := by
  unfold radius Energy.K
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), ← mul_assoc,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (lo i) (by positivity))
  apply single_le_sum _ (mem_univ i)
  exact fun j _ => mul_nonneg (S.positive j).le (by positivity)

include hi in
theorem potential_upper (x : Five) {r : ℝ} (hr : 0 < r)
    (hg : ∀ i j, i < j → r ≤ radius (x i - x j)) :
    Energy.U S.m S.α x ≤ 25 * m₁ ^ 2 * r ^ (-S.α) := by
  have b : ∀ i j, i < j →
      S.m i * S.m j * Energy.radius (x i - x j) ^ (-S.α) ≤
        m₁ ^ 2 * r ^ (-S.α) := by
    intro i j h
    have e := S.positive i
    have f := S.positive j
    have mn := e.trans_le (hi i)
    have d : r ≤ Energy.radius (x i - x j) := hg i j h
    rw [sq]
    exact mul_le_mul (mul_le_mul (hi i) (hi j) f.le mn.le)
      (Real.rpow_le_rpow_of_nonpos hr d (neg_nonpos.mpr S.pos.le))
      (Real.rpow_nonneg (hr.le.trans d) _) (by positivity)
  calc
    _ ≤ ∑ _i : Fin 5, ∑ _j : Fin 5, m₁ ^ 2 * r ^ (-S.α) := by
      unfold Energy.U
      refine sum_le_sum fun i _ => ?_
      rw [sum_filter]
      refine sum_le_sum fun j _ => ?_
      split
      · exact b i j ‹_›
      · positivity
    _ = _ := by simp; ring

include lo hi in
theorem burst_short {p : Phase} {W C : ℝ} (hit : burst S W p)
    (hm : 0 < m₀) (hw : 0 < W) (hc : 0 < C)
    (small : 100 * m₁ ^ 2 * C ^ (-S.α) ≤ m₀)
    (high : 4 * energy S p ≤ m₀ * W ^ 2) :
    ∃ (x v : ℝ → Five) (t a b : ℝ), |t| ≤ S.T ∧ 0 ∈ Ioo a b ∧ t ∈ Ioo a b ∧
      x 0 = lift S p.1 ∧ v 0 = lift S p.2 ∧ (∃ i, W < radius (v t i)) ∧
      Energy.Ordinary S.m S.α (Ioo a b) x v ∧
      ∃ i j, i < j ∧ radius (x t i - x t j) < C * W ^ (-2 / S.α) := by
  obtain ⟨x,v,t,a,b,hT,h₀,ht,hx,hv,⟨i,hs⟩,ord,h⟩ := burst_conserved S hit
  refine ⟨x,v,t,a,b,hT,h₀,ht,hx,hv,⟨i,hs⟩,ord,?_⟩
  by_contra! hg
  have pot := potential_upper S hi (x t) (by positivity : 0 < C * W ^ (-2 / S.α)) hg
  have e := S.pos
  rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hw.le,
      show -2 / S.α * -S.α = (2:ℕ) by push_cast; field_simp,
      Real.rpow_natCast] at pot
  have kin := kinetic_lower S lo (v t) i
  have lt : m₀ * W ^ 2 < m₀ * radius (v t i) ^ 2 :=
    mul_lt_mul_of_pos_left (by nlinarith) hm
  have eq := (h t ht).1
  unfold Energy.H at eq
  linarith [mul_le_mul_of_nonneg_right small (sq_nonneg W)]

end Planar
