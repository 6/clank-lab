import Interval


open Complex Graham.Axes Graham.Germs
open scoped ComplexConjugate
namespace Graham

/-- Includes the two endpoints where the chord collapses. -/
theorem two_units {E : Subfield ℂ} (e : Closed E) {δ t : ℝ}
    (hd : (δ:ℂ) ∈ E) (ht : (t:ℂ) ∈ E) (pos : 0 < δ) (small : |t| ≤ 2*δ) :
    ∃ u v, UnitIn E u ∧ UnitIn E v ∧ (t:ℂ) = δ * (u+v) := by
  let x := t / (2*δ)
  have xe : (x:ℂ) ∈ E := by
    unfold x; push_cast
    exact E.div_mem ht (E.mul_mem (by exact_mod_cast natCast_mem E 2) hd)
  have hx : |x| ≤ 1 := by
    rw [show x = _ from rfl,abs_div,abs_of_pos (show 0 < 2*δ by positivity),div_le_one
      (by positivity)]; exact small
  obtain ⟨u,hu,hr⟩ : ∃ u, UnitIn E u ∧ u.re = x := by
    rcases hx.eq_or_lt with h|h
    · exact ⟨x,⟨xe,by simpa using h⟩,rfl⟩
    exact direction e _ xe h
  refine ⟨u,conj u,hu,⟨e.star hu.1,by simpa using hu.2⟩,?_⟩
  rw [add_conj,hr,← ofReal_mul]
  congr 1
  unfold x
  field_simp

/-- Equality of moduli for the three-term replacement. -/
theorem radial {A B : ℝ} (ha : 0 < A) (hb : 0 < B) {u : ℂ} (h : ‖u‖ = 1) :
    let L : ℂ := Real.sqrt (A*B)
    ‖(A:ℂ) - B*u^2‖ = ‖-L + (A-B:ℂ)*u + L*u^2‖ := by
  have sq : (Real.sqrt (A*B):ℂ)^2 = A*B := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity),ofReal_mul]
  have cmp : ∀ x y : ℂ, x*conj x = y*conj y → ‖x‖ = ‖y‖ := by
    intro x y hxy
    rw [mul_conj,mul_conj,normSq_eq_norm_sq,normSq_eq_norm_sq,ofReal_inj] at hxy
    exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp hxy
  dsimp
  apply cmp
  simp only [map_sub,map_mul,map_pow,map_add,map_neg,conj_ofReal]
  let L : ℂ := Real.sqrt (A*B)
  have t : u * conj u = 1 := by rw [mul_conj,normSq_eq_norm_sq,h]; norm_num
  linear_combination (u^2 + (conj u)^2 - 2) * sq +
    ((B:ℂ)^2 * (u*conj u + 1) - ((A:ℂ)-B)^2 -
      L*((A:ℂ)-B)*(u+conj u) - L^2*(u*conj u+1)) * t

/-- Norm in the square-of-the-average identity. -/
theorem doubled_real {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1 + u ^ (-2:ℤ)‖ = 2 * |u.re| := by
  rw [← one_mul ‖_‖,← hu,← norm_mul, show u * (1 + u ^ (-2:ℤ)) = u + conj u by
    rw [← inv_eq_conj hu, mul_add,mul_one,show (-2:ℤ) = -1 + -1 by decide,
      zpow_add₀ (norm_ne_zero_iff.mp (by rw [hu]; norm_num)),zpow_neg_one,← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; norm_num)),one_mul]]
  rw [add_conj,norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

#print axioms two_units
#print axioms radial
#print axioms doubled_real
end Graham
