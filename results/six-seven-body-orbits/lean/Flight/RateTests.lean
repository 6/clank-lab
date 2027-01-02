import Flight.RadialTests

/-! # Domination of the four pointwise tests in a closest chart -/

noncomputable section
namespace SixSeven.Flight.Charge
open NBody Set
open scoped ENNReal

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
  {v C D Q H K : ℝ} {x y : Config (Fin n)}

structure Large (m : Fin n → ℝ) (C K : ℝ) : Prop where
  pos : 0 ≤ K
  drift : 4*(∑ i,m i) ≤ K
  work : 16*(∑ i,m i)^2*C ≤ K
  boundary : 2*C ≤ K
  torque : 5120*(∑ i,m i)*4 ≤ K

omit [Setting] in
lemma large_exists (m : Fin n → ℝ) (C : ℝ) : ∃ K, Large m C K := by
  refine ⟨max (max 0 (4*(∑ i,m i))) (max (16*(∑ i,m i)^2*C)
    (max (2*C) (5120*(∑ i,m i)*4))),?_⟩
  constructor <;> simp [le_max_iff]

lemma spin_price (hv : 0 < v) (hk : Large m C K) (hq : 0 < Q)
    (hs : d.S hm x ≤ 2*s n v) :
    spinRate m (d.S hm x) Q / lam n v ≤ amount n slow K v Q := by
  have h₀ := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hm i).le
  have h₁ : 0 < lam n v := by unfold lam h; positivity
  have h₂ : v^(1-eps n-2*a n) = s n v^2 / lam n v := by
    rw [s,lam_eq n hv,← Real.rpow_mul_natCast hv.le,← Real.rpow_sub hv]
    congr 1; push_cast; ring
  simp only [amount,price,power,h₂,spinRate]
  rw [div_right_comm, mul_div_assoc' K]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ h₁.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk.torque (sq_nonneg _))
  rw [mul_assoc (5120*_) 4,show 4*s n v^2 = (2*s n v)^2 by ring]
  have := d.S_nonneg hm x
  gcongr

def total (H C D K v : ℝ) := allRates d hm H C (allowance d hm C D) K v

theorem rate_tests (hv : 1 ≤ v) (hk : Large m C K)
    (hz : Zone d hm H C v (x,y)) (hQ : Q = separation d hm x)
    (hp : h n v ≤ d.S hm x → ‖d.p hm y‖ ≤ C*v) :
    let G := total d hm H C D K v (x,y) + ENNReal.ofReal (flat n K v)
    ENNReal.ofReal (accelerationRate m Q/v) ≤ G ∧
    ENNReal.ofReal (variationCost m C v Q) ≤ G ∧
    (Q ≤ 2*qScale n v → ENNReal.ofReal (2*(C*v)/qScale n v) ≤ G) ∧
    ((h n v ≤ d.S hm x → d.S hm x*‖d.p hm y‖^2 ≤ D ∨ Q*‖d.p hm y‖ ≤ v^(0.32:ℝ)) →
      ENNReal.ofReal (spinRate m (d.S hm x) Q/lam n v) ≤ G) := by
  have hv₀ := zero_lt_one.trans_le hv
  have hq : qScale n v ≤ Q := hQ.symm ▸ (le_separation d hm).mpr
    ⟨qScale_le_one n hv,hz.2.2.2.2.1⟩
  have h₀ : 0 < qScale n v := Real.rpow_pos_of_pos hv₀ _
  have hQ₀ := h₀.trans_le hq
  have hs := hz.2.2.2.1
  have hb := zero_le_one.trans (allowance_one d hm C D)
  have h₁ := charged d hm drift hv₀ hk.pos hb hz hq (by change separation d hm x ≤ _; linarith)
    (Or.inl hQ.ge) (or_iff_not_imp_left.mpr fun h =>
      capped_radial d hm D drift (Or.inl rfl) hv₀ hs (hp (le_of_not_ge h)) Q) (by simp)
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) h₁,le_trans (ENNReal.ofReal_le_ofReal ?_) h₁,?_,?_⟩
  · simp only [amount,price,power,Real.rpow_neg_one,accelerationRate]
    rw [div_right_comm,← div_eq_mul_inv]
    gcongr
    exact hk.drift
  · simp only [amount,price,power,Real.rpow_neg_one,variationCost]
    rw [← div_eq_mul_inv,div_div]
    gcongr
    exact hk.work
  · intro hq'
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (charged d hm boundary hv₀ hk.pos hb hz
      (le_refl (qScale n v)) (hQ.ge.trans hq') (Or.inr rfl) (or_iff_not_imp_left.mpr fun h =>
        capped_radial d hm D boundary (Or.inr rfl) hv₀ hs (hp (le_of_not_ge h)) _) (by simp))
    simp only [amount,price,power,Real.rpow_one,pow_one]
    rw [← mul_assoc]
    gcongr
    exact hk.boundary
  intro ht
  refine le_trans (ENNReal.ofReal_le_ofReal (spin_price d hm hv₀ hk hQ₀ hs)) ?_
  by_cases h : h n v ≤ d.S hm x
  · rcases ht h with hl|hf
    · exact charged d hm slow hv₀ hk.pos hb hz hq (by change separation d hm x ≤ _; linarith)
        (Or.inl hQ.ge) (Or.inr (slow_radial d hm C Q hl v)) (by simp)
    exact charged d hm fast hv₀ hk.pos hb hz hq (by change separation d hm x ≤ _; linarith)
      (Or.inl hQ.ge) (Or.inr (fast_radial d hm C D hv₀ hQ₀ hs hf)) (by simp)
  exact charged d hm slow hv₀ hk.pos hb hz hq (by change separation d hm x ≤ _; linarith)
    (Or.inl hQ.ge) (Or.inl (le_of_not_ge h)) (by simp)

end SixSeven.Flight.Charge
