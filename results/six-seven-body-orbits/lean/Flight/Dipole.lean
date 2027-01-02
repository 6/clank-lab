import Flight.Interactions

/-! # Integrated finite-size error for the collapsed binary

Only edges incident to the binary contribute. The same radius and integral
bounds can be used for the escaping third body and the exterior vertices. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {b B R D H : ℝ} {X Y : ℝ → Space}

lemma dipole_cost (p : PairMass) (hα : α = 1)
    (hr : 0 < R) (_hd : 0 ≤ D) (hs : 2*R*D ≤ 1)
    (hx : ∀ t ∈ Icc 0 b, ‖X t‖ ≤ D)
    (hy : ∀ t ∈ Icc 0 b, 1 ≤ R*‖Y t‖)
    (hc : Cost b (fun t => grav (Y t)) H) :
    Cost b (fun t => p.residual (X t) (Y t)) (p.total*(2304*R^2*D^2)*H) := by
  have hp := p.total_pos
  refine hc.mul (by positivity) fun t ht => ?_
  have hy' := hy t ht
  have hu := pos_of_mul_pos_right (zero_lt_one.trans_le hy') hr.le
  have h := p.residual_bound (norm_pos_iff.mp hu) ((hx t ht).trans (by
    apply le_of_mul_le_mul_left _ hr
    linarith))
  rw [hα,show (1:ℝ)+3 = 4 by norm_num,Real.rpow_neg hu.le,Real.rpow_ofNat] at h
  rw [grav_norm,hα,one_mul,one_add_one_eq_two,Real.rpow_neg hu.le,Real.rpow_two]
  refine h.trans ?_
  field_simp
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hx t ht) 2
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hy' 2) (sq_nonneg D)
  nlinarith only [h₁,h₂]

variable {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : ℝ → Config (Fin n)}

lemma defect_cost (hα : α = 1) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hr : 0 < R) (hd : 0 ≤ D) (hs : 2*R*D ≤ 1)
    (hx : ∀ t ∈ Icc 0 b, ‖d.x (q t)‖ ≤ D)
    (hy : ∀ i : Node d, i ≠ .inr false → ∀ t ∈ Icc 0 b,
      1 ≤ R*‖node d hm (q t) i - d.g hm (q t)‖)
    (hc : ∀ i : Node d, i ≠ .inr false →
      Cost b (fun t => grav (node d hm (q t) i - d.g hm (q t))) H)
    (hmass : ∀ i, nodeMass d hm i ≤ B) (i : Node d) :
    Cost b (fun t => ∑ j, defect d hm (q t) i j)
      (Fintype.card (Node d) * (B*(2304*R^2*D^2)*H)) := by
  have hp := (d.mx hm).total_pos
  have hB : (d.mx hm).total ≤ B := hmass (.inr false)
  have hB' := hp.trans_le hB
  refine Cost.sum (w := fun j t => defect d hm (q t) i j) hb fun j => ?_
  have h k hk := dipole_cost (d.mx hm) hα hr hd hs hx (hy k hk) (hc k hk)
  by_cases hij : i = j
  · simp only [defect,hij,↓reduceIte]
    exact Cost.zero b (by positivity)
  by_cases hi : i = .inr false
  · have hj : j ≠ .inr false := fun e => hij (hi.trans e.symm)
    simp only [defect,ite_eq_right hij,ite_eq_left hi]
    refine ((h j hj).smul (nodeMass d hm j / (d.mx hm).total)).mono ?_
    rw [abs_of_pos (div_pos (nodeMass_pos d hm j) hp),←mul_assoc,←mul_assoc,
      div_mul_cancel₀ _ hp.ne']
    have := hmass j
    gcongr
  by_cases hj : j = .inr false
  · simp only [defect,ite_eq_right hij,ite_eq_right hi,ite_eq_left hj]
    exact ((h i hi).dominated (fun t _ => (norm_neg _).le)).mono (by gcongr)
  simp only [defect,ite_eq_right hij,ite_eq_right hi,ite_eq_right hj]
  exact Cost.zero b (by positivity)

end SixSeven.Flight
