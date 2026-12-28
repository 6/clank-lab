import Densities

/-! Exact CDF differences on neighboring clock intervals. -/
namespace Traffic.V2.Offsets
noncomputable section
open Real

variable {γ κ m x y z p τ : ℝ}

/-- Bounds on the left interval using the density at its right endpoint. -/
private theorem cdf_back_bounds (hγ : 0 < γ) (hκ : 0 < κ) (hxy : x ≤ y) :
    (y - x) * exp (-κ * (y - x)) * f γ κ m y ≤ cdf γ κ m y - cdf γ κ m x ∧
    cdf γ κ m y - cdf γ κ m x ≤ (y - x) * exp (γ * (y - x)) * f γ κ m y := by
  have hb (u : ℝ) (hu : x ≤ u) (hu' : u ≤ y) :
      exp (-κ * (y - x)) * f γ κ m y ≤ f γ κ m u ∧
      f γ κ m u ≤ exp (γ * (y - x)) * f γ κ m y := by
    have hv := sub_le_sub_left hu y
    have hf := (f_pos (m := m) (x := y) hγ hκ).le
    have hs := f_sub (m := m) (x := y) hγ hκ (sub_nonneg.mpr hu')
    rw [sub_sub_cancel] at hs
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr hκ.le))) hf) hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hv hγ.le)) hf)⟩
  simpa only [mul_assoc] using cdf_bounds hγ hκ hxy hb

private theorem cdf_forward_bounds (hγ : 0 < γ) (hκ : 0 < κ) (hyz : y ≤ z) :
    (z - y) * exp (-γ * (z - y)) * f γ κ m y ≤ cdf γ κ m z - cdf γ κ m y ∧
    cdf γ κ m z - cdf γ κ m y ≤ (z - y) * exp (κ * (z - y)) * f γ κ m y := by
  have h := cdf_add_bounds (m := m) (x := y) hγ hκ (sub_nonneg.mpr hyz)
  rwa [show y + (z - y) = z by ring] at h

/-- Transport across a shared endpoint of density F. The two exponential
factors combine before linearization. No division by a bin width is needed. -/
private theorem neighbor_loss {s t a b r F M N : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : 0 ≤ F) (hm : 0 ≤ M)
    (hw : s * a ≤ t * b) (hu : M ≤ a * exp (r * a) * F)
    (hl : b * exp (-r * b) * F ≤ N) :
    s * M - t * N ≤ s * (a + b) * r * M := by
  have he : exp (-r * (a + b)) * exp (r * a) = exp (-r * b) := by
    rw [← exp_add]
    congr 1
    ring
  have h : (-r * (a + b) + 1) * (s * M) ≤ t * N := by
    calc
      _ ≤ exp (-r * (a + b)) * (s * M) :=
        mul_le_mul_of_nonneg_right (add_one_le_exp _) (mul_nonneg hs hm)
      _ ≤ exp (-r * (a + b)) * (s * (a * exp (r * a) * F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hs) (exp_pos _).le
      _ = s * a * (exp (-r * (a + b)) * exp (r * a)) * F := by ring
      _ ≤ t * b * exp (-r * b) * F := by
        rw [he]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (exp_pos _).le) hf
      _ = t * (b * exp (-r * b) * F) := by ring
      _ ≤ t * N := mul_le_mul_of_nonneg_left hl ht
  linarith only [h]

private theorem clock_span (hτ : 0 < τ) (htp : τ ≤ p) (hba : y - x ≤ z - y)
    (ha : z - y ≤ 2 * τ / p) : p * (z - y + (y - x)) ≤ 4 * τ := by
  have hp := hτ.trans_le htp
  linarith only [(le_div_iff₀ hp).mp ha, mul_le_mul_of_nonneg_left hba hp.le]

/-- Past the mode the density is decreasing, so there is no loss. -/
theorem neighbor_right (hγ : 0 < γ) (hκ : 0 < κ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hτ : 0 < τ) (htp : τ ≤ p) (hw : p * (z - y) ≤ (p + τ) * (y - x))
    (hm : m ≤ x) :
    p * (cdf γ κ m z - cdf γ κ m y) ≤
      (p + τ) * (cdf γ κ m y - cdf γ κ m x) := by
  have hp := hτ.trans_le htp
  have dec (u v : ℝ) (hu : x ≤ u) (huv : u ≤ v) : f γ κ m v ≤ f γ κ m u := by
    rw [f_right hγ hκ (hm.trans (hu.trans huv)), f_right hγ hκ (hm.trans hu)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_left huv m) hγ.le)) (by positivity)
  have hn := (cdf_bounds hγ hκ hxy
    (fun u hu hu' => ⟨dec u y hu hu', dec x u le_rfl hu⟩)).1
  have hM := (cdf_bounds hγ hκ hyz
    (fun u hu hu' => ⟨dec u z (hxy.trans hu) hu', dec y u hxy hu⟩)).2
  calc
    _ ≤ p * ((z - y) * f γ κ m y) := mul_le_mul_of_nonneg_left hM hp.le
    _ ≤ (p + τ) * ((y - x) * f γ κ m y) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw (f_pos hγ hκ).le
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (add_nonneg hp.le hτ.le)

/-- The excess weighted mass of the later interval at any mode. -/
theorem neighbor_excess (hγ : 0 < γ) (hκ : 0 < κ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hτ : 0 < τ) (htp : τ ≤ p) (hba : y - x ≤ z - y)
    (hw : p * (z - y) ≤ (p + τ) * (y - x)) (ha : z - y ≤ 2 * τ / p) :
    p * (cdf γ κ m z - cdf γ κ m y) - (p + τ) * (cdf γ κ m y - cdf γ κ m x) ≤
      4 * κ * τ * (cdf γ κ m z - cdf γ κ m y) := by
  have hp := hτ.trans_le htp
  have hM := (cdf_diff (m := m) hγ hκ hyz).1
  refine (neighbor_loss hp.le (add_nonneg hp.le hτ.le) (f_pos hγ hκ).le hM hw
    (cdf_forward_bounds hγ hκ hyz).2 (cdf_back_bounds hγ hκ hxy).1).trans ?_
  apply mul_le_mul_of_nonneg_right _ hM
  linarith only [mul_le_mul_of_nonneg_right (clock_span hτ htp hba ha) hκ.le]

/-- The excess mass of the earlier interval at any mode. -/
theorem neighbor_drop (hγ : 0 < γ) (hκ : 0 < κ) (hxy : x ≤ y) (hyz : y ≤ z)
    (hτ : 0 < τ) (htp : τ ≤ p) (hba : y - x ≤ z - y)
    (ha : z - y ≤ 2 * τ / p) :
    (p + τ) * ((cdf γ κ m y - cdf γ κ m x) - (cdf γ κ m z - cdf γ κ m y)) ≤
      8 * γ * τ * (cdf γ κ m y - cdf γ κ m x) := by
  have hs := add_nonneg (hτ.trans_le htp).le hτ.le
  have hN := (cdf_diff (m := m) hγ hκ hxy).1
  have hw := mul_le_mul_of_nonneg_left hba hs
  have hspan : (p + τ) * (y - x + (z - y)) ≤ 8 * τ := by
    have hsum := add_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)
    linarith only [mul_le_mul_of_nonneg_right htp hsum, clock_span hτ htp hba ha]
  rw [mul_sub]
  refine (neighbor_loss hs hs (f_pos hγ hκ).le hN hw
    (cdf_back_bounds hγ hκ hxy).2 (cdf_forward_bounds hγ hκ hyz).1).trans ?_
  apply mul_le_mul_of_nonneg_right _ hN
  linarith only [mul_le_mul_of_nonneg_right hspan hγ.le]

end
end Traffic.V2.Offsets

#print axioms Traffic.V2.Offsets.neighbor_right
#print axioms Traffic.V2.Offsets.neighbor_excess
#print axioms Traffic.V2.Offsets.neighbor_drop
