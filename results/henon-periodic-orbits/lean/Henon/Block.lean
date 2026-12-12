import Henon.Basic

/-!
# The block lemma (the paper, Lemma 6)

No angles: the cone is written with `cross`, the growth comes from the decomposition
`|u|² v = (u · v) u + (u × v) u⊥`, and the triangle inequality for sines of angles between lines
comes from the identity `(a × d) |c|² = (a × c)(c · d) + (a · c)(c × d)`.
-/

namespace Henon

open Matrix

/-- Growth of a vector of the cone around `u` under `P`. -/
theorem cone_growth (P : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) (hu0 : u ≠ 0) {σ A N : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hA : 0 ≤ A) (hAu : A * nrm u ≤ nrm (P *ᵥ u))
    (hN : ∀ w : Fin 2 → ℝ, nrm (P *ᵥ w) ≤ N * nrm w) (hv : |cross u v| ≤ σ * nrm u * nrm v) :
    (A * Real.sqrt (1 - σ ^ 2) - N * σ) * nrm v ≤ nrm (P *ᵥ v) := by
  have hU := nrm_pos hu0
  have hN0 : 0 ≤ N := by
    have := hN e
    rw [nrm_e, mul_one] at this
    exact (nrm_nonneg _).trans this
  set up : Fin 2 → ℝ := ![-u 1, u 0] with hupdef
  have hup : nrm up = nrm u := by
    simp only [nrm, hupdef, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; ring
  have hdec : (nrm u ^ 2) • v = dot u v • u + cross u v • up := by
    rw [nrm_sq]
    ext j; fin_cases j <;> simp [hupdef, dot, cross] <;> ring
  have hPdec : (nrm u ^ 2) • (P *ᵥ v) = dot u v • (P *ᵥ u) + cross u v • (P *ᵥ up) := by
    rw [← mulVec_smul, hdec, mulVec_add, mulVec_smul, mulVec_smul]
  have h1 : |dot u v| * nrm (P *ᵥ u) ≤
      nrm u ^ 2 * nrm (P *ᵥ v) + |cross u v| * nrm (P *ᵥ up) := by
    have key : dot u v • (P *ᵥ u) = (nrm u ^ 2) • (P *ᵥ v) + -(cross u v • (P *ᵥ up)) := by
      rw [hPdec]; abel
    have := nrm_add_le ((nrm u ^ 2) • (P *ᵥ v)) (-(cross u v • (P *ᵥ up)))
    rw [← key, nrm_neg, nrm_smul, nrm_smul, nrm_smul, abs_of_nonneg (sq_nonneg (nrm u))] at this
    exact this
  have hPup : nrm (P *ᵥ up) ≤ N * nrm u := by rw [← hup]; exact hN up
  have hs2 : 0 ≤ 1 - σ ^ 2 := by nlinarith
  have hd : nrm u * nrm v * Real.sqrt (1 - σ ^ 2) ≤ |dot u v| := by
    have hw : 0 ≤ nrm u * nrm v * Real.sqrt (1 - σ ^ 2) := by
      have := nrm_nonneg v
      positivity
    rw [← sq_le_sq₀ hw (abs_nonneg _), sq_abs, mul_pow, Real.sq_sqrt hs2]
    have hc2 : cross u v ^ 2 ≤ (σ * nrm u * nrm v) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    nlinarith [lagrange u v]
  have e1 := mul_le_mul hd hAu (by have := nrm_nonneg u; positivity) (abs_nonneg _)
  have e2 := mul_le_mul hv hPup (nrm_nonneg _)
    (by have := nrm_nonneg u; have := nrm_nonneg v; positivity)
  have key : nrm u ^ 2 * ((A * Real.sqrt (1 - σ ^ 2) - N * σ) * nrm v) ≤
      nrm u ^ 2 * nrm (P *ᵥ v) := by nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

/-- The block lemma for abstract matrices: `P = Π(i+m, i+m+ℓ)`, `M = Π(i+ℓ, i+ℓ+m)`,
`u = Π(i, i+m) e`, `y = Π(i, i+ℓ) e`. -/
theorem block_core {b σ g A N Gy Ge : ℝ} {m ℓ : ℕ} (P M : Matrix (Fin 2) (Fin 2) ℝ)
    (u y v : Fin 2 → ℝ) (hb0 : 0 < b) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hg : 1 < g)
    (hdetP : |P.det| = b ^ ℓ) (hdetM : |M.det| = b ^ m) (hu0 : u ≠ 0)
    (hPu : P *ᵥ u = M *ᵥ y)
    (hA : 0 < A) (hAu : A * nrm u ≤ nrm (P *ᵥ u)) (hN : ∀ w, nrm (P *ᵥ w) ≤ N * nrm w)
    (hGy : 0 < Gy) (hGyy : Gy * nrm y ≤ nrm (M *ᵥ y)) (hGe : 0 < Ge) (hGee : Ge ≤ nrm (M *ᵥ e))
    (hgB : g ≤ A * Real.sqrt (1 - σ ^ 2) - N * σ)
    (hsum : b ^ ℓ * σ / (A * (A * Real.sqrt (1 - σ ^ 2) - N * σ)) + b ^ m / (Gy * Ge) ≤ σ)
    (hv : v ∈ Cone σ u) : g * nrm v ≤ nrm (P *ᵥ v) ∧ P *ᵥ v ∈ Cone σ (M *ᵥ e) := by
  obtain ⟨hv0, hvc⟩ := hv
  have hgrow := cone_growth P u v hu0 hσ0.le hσ1.le hA.le hAu hN hvc
  set B := A * Real.sqrt (1 - σ ^ 2) - N * σ with hBdef
  have hB0 : 0 < B := by linarith
  have hnv := nrm_pos hv0
  have hg1 : g * nrm v ≤ nrm (P *ᵥ v) := le_trans (mul_le_mul_of_nonneg_right hgB hnv.le) hgrow
  refine ⟨hg1, ?_⟩
  simp only [Cone, Set.mem_setOf_eq]
  refine ⟨?_, ?_⟩
  · intro h
    have h0 : nrm (0 : Fin 2 → ℝ) = 0 := by simp [nrm]
    rw [h, h0] at hg1
    nlinarith [mul_pos (by linarith : (0 : ℝ) < g) hnv]
  have hU := nrm_pos hu0
  have hc0 : 0 < nrm (P *ᵥ u) := lt_of_lt_of_le (mul_pos hA hU) hAu
  have hid : ∀ f c d : Fin 2 → ℝ,
      cross f d * nrm c ^ 2 = cross f c * dot c d + dot f c * cross c d := by
    intro f c d; rw [nrm_sq]; simp only [cross, dot]; ring
  set s1 := b ^ ℓ * σ / (A * B) with hs1def
  set s2 := b ^ m / (Gy * Ge) with hs2def
  have hs1 : b ^ ℓ * σ = s1 * (A * B) := by
    rw [hs1def]; field_simp
  have hs2 : b ^ m = s2 * (Gy * Ge) := by
    rw [hs2def]; field_simp
  have hs1n : 0 ≤ s1 := by positivity
  have hs2n : 0 ≤ s2 := by positivity
  have k1 : |cross (M *ᵥ e) (P *ᵥ u)| ≤ b ^ m * nrm y := by
    rw [hPu, cross_mulVec, abs_mul, hdetM]
    have := abs_cross_le e y
    rw [nrm_e, one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have k2 : |cross (P *ᵥ u) (P *ᵥ v)| ≤ b ^ ℓ * (σ * nrm u * nrm v) := by
    rw [cross_mulVec, abs_mul, hdetP]
    exact mul_le_mul_of_nonneg_left hvc (by positivity)
  have k3 := abs_dot_le (P *ᵥ u) (P *ᵥ v)
  have k4 := abs_dot_le (M *ᵥ e) (P *ᵥ u)
  have hcd : |cross (M *ᵥ e) (P *ᵥ v)| * nrm (P *ᵥ u) ^ 2 ≤
      b ^ m * nrm y * (nrm (P *ᵥ u) * nrm (P *ᵥ v)) +
        nrm (M *ᵥ e) * nrm (P *ᵥ u) * (b ^ ℓ * (σ * nrm u * nrm v)) := by
    have habs : |cross (M *ᵥ e) (P *ᵥ v) * nrm (P *ᵥ u) ^ 2| =
        |cross (M *ᵥ e) (P *ᵥ v)| * nrm (P *ᵥ u) ^ 2 := by
      rw [abs_mul, abs_of_pos (pow_pos hc0 2)]
    rw [← habs, hid _ (P *ᵥ u) _]
    calc _ ≤ |cross (M *ᵥ e) (P *ᵥ u) * dot (P *ᵥ u) (P *ᵥ v)| +
            |dot (M *ᵥ e) (P *ᵥ u) * cross (P *ᵥ u) (P *ᵥ v)| := abs_add_le _ _
      _ = |cross (M *ᵥ e) (P *ᵥ u)| * |dot (P *ᵥ u) (P *ᵥ v)| +
            |dot (M *ᵥ e) (P *ᵥ u)| * |cross (P *ᵥ u) (P *ᵥ v)| := by
          rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add (mul_le_mul k1 k3 (abs_nonneg _) (by have := nrm_nonneg y; positivity))
          (mul_le_mul k4 k2 (abs_nonneg _)
            (by have := nrm_nonneg (M *ᵥ e); have := nrm_nonneg (P *ᵥ u); positivity))
  have hGyy' : Gy * nrm y ≤ nrm (P *ᵥ u) := by rw [hPu]; exact hGyy
  have t1 : b ^ m * nrm y ≤ s2 * nrm (P *ᵥ u) * nrm (M *ᵥ e) := by
    calc b ^ m * nrm y = s2 * (Gy * nrm y) * Ge := by rw [hs2]; ring
      _ ≤ s2 * nrm (P *ᵥ u) * nrm (M *ᵥ e) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGyy' hs2n) hGee hGe.le (by positivity)
  have t2 : b ^ ℓ * (σ * nrm u * nrm v) ≤ s1 * nrm (P *ᵥ u) * nrm (P *ᵥ v) := by
    calc b ^ ℓ * (σ * nrm u * nrm v) = (b ^ ℓ * σ) * nrm u * nrm v := by ring
      _ = s1 * (A * nrm u) * (B * nrm v) := by rw [hs1]; ring
      _ ≤ s1 * nrm (P *ᵥ u) * nrm (P *ᵥ v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAu hs1n) hgrow (by positivity) (by positivity)
  have hnf := nrm_nonneg (M *ᵥ e)
  have hnd := nrm_nonneg (P *ᵥ v)
  have hfin : |cross (M *ᵥ e) (P *ᵥ v)| * nrm (P *ᵥ u) ^ 2 ≤
      (σ * nrm (M *ᵥ e) * nrm (P *ᵥ v)) * nrm (P *ᵥ u) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hsum
      (by positivity : 0 ≤ nrm (M *ᵥ e) * nrm (P *ᵥ v) * nrm (P *ᵥ u) ^ 2)
    nlinarith [mul_le_mul_of_nonneg_right t1
        (by positivity : 0 ≤ nrm (P *ᵥ u) * nrm (P *ᵥ v)),
      mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ nrm (M *ᵥ e) * nrm (P *ᵥ u))]
  exact le_of_mul_le_mul_right hfin (pow_pos hc0 2)

theorem block_lemma' {a b : ℝ} {m : ℕ} {g σ : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hg : 1 < g)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {ℓ : ℕ} {x : ℤ → ℝ} {i : ℤ} (hB : Block a b m g σ ℓ x i)
    {v : Fin 2 → ℝ} (hv : v ∈ Cone σ (uref a b m x (i + (m : ℤ)))) :
    g * nrm v ≤ nrm (Pi a b x (i + (m : ℤ)) ℓ *ᵥ v) ∧
      Pi a b x (i + (m : ℤ)) ℓ *ᵥ v ∈ Cone σ (uref a b m x (i + (m : ℤ) + (ℓ : ℤ))) := by
  obtain ⟨A, N, Gy, Ge, hA, hAu, hN, hGy, hGyy, hGe, hGee, hgB, hsum⟩ := hB
  have hu_def : uref a b m x (i + (m : ℤ)) = Pi a b x i m *ᵥ e := by
    simp only [uref, add_sub_cancel_right]
  have hf_def : uref a b m x (i + (m : ℤ) + (ℓ : ℤ)) = Pi a b x (i + (ℓ : ℤ)) m *ᵥ e := by
    simp only [uref]
    rw [show i + (m : ℤ) + (ℓ : ℤ) - (m : ℤ) = i + ℓ by ring]
  rw [hu_def] at hv
  rw [hf_def]
  have hPu : Pi a b x (i + (m : ℤ)) ℓ *ᵥ (Pi a b x i m *ᵥ e) =
      Pi a b x (i + (ℓ : ℤ)) m *ᵥ (Pi a b x i ℓ *ᵥ e) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Pi_add, ← Pi_add, Nat.add_comm]
  have habs : ∀ k : ℕ, |(-b) ^ k| = b ^ k := fun k => by
    rw [abs_pow, abs_neg, abs_of_pos hb0]
  have hu0 : Pi a b x i m *ᵥ e ≠ 0 := by
    intro h
    have he : e ≠ 0 := fun h' => by
      have := congrFun h' 0
      simp [e] at this
    have : (Pi a b x i m).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨e, he, h⟩
    rw [det_Pi] at this
    exact pow_ne_zero _ (neg_ne_zero.mpr hb0.ne') this
  exact block_core _ _ _ _ v hb0 hσ0 hσ1 hg (by rw [det_Pi, habs]) (by rw [det_Pi, habs]) hu0 hPu
    hA hAu hN hGy hGyy hGe hGee hgB hsum hv

end Henon
