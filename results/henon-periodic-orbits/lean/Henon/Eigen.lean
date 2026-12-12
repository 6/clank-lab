import Henon.Basic

/-!
# Eigenvectors in a cone, and eigenvalues of powers of a 2 × 2 matrix

* `cone_eigen`: a matrix that maps the cone `Cone σ u` (with `0 < σ < 1`, `u ≠ 0`) into itself has a
  real eigenvector in it (intermediate value theorem on the slopes `s` of `u + s u⊥`).
* `eig_root`: a real eigenvalue is a root of `X² − tr X + det`.
* `pow_eig`: if `M^q` has a real eigenvalue `Λ` with `|Λ| > 1` and `|det M| < 1`, then `M` has real
  eigenvalues `l₁`, `l₂` with `l₁^q = Λ` and `|l₂| < 1`. A complex pair is excluded with the
  quadratic form `w ↦ w × M w`, which is definite when the discriminant is negative and is
  multiplied by `det M` under `M`.
-/

namespace Henon

open Matrix Polynomial

theorem decomp (u w : Fin 2 → ℝ) :
    (nrm u ^ 2) • w = dot u w • u + cross u w • ![-u 1, u 0] := by
  rw [nrm_sq]; ext j; fin_cases j <;> simp [dot, cross] <;> ring

theorem mem_cone_iff_sq {σ : ℝ} (hσ : 0 ≤ σ) (u w : Fin 2 → ℝ) :
    w ∈ Cone σ u ↔ w ≠ 0 ∧ cross u w ^ 2 ≤ σ ^ 2 * nrm u ^ 2 * nrm w ^ 2 := by
  have h0 : 0 ≤ σ * nrm u * nrm w := by
    have := nrm_nonneg u; have := nrm_nonneg w; positivity
  show (w ≠ 0 ∧ |cross u w| ≤ σ * nrm u * nrm w) ↔ _
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, ?_⟩
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs, mul_pow, mul_pow] at this
  · rintro ⟨hw, h⟩
    refine ⟨hw, abs_le_of_sq_le_sq ?_ h0⟩
    rw [mul_pow, mul_pow]; exact h

theorem eig_root (T : Matrix (Fin 2) (Fin 2) ℝ) {w : Fin 2 → ℝ} (hw : w ≠ 0) {Λ : ℝ}
    (h : T *ᵥ w = Λ • w) : Λ ^ 2 - T.trace * Λ + T.det = 0 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e0 e1
  rw [trace_fin_two, det_fin_two]
  have k0 : (Λ ^ 2 - (T 0 0 + T 1 1) * Λ + (T 0 0 * T 1 1 - T 0 1 * T 1 0)) * w 0 = 0 := by
    linear_combination (-(Λ - T 1 1)) * e0 - T 0 1 * e1
  have k1 : (Λ ^ 2 - (T 0 0 + T 1 1) * Λ + (T 0 0 * T 1 1 - T 0 1 * T 1 0)) * w 1 = 0 := by
    linear_combination (-(Λ - T 0 0)) * e1 - T 1 0 * e0
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro h1; apply hw; ext j; fin_cases j <;> simp [h0, h1]
    exact (mul_eq_zero.mp k1).resolve_right h1
  · exact (mul_eq_zero.mp k0).resolve_right h0

theorem cone_eigen (T : Matrix (Fin 2) (Fin 2) ℝ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {u : Fin 2 → ℝ} (hu : u ≠ 0) (hT : ∀ w ∈ Cone σ u, T *ᵥ w ∈ Cone σ u) :
    ∃ w ∈ Cone σ u, ∃ Λ : ℝ, T *ᵥ w = Λ • w := by
  have hU := nrm_pos hu
  have hU2 : 0 < nrm u ^ 2 := by positivity
  have hs2 : 0 < 1 - σ ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - σ ^ 2) ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt hs2.le
  have hsqpos : 0 < Real.sqrt (1 - σ ^ 2) := Real.sqrt_pos.mpr hs2
  obtain ⟨τ, hτ0, hτ2⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ^ 2 * (1 - σ ^ 2) = σ ^ 2 := by
    refine ⟨σ / Real.sqrt (1 - σ ^ 2), div_pos hσ0 hsqpos, ?_⟩
    rw [div_pow, hsq]; field_simp
  have hcrossW : ∀ s : ℝ, cross u (u + s • ![-u 1, u 0]) = s * nrm u ^ 2 := by
    intro s; rw [nrm_sq]; simp [cross]; ring
  have hnrmW : ∀ s : ℝ, nrm (u + s • ![-u 1, u 0]) ^ 2 = (1 + s ^ 2) * nrm u ^ 2 := by
    intro s; rw [nrm_sq, nrm_sq]; simp; ring
  have hWcone : ∀ s : ℝ, s ^ 2 ≤ τ ^ 2 → u + s • ![-u 1, u 0] ∈ Cone σ u := by
    intro s hs
    rw [mem_cone_iff_sq hσ0.le]
    refine ⟨?_, ?_⟩
    · intro h0
      have : nrm (u + s • ![-u 1, u 0]) ^ 2 = 0 := by rw [h0]; simp [nrm]
      rw [hnrmW] at this
      nlinarith [sq_nonneg s]
    · rw [hcrossW, hnrmW]
      have h1 : s ^ 2 * (1 - σ ^ 2) ≤ σ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hs hs2.le; linarith
      have h4 : 0 ≤ nrm u ^ 2 * nrm u ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 h4]
  have hTW : ∀ s : ℝ, T *ᵥ (u + s • ![-u 1, u 0]) = T *ᵥ u + s • (T *ᵥ ![-u 1, u 0]) := by
    intro s; rw [mulVec_add, mulVec_smul]
  have hdotTW : ∀ s : ℝ, dot u (T *ᵥ (u + s • ![-u 1, u 0])) =
      dot u (T *ᵥ u) + s * dot u (T *ᵥ ![-u 1, u 0]) := by
    intro s; rw [hTW]; simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcrossTW : ∀ s : ℝ, cross u (T *ᵥ (u + s • ![-u 1, u 0])) =
      cross u (T *ᵥ u) + s * cross u (T *ᵥ ![-u 1, u 0]) := by
    intro s; rw [hTW]; simp only [cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hprop' : ∀ s : ℝ, s ^ 2 ≤ τ ^ 2 →
      dot u (T *ᵥ u) + s * dot u (T *ᵥ ![-u 1, u 0]) ≠ 0 ∧
        (cross u (T *ᵥ u) + s * cross u (T *ᵥ ![-u 1, u 0])) ^ 2 ≤
          τ ^ 2 * (dot u (T *ᵥ u) + s * dot u (T *ᵥ ![-u 1, u 0])) ^ 2 := by
    intro s hs
    rw [← hdotTW, ← hcrossTW]
    have hc := hT _ (hWcone s hs)
    rw [mem_cone_iff_sq hσ0.le] at hc
    obtain ⟨hne, hle⟩ := hc
    have hlag := lagrange u (T *ᵥ (u + s • ![-u 1, u 0]))
    generalize dot u (T *ᵥ (u + s • ![-u 1, u 0])) = α at hlag ⊢
    generalize cross u (T *ᵥ (u + s • ![-u 1, u 0])) = β at hlag hle ⊢
    have hσl : σ ^ 2 * nrm u ^ 2 * nrm (T *ᵥ (u + s • ![-u 1, u 0])) ^ 2 =
        σ ^ 2 * (α ^ 2 + β ^ 2) := by rw [mul_assoc, hlag]
    have hβ : β ^ 2 * (1 - σ ^ 2) ≤ σ ^ 2 * α ^ 2 := by nlinarith
    constructor
    · intro hα
      rw [hα] at hβ hlag
      have hβ0 : β ^ 2 = 0 := by nlinarith [sq_nonneg β]
      have h' : nrm u ^ 2 * nrm (T *ᵥ (u + s • ![-u 1, u 0])) ^ 2 = 0 := by
        rw [hlag, hβ0]; ring
      have h'' := (mul_eq_zero.mp h').resolve_left hU2.ne'
      exact (nrm_pos hne).ne' ((pow_eq_zero_iff two_ne_zero).mp h'')
    · have e : σ ^ 2 * α ^ 2 = (τ ^ 2 * α ^ 2) * (1 - σ ^ 2) := by
        linear_combination (-α ^ 2) * hτ2
      have : β ^ 2 * (1 - σ ^ 2) ≤ (τ ^ 2 * α ^ 2) * (1 - σ ^ 2) := by linarith
      exact le_of_mul_le_mul_right this hs2
  generalize dot u (T *ᵥ u) = a0 at hprop' hdotTW
  generalize dot u (T *ᵥ ![-u 1, u 0]) = a1 at hprop' hdotTW
  generalize cross u (T *ᵥ u) = b0 at hprop' hcrossTW
  generalize cross u (T *ᵥ ![-u 1, u 0]) = b1 at hprop' hcrossTW
  have hIcc : ∀ s ∈ Set.Icc (-τ) τ, s ^ 2 ≤ τ ^ 2 := fun s hs => sq_le_sq' hs.1 hs.2
  have hcont : ContinuousOn (fun s : ℝ => (b0 + s * b1) / (a0 + s * a1) - s)
      (Set.Icc (-τ) τ) := by
    apply ContinuousOn.sub _ continuousOn_id
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro s hs; exact (hprop' s (hIcc s hs)).1
  have hfabs : ∀ s ∈ Set.Icc (-τ) τ, |(b0 + s * b1) / (a0 + s * a1)| ≤ τ := by
    intro s hs
    obtain ⟨hne, hle⟩ := hprop' s (hIcc s hs)
    apply abs_le_of_sq_le_sq _ hτ0.le
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact hle
  have hmem : (0 : ℝ) ∈ Set.Icc ((b0 + τ * b1) / (a0 + τ * a1) - τ)
      ((b0 + -τ * b1) / (a0 + -τ * a1) - -τ) := by
    have h1 := abs_le.mp (hfabs τ ⟨by linarith, le_refl _⟩)
    have h2 := abs_le.mp (hfabs (-τ) ⟨le_refl _, by linarith⟩)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (by linarith) hcont hmem
  obtain ⟨hne, -⟩ := hprop' s (hIcc s hs)
  have hb : b0 + s * b1 = s * (a0 + s * a1) := by
    simp only at hfs
    rw [sub_eq_zero, div_eq_iff hne] at hfs
    exact hfs
  refine ⟨u + s • ![-u 1, u 0], hWcone s (hIcc s hs), (a0 + s * a1) / nrm u ^ 2, ?_⟩
  have hd := decomp u (T *ᵥ (u + s • ![-u 1, u 0]))
  rw [hdotTW, hcrossTW, hb] at hd
  have key : T *ᵥ (u + s • ![-u 1, u 0]) =
      (nrm u ^ 2)⁻¹ • ((nrm u ^ 2) • (T *ᵥ (u + s • ![-u 1, u 0]))) := by
    rw [smul_smul, inv_mul_cancel₀ hU2.ne', one_smul]
  rw [key, hd]
  ext j
  fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Cayley–Hamilton for 2 × 2 matrices. -/
theorem sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

theorem trace_pow_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) {l₁ l₂ : ℝ} (ht : M.trace = l₁ + l₂)
    (hd : M.det = l₁ * l₂) (k : ℕ) :
    (M ^ k).trace = l₁ ^ k + l₂ ^ k ∧ (M ^ (k + 1)).trace = l₁ ^ (k + 1) + l₂ ^ (k + 1) := by
  induction k with
  | zero => constructor <;> norm_num [ht]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hM : M ^ (k + 1 + 1) = M.trace • M ^ (k + 1) - M.det • M ^ k := by
      rw [pow_add, pow_one, pow_succ, mul_assoc, sq_fin_two, mul_sub, mul_smul_comm,
        mul_smul_comm, mul_one]
    rw [hM, trace_sub, trace_smul, trace_smul, ih.1, ih.2, ht, hd, smul_eq_mul, smul_eq_mul]
    ring

theorem pow_eig (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : |M.det| < 1) {q : ℕ} (hq : 1 ≤ q)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) {Λ : ℝ} (hΛ : 1 < |Λ|) (h : (M ^ q) *ᵥ w = Λ • w) :
    ∃ l₁ l₂ : ℝ, M.charpoly = (X - C l₁) * (X - C l₂) ∧ l₁ ^ q = Λ ∧ |l₂| < 1 := by
  by_cases hdisc : M.trace ^ 2 - 4 * M.det < 0
  · exfalso
    have hQ : ∀ k : ℕ, ∀ v : Fin 2 → ℝ,
        cross (M ^ k *ᵥ v) (M *ᵥ (M ^ k *ᵥ v)) = M.det ^ k * cross v (M *ᵥ v) := by
      intro k
      induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [pow_succ', ← mulVec_mulVec, cross_mulVec, ih, pow_succ]; ring
    have hQw := hQ q w
    rw [h, mulVec_smul] at hQw
    have hsc : cross (Λ • w) (Λ • (M *ᵥ w)) = Λ ^ 2 * cross w (M *ᵥ w) := by
      simp only [cross, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsc] at hQw
    have hQ0 : cross w (M *ᵥ w) ≠ 0 := by
      intro h0
      rw [trace_fin_two, det_fin_two] at hdisc
      simp only [cross, mulVec, dotProduct, Fin.sum_univ_two] at h0
      have hM10 : M 1 0 ≠ 0 := by
        intro h10; rw [h10] at hdisc; nlinarith [sq_nonneg (M 0 0 - M 1 1)]
      have key : (2 * M 1 0 * w 0 + (M 1 1 - M 0 0) * w 1) ^ 2 -
          ((M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) * w 1 ^ 2 = 0 := by
        linear_combination (4 * M 1 0) * h0
      have hw1 : w 1 ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * M 1 0 * w 0 + (M 1 1 - M 0 0) * w 1), sq_nonneg (w 1)]
      have hw1' : w 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp hw1
      rw [hw1'] at key
      have : (M 1 0 * w 0) ^ 2 = 0 := by nlinarith
      have h2 := pow_eq_zero_iff two_ne_zero |>.mp this
      have hw0 : w 0 = 0 := (mul_eq_zero.mp h2).resolve_left hM10
      apply hw; ext j; fin_cases j <;> simp [hw0, hw1']
    have hΛ2 : Λ ^ 2 = M.det ^ q := mul_right_cancel₀ hQ0 hQw
    have h1 : 1 < Λ ^ 2 := (one_lt_sq_iff_one_lt_abs _).mpr hΛ
    have h2 : M.det ^ q ≤ |M.det| ^ q := by rw [← abs_pow]; exact le_abs_self _
    have h3 : |M.det| ^ q < 1 := pow_lt_one₀ (abs_nonneg _) hdet (by omega)
    linarith
  · push_neg at hdisc
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = M.trace ^ 2 - 4 * M.det :=
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt hdisc⟩
    have ht : M.trace = (M.trace + s) / 2 + (M.trace - s) / 2 := by ring
    have hd : M.det = (M.trace + s) / 2 * ((M.trace - s) / 2) := by
      linear_combination (1 / 4) * hs
    have htr := (trace_pow_fin_two M ht hd q).1
    have hdt : (M ^ q).det = ((M.trace + s) / 2) ^ q * ((M.trace - s) / 2) ^ q := by
      rw [det_pow, hd, mul_pow]
    have hroot := eig_root (M ^ q) hw h
    rw [htr, hdt] at hroot
    have hfac : (Λ - ((M.trace + s) / 2) ^ q) * (Λ - ((M.trace - s) / 2) ^ q) = 0 := by
      linear_combination hroot
    have fin : ∀ l₁ l₂ : ℝ, M.charpoly = (X - C l₁) * (X - C l₂) → l₁ * l₂ = M.det →
        l₁ ^ q = Λ → ∃ l₁ l₂ : ℝ, M.charpoly = (X - C l₁) * (X - C l₂) ∧ l₁ ^ q = Λ ∧
          |l₂| < 1 := by
      intro l₁ l₂ hc hp hq'
      refine ⟨l₁, l₂, hc, hq', ?_⟩
      have hl1 : 1 ≤ |l₁| := by
        by_contra hl; push_neg at hl
        have : |l₁| ^ q ≤ 1 := pow_le_one₀ (abs_nonneg _) hl.le
        rw [← abs_pow, hq'] at this; linarith
      have hm : |l₁| * |l₂| = |M.det| := by rw [← abs_mul, hp]
      nlinarith [abs_nonneg l₂]
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact fin _ _ (charpoly_eq_of M _ _ ht hd) hd.symm (sub_eq_zero.mp h1).symm
    · exact fin ((M.trace - s) / 2) ((M.trace + s) / 2)
        (charpoly_eq_of M _ _ (by ring) (by linear_combination (1 / 4) * hs))
        (by linear_combination (-1 / 4) * hs) (sub_eq_zero.mp h1).symm

end Henon
