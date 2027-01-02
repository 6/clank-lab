import RankThreshold
import Interfaces
import Tidal

/-!
# Growth of the maximum binding under orbit isolation

For a maximizing pair with separation r and relative speed v, the binding
identity controls both r B and v² r. At high binding this places the pair
strictly inside the isolation radius R = √(c / B), with v r bounded by a
constant times R. The tidal estimate then costs only a factor R⁻² = B / c.
-/

noncomputable section
namespace RankThreshold

variable {n d : ℕ} {m : Fin n → ℝ} {z : State n d} {x : ℝ → State n d} {T : ℝ}

private theorem maximizing_pair_bounds (hm : ∀ k, 0 < m k) (hz : Regular z)
    {i j : Fin n} (heq : binding m z i j = B m z) :
    i ≠ j ∧ ‖z.1 i - z.1 j‖ * B m z ≤ (∑ k, m k) ^ 2 ∧
    ‖z.2 i - z.2 j‖ ^ 2 * ‖z.1 i - z.1 j‖ ≤ 4 * (∑ k, m k) := by
  have hb : 0 < B m z := lt_of_lt_of_le zero_lt_one (one_le_B m z)
  have hij : i ≠ j := by
    rintro rfl
    exact hb.ne' (by simpa [binding] using heq.symm)
  have hr := norm_sub_pos_iff.mpr (hz.ne hij)
  have hi := hm i
  have hj := hm j
  have hM (k : Fin n) : m k ≤ ∑ l, m l :=
    Finset.single_le_sum (f := m) (fun l _ => (hm l).le) (Finset.mem_univ k)
  unfold binding at heq
  refine ⟨hij, ?_, ?_⟩
  · have hpot : B m z ≤ m i * m j / ‖z.1 i - z.1 j‖ :=
      heq.ge.trans (sub_le_self _ (by positivity))
    rw [mul_comm, sq]
    exact ((le_div_iff₀ hr).mp hpot).trans
      (mul_le_mul (hM i) (hM j) hj.le (hi.le.trans (hM i)))
  · have hkin := sub_nonneg.mp (hb.trans_eq heq.symm).le
    calc
      _ ≤ 2 * (m i + m j) := by
        field_simp at hkin
        linarith only [hkin]
      _ ≤ _ := by linarith only [hM i, hM j]

private theorem inside_radius {r b M c R : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hR : 0 < R) (hRb : R ^ 2 * b = c) (hlarge : (M ^ 2) ^ 2 / c < b)
    (hr : r * b ≤ M ^ 2) : r < R := by
  have hsq : (M ^ 2) ^ 2 < (R * b) ^ 2 := calc
    _ < b * c := (div_lt_iff₀ hc).mp hlarge
    _ = (R * b) ^ 2 := by rw [← hRb]; ring
  have hlt := (sq_lt_sq₀ (sq_nonneg M) (mul_pos hR hb).le).mp hsq
  exact lt_of_mul_lt_mul_right (hr.trans_lt hlt) hb.le

private theorem tidal_bound_linear {v r b M c R : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hR : 0 < R) (hRb : R ^ 2 * b = c)
    (hr : 0 ≤ r) (hrb : r * b ≤ M ^ 2) (hv : v ^ 2 * r ≤ 4 * M) :
    M ^ 2 * v * r / R ^ 3 ≤ M ^ 2 * Real.sqrt (4 * M * M ^ 2 / c) / c * b := by
  have hM : 0 ≤ 4 * M := (mul_nonneg (sq_nonneg v) hr).trans hv
  let K := Real.sqrt (4 * M * M ^ 2 / c)
  have hK : K ^ 2 * c = 4 * M * M ^ 2 := by
    rw [show K ^ 2 = 4 * M * M ^ 2 / c from
      Real.sq_sqrt (div_nonneg (mul_nonneg hM (sq_nonneg M)) hc.le)]
    exact div_mul_cancel₀ _ hc.ne'
  have hvr : v * r ≤ K * R := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hR.le)
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = (v ^ 2 * r) * (r * b) := by ring
      _ ≤ 4 * M * M ^ 2 := mul_le_mul hv hrb (mul_nonneg hr hb.le) hM
      _ = (K * R) ^ 2 * b := by rw [← hK, ← hRb]; ring
  apply (div_le_iff₀ (pow_pos hR 3)).mpr
  calc
    _ = M ^ 2 * (v * r) := mul_assoc _ _ _
    _ ≤ M ^ 2 * (K * R) := mul_le_mul_of_nonneg_left hvr (sq_nonneg M)
    _ = M ^ 2 * K / c * b * R ^ 3 := by rw [← hRb]; field_simp

/-- Isolation gives a linear growth bound for the maximum binding.
No kinetic energy bound or lower bound on the closest distance is assumed. -/
theorem bindingGrowth_of_orbitIsolation (_hn : 3 ≤ n) (_hd : 2 ≤ d)
    (hm : ∀ i, 0 < m i) (he : FiniteEnd m z x T) (hiso : OrbitIsolation m x T) :
    BindingGrowth m x T := by
  obtain ⟨c, hc, hiso⟩ := hiso
  let M := ∑ k, m k
  refine bindingGrowth_of_maximizers he (B₀ := (M ^ 2) ^ 2 / c)
    (C := M ^ 2 * Real.sqrt (4 * M * M ^ 2 / c) / c) ?_
  intro t ht hlarge i j hij heq
  have hs := he.2.2.1 t ht
  have hb : 0 < B m (x t) := lt_of_lt_of_le zero_lt_one (one_le_B m (x t))
  let R := Real.sqrt (c / B m (x t))
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos hc hb)
  have hRb : R ^ 2 * B m (x t) = c :=
    (congrArg (· * B m (x t)) (Real.sq_sqrt (div_pos hc hb).le)).trans
      (div_mul_cancel₀ _ hb.ne')
  obtain ⟨_, hrb, hv⟩ := maximizing_pair_bounds hm hs.1 heq
  have hr := inside_radius hb hc hR hRb hlarge hrb
  have hother (k l : Fin n) (hkl : k ≠ l) (h₁ : (k,l) ≠ (i,j)) (h₂ : (k,l) ≠ (j,i)) :
      R ≤ ‖(x t).1 k - (x t).1 l‖ := by
    have h := hiso t ht i j k l hij hkl h₁ h₂
    rw [← hRb] at h
    have hmax := le_of_sq_le_sq (le_of_mul_le_mul_right h hb)
      (le_max_of_le_left (norm_nonneg _))
    exact (le_max_iff.mp hmax).resolve_left hr.not_ge
  constructor
  · intro k l hkl
    obtain ⟨hne, hrb', _⟩ := maximizing_pair_bounds hm hs.1 hkl
    by_contra h
    obtain ⟨h₁, h₂⟩ := not_or.mp h
    exact (inside_radius hb hc hR hRb hlarge hrb').not_ge
      (hother k l hne (fun e => h₁ (Prod.mk.inj e)) (fun e => h₂ (Prod.mk.inj e)))
  · refine ⟨_, (hasDerivAt_binding hm hs hij).differentiableAt.hasDerivAt, ?_⟩
    refine (abs_deriv_binding_le hm hs hij hR ?_).trans
      (tidal_bound_linear hb hc hR hRb (norm_nonneg _) hrb hv)
    intro k hki hkj
    exact ⟨hother k i hki (by simp [hki]) (by simp [hkj]),
      hother k j hkj (by simp [hki]) (by simp [hkj])⟩

#print axioms bindingGrowth_of_orbitIsolation

end RankThreshold
