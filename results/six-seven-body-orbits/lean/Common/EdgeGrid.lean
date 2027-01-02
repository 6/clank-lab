import Common.EdgeScale

noncomputable section
namespace SixSeven.Edge
open NBody Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 3072
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

lemma line {U P R : ℝ} {x p : Space} (hu : 0 < U) (hp : 0 < P) (hr : 0 < R)
    (he : (x,p) ∈ edgeSet U P R) (hx : U/2 < ‖x‖) :
    ∃ t : ℝ, |t| ≤ 2*P/U ∧ ‖p - t • x‖ ≤ 2*R/U := by
  have h : 0 < ‖x‖ := by linarith
  let t : ℝ := ⟪p,x⟫ / ‖x‖^2
  let y := p - t • x
  refine ⟨t,?_,?_⟩
  · have h₁ : |⟪p,x⟫| ≤ P * ‖x‖ :=
      (abs_real_inner_le_norm p x).trans (mul_le_mul_of_nonneg_right he.2.1 h.le)
    rw [show |t| = |⟪p,x⟫| / ‖x‖^2 by unfold t; rw [abs_div,abs_of_nonneg (sq_nonneg ‖x‖)]]
    apply (div_le_div_of_nonneg_right h₁ (sq_nonneg _)).trans
    field_simp
    linarith
  · change ‖y‖ ≤ _
    by_cases hy : ‖y‖ = 0
    · rw [hy]; positivity
    have hy' := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    have hxy : ⟪x,y⟫ = 0 := by
      rw [show y = p - t • x from rfl,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,real_inner_comm p x]
      unfold t
      rw [div_mul_cancel₀ _ (by positivity), sub_self]
    have hpy : ⟪p,y⟫ = ‖y‖^2 := by
      conv_lhs => lhs; rw [show p = y + t • x by simp [y]]
      rw [inner_add_left,real_inner_smul_left,hxy,real_inner_self_eq_norm_sq]
      ring
    have hw := he.2.2 (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
      (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ h.ne'])
      (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hy])
    have hw' : wedge x p (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) = ‖x‖ * ‖y‖ := by
      simp only [wedge,real_inner_smul_right,real_inner_self_eq_norm_sq,hxy,hpy,mul_zero,zero_mul,
        sub_zero]
      field_simp
    change |wedge x p _ _| ≤ _ at hw
    rw [hw', abs_of_pos (mul_pos h hy')] at hw
    rw [le_div_iff₀ hu]
    nlinarith

omit [Setting] in
lemma mesh {T s : ℝ} (ht : 0 < T) (hs : 0 < s) :
    ∃ (N : ℕ) (f : ℕ → ℝ), (N : ℝ) ≤ 2*T/s + 1 ∧
      ∀ t : ℝ, |t| ≤ T → ∃ n ∈ Finset.range N, |t - f n| ≤ s := by
  refine ⟨⌊2*T/s⌋₊+1,fun n => n*s - T,?_,fun t h => ?_⟩
  · push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2*T/s)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  let n := ⌊(t+T)/s⌋₊
  have h₃ : (n:ℝ) ≤ (t+T)/s := Nat.floor_le (by apply div_nonneg <;> linarith)
  have h₄ : (t+T)/s < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith) hs.le))), ?_⟩
  rw [le_div_iff₀ hs] at h₃
  rw [div_lt_iff₀ hs] at h₄
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma grid {U P R : ℝ} (hu : 0 < U) (hp : 0 < P) (hr : 0 < R) (h : R ≤ U*P) :
    ∃ (N : ℕ) (f : ℕ → ℝ), (N : ℝ) ≤ 5*(U*P)/R ∧
      ∀ z ∈ edgeSet U P R, U/2 < ‖z.1‖ →
        ∃ n ∈ Finset.range N, ‖z.2 - f n • z.1‖ ≤ 3*R/U := by
  obtain ⟨N,f,hN,hf⟩ := mesh (T := 2*P/U) (s := R/U^2) (by positivity) (by positivity)
  refine ⟨N,f,hN.trans ?_,fun z hz hx => ?_⟩
  · field_simp
    linarith
  obtain ⟨t,ht,hy⟩ := line hu hp hr hz hx
  obtain ⟨n,hn,hs⟩ := hf t ht
  refine ⟨n,hn,?_⟩
  rw [show z.2 - f n • z.1 = z.2 - t • z.1 + (t - f n) • z.1 by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add hy (mul_le_mul hs hz.1 (norm_nonneg _) (by positivity))).trans
  field_simp
  linarith

end SixSeven.Edge
