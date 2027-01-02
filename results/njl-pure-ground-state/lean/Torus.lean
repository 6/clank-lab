import Measures
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! The finite-volume comparison for a single fixed local positive test Z* Z.
The real inner product suffices, including on a complex GNS space. -/

namespace NJL
open Filter Topology
open scoped InnerProductSpace

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def gram (D : ℝ) (a b c : H) : QForm ℝ :=
  ⟨‖a‖^2/D, ‖b‖^2/D, ‖c‖^2/D,
   2*⟪a,b⟫_ℝ/D, 2*⟪a,c⟫_ℝ/D, 2*⟪b,c⟫_ℝ/D⟩

theorem gram_eval (D : ℝ) (a b c : H) (x y z : ℝ) :
    (gram D a b c).at3 x y z = ‖x • a + y • b + z • c‖^2 / D := by
  simp only [gram, QForm.at3, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm a b, real_inner_comm a c,
    real_inner_comm b c, div_eq_mul_inv]
  ring

noncomputable def readTrial (ω : H) (X Z : H →L[ℝ] H) (U : H ≃ₗᵢ[ℝ] H) : ℝ :=
  ‖U (Z (U.symm (X ω)))‖^2 / ‖X ω‖^2

theorem trial_norm (ω v : H) (X : H →L[ℝ] H) (J : H ≃ₗᵢ[ℝ] H)
    (unit : ‖ω‖ = 1) (initial : X ω = ω + v) (flip : J (X ω) = ω - v) :
    1 ≤ ‖X ω‖ := by
  have h := norm_add_le (X ω) (J (X ω))
  rw [J.norm_map, flip, initial, show ω + v + (ω - v) = (2 : ℝ) • ω by rw [two_smul]; abel,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), unit] at h
  rw [initial]
  linarith

theorem trial_sqrt {K ε : ℝ} (ω : H) (X Z : H →L[ℝ] H) (P : H ≃ₗᵢ[ℝ] H)
    (lower : 1 ≤ ‖X ω‖) (bound : ‖X‖ ≤ K) (fixes : P ω = ω)
    (err : ‖P (Z (P.symm (X ω))) - X (P (Z (P.symm ω)))‖ ≤ ε) :
    √(readTrial ω X Z P) ≤ K * √(‖Z ω‖^2) + ε := by
  have inv : P.symm ω = ω := P.injective (by rw [P.apply_symm_apply, fixes])
  rw [inv] at err
  rw [readTrial, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine (div_le_self (norm_nonneg _) lower).trans ?_
  refine (norm_le_norm_sub_add _ (X (P (Z ω)))).trans ?_
  rw [add_comm (K * _)]
  exact add_le_add err ((X.le_of_opNorm_le bound _).trans_eq (by rw [P.norm_map]))
end

/-- GNS data. J flips the order term, A and B implement the two rotations,
and P implements the chosen word. The error is a commutator on ω. -/
def Torus (K h s ε r v₀ vp vm u : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (ω v w : H) (X Z : H →L[ℝ] H) (J A B P : H ≃ₗᵢ[ℝ] H),
    ‖ω‖ = 1 ∧ ‖X‖ ≤ K ∧ X ω = ω + v ∧ J (X ω) = ω - v ∧
    A.symm (X ω) = ω + h • v + s • w ∧ B.symm (X ω) = ω + h • v + (-s) • w ∧
    P ω = ω ∧ ‖P (Z (P.symm (X ω))) - X (P (Z (P.symm ω)))‖ ≤ ε ∧
    r = ‖Z ω‖^2 ∧ v₀ = ‖Z (X ω)‖^2 / ‖X ω‖^2 ∧
    vp = readTrial ω X Z A ∧ vm = readTrial ω X Z B ∧ u = readTrial ω X Z P

theorem torus_bound {K h s ε r v₀ vp vm u : ℝ} (t : Torus K h s ε r v₀ vp vm u) :
    0 ≤ r ∧ 0 ≤ u ∧ √u ≤ K * √r + ε ∧
    ∃ q : QForm ℝ, (∀ x y z, 0 ≤ q.at3 x y z) ∧ K^2 * r ≤ K^4 * q.at3 1 0 0 ∧
      q.at3 1 1 0 = v₀ ∧ q.at3 1 h s = vp ∧ q.at3 1 h (-s) = vm := by
  obtain ⟨H, _, _, ω, v, w, X, Z, J, A, B, P, unit, bound, initial, flip, plus, minus,
    fixes, err, rfl, rfl, rfl, rfl, rfl⟩ := t
  have lower := trial_norm ω v X J unit initial flip
  have upper := X.le_of_opNorm_le bound ω
  rw [unit, mul_one] at upper
  have dpos : 0 < ‖X ω‖^2 := pow_pos (lt_of_lt_of_le zero_lt_one lower) _
  refine ⟨sq_nonneg _, div_nonneg (sq_nonneg _) dpos.le,
    trial_sqrt ω X Z P lower bound fixes err, gram (‖X ω‖^2) (Z ω) (Z v) (Z w), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    rw [gram_eval]
    exact div_nonneg (sq_nonneg _) dpos.le
  · rw [gram_eval, one_smul, zero_smul, zero_smul, add_zero, add_zero, ← mul_div_assoc, le_div_iff₀ dpos]
    calc
      _ ≤ K^2 * ‖Z ω‖^2 * K^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) upper 2)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  · rw [gram_eval, one_smul, one_smul, zero_smul, add_zero, initial, map_add]
  · rw [gram_eval, one_smul, readTrial, A.norm_map, plus, map_add, map_add, map_smul, map_smul]
  · rw [gram_eval, one_smul, readTrial, B.norm_map, minus, map_add, map_add, map_smul, map_smul]

/-- The index here is the growing torus along one common subsequence.
The test, the word and the rotation angle are held fixed. -/
theorem localProbe_of_tori {K h s R V₀ Vp Vm U : ℝ} {ε r v₀ vp vm u : ℕ → ℝ}
    (t : ∀ i, Torus K h s (ε i) (r i) (v₀ i) (vp i) (vm i) (u i))
    (leps : Tendsto ε atTop (𝓝 0)) (lr : Tendsto r atTop (𝓝 R))
    (l0 : Tendsto v₀ atTop (𝓝 V₀)) (lp : Tendsto vp atTop (𝓝 Vp))
    (lm : Tendsto vm atTop (𝓝 Vm)) (lu : Tendsto u atTop (𝓝 U)) :
    LocalProbe h s (K^4) V₀ Vp Vm U := by
  have step i := torus_bound (t i)
  choose q hq using fun i => (step i).2.2.2
  have hr : 0 ≤ R := ge_of_tendsto' lr fun i => (step i).1
  have hu : 0 ≤ U := ge_of_tendsto' lu fun i => (step i).2.1
  have hh : √U ≤ K * √R + 0 := le_of_tendsto_of_tendsto' lu.sqrt
    (((tendsto_const_nhds (x := K)).mul lr.sqrt).add leps) fun i => (step i).2.2.1
  rw [add_zero] at hh
  have cmp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt hu, mul_pow, Real.sq_sqrt hr] at cmp
  refine ⟨q, fun i => K^2 * r i, K^2 * R, fun i => (hq i).1, fun i => (hq i).2.1,
    lim_real.mpr ((tendsto_const_nhds (x := K^2)).mul lr), cmp, ?_, ?_, ?_⟩
  · exact lim_real.mpr (l0.congr' (Eventually.of_forall fun i => (hq i).2.2.1.symm))
  · exact lim_real.mpr (lp.congr' (Eventually.of_forall fun i => (hq i).2.2.2.1.symm))
  · exact lim_real.mpr (lm.congr' (Eventually.of_forall fun i => (hq i).2.2.2.2.symm))

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {N : ℕ} {L D : ℝ}

theorem mean_bounds (ω : H) (X Z : H →L[ℝ] H) (P : H ≃ₗᵢ[ℝ] H)
    (Y : Fin N → H →L[ℝ] H) (S : Finset (Fin N)) (unit : ‖ω‖ = 1)
    (np : 0 < N) (lp : 0 ≤ L) (yb : ∀ j, ‖Y j‖ ≤ L) (zb : ‖Z‖ ≤ D)
    (mean : ∀ x, X x = x + (N : ℝ)⁻¹ • ∑ j, Y j x)
    (away : ∀ j ∉ S, P (Z (P.symm (Y j ω))) = Y j (P (Z (P.symm ω)))) :
    ‖X‖ ≤ 1 + L ∧
    ‖P (Z (P.symm (X ω))) - X (P (Z (P.symm ω)))‖ ≤ (S.card : ℝ) * (2*L*D) / N := by
  have np' : 0 < (N : ℝ) := by exact_mod_cast np
  have dp := (norm_nonneg Z).trans zb
  have yy (j) (x : H) := (Y j).le_of_opNorm_le (yb j) x
  have zz (x : H) : ‖P (Z (P.symm x))‖ ≤ D * ‖x‖ := by
    rw [P.norm_map]
    exact (Z.le_of_opNorm_le zb _).trans_eq (by rw [P.symm.norm_map])
  constructor
  · apply X.opNorm_le_bound (by positivity)
    intro x
    rw [mean]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
    have ub := norm_sum_le_of_le (f := fun j => Y j x)
      (n := fun _ => L * ‖x‖) Finset.univ (fun j _ => yy j x)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at ub
    exact (add_le_add_right (mul_le_mul_of_nonneg_left ub (by positivity : 0 ≤ (N : ℝ)⁻¹))
      ‖x‖).trans_eq (by rw [inv_mul_cancel_left₀ np'.ne', add_mul, one_mul])
  · let c := fun j => P (Z (P.symm (Y j ω))) - Y j (P (Z (P.symm ω)))
    have support : ∑ j ∈ S, c j = ∑ j, c j :=
      Finset.sum_subset (Finset.subset_univ S) fun j _ hj => sub_eq_zero.mpr (away j hj)
    have ub : ‖∑ j ∈ S, c j‖ ≤ ∑ _j ∈ S, 2*L*D := by
      apply norm_sum_le_of_le
      intro j _
      have z := zz ω
      have y := yy j ω
      rw [unit, mul_one] at z y
      apply (norm_sub_le _ _).trans
      exact (add_le_add ((zz _).trans (mul_le_mul_of_nonneg_left y dp))
        ((yy j _).trans (mul_le_mul_of_nonneg_left z lp))).trans_eq (by ring)
    rw [support, Finset.sum_const, nsmul_eq_mul] at ub
    simp only [mean, map_add, map_smul, map_sum, add_sub_add_left_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ub (by positivity)

end

/-- Sites are enumerated by Fin N. S may be a fixed-size superset of the
test support. Only commutation off S on the reference vector is needed. -/
def SiteTorus (N m : ℕ) (L D h s r v₀ vp vm u : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (ω v w : H) (X Z : H →L[ℝ] H) (J A B P : H ≃ₗᵢ[ℝ] H)
    (Y : Fin N → H →L[ℝ] H) (S : Finset (Fin N)),
    ‖ω‖ = 1 ∧ 0 < N ∧ S.card = m ∧ (∀ j, ‖Y j‖ ≤ L) ∧ ‖Z‖ ≤ D ∧
    (∀ x, X x = x + (N : ℝ)⁻¹ • ∑ j, Y j x) ∧
    (∀ j ∉ S, P (Z (P.symm (Y j ω))) = Y j (P (Z (P.symm ω)))) ∧
    X ω = ω + v ∧ J (X ω) = ω - v ∧
    A.symm (X ω) = ω + h • v + s • w ∧ B.symm (X ω) = ω + h • v + (-s) • w ∧
    P ω = ω ∧ r = ‖Z ω‖^2 ∧ v₀ = ‖Z (X ω)‖^2 / ‖X ω‖^2 ∧
    vp = readTrial ω X Z A ∧ vm = readTrial ω X Z B ∧ u = readTrial ω X Z P

theorem SiteTorus.toTorus {N m : ℕ} {L D h s r v₀ vp vm u : ℝ} (lp : 0 ≤ L)
    (t : SiteTorus N m L D h s r v₀ vp vm u) :
    Torus (1+L) h s (m * (2*L*D) / N) r v₀ vp vm u := by
  obtain ⟨H, _, _, ω, v, w, X, Z, J, A, B, P, Y, S, unit, np, rfl, yb, zb, mean, away,
    init, flip, plus, minus, fixes, readings⟩ := t
  obtain ⟨ub, err⟩ := mean_bounds ω X Z P Y S unit np lp yb zb mean away
  exact ⟨H, inferInstance, inferInstance, ω, v, w, X, Z, J, A, B, P, unit, ub, init, flip,
    plus, minus, fixes, err, readings⟩

/-- The common torus subsequence may depend on the fixed test. -/
def SiteLimits (L h s R V₀ Vp Vm U : ℝ) : Prop :=
  ∃ (N : ℕ → ℕ) (m : ℕ) (D : ℝ) (r v₀ vp vm u : ℕ → ℝ),
    Tendsto N atTop atTop ∧
    (∀ i, SiteTorus (N i) m L D h s (r i) (v₀ i) (vp i) (vm i) (u i)) ∧
    Tendsto r atTop (𝓝 R) ∧ Tendsto v₀ atTop (𝓝 V₀) ∧ Tendsto vp atTop (𝓝 Vp) ∧
    Tendsto vm atTop (𝓝 Vm) ∧ Tendsto u atTop (𝓝 U)

theorem localProbe_of_sites {L h s R V₀ Vp Vm U : ℝ} (lp : 0 ≤ L)
    (data : SiteLimits L h s R V₀ Vp Vm U) :
    LocalProbe h s ((1+L)^4) V₀ Vp Vm U := by
  obtain ⟨N, m, D, r, v₀, vp, vm, u, size, t, lr, l0, lplus, lm, lu⟩ := data
  have vol : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp size
  exact localProbe_of_tori (fun i => (t i).toTorus lp)
    (vol.const_div_atTop _) lr l0 lplus lm lu

/-- Equation (3) with L = 2M, h = cos t. -/
theorem comparison_of_sites {L h s R V₀ Vp Vm U : ℝ} (lp : 0 ≤ L) (h₀ : 0 ≤ h) (hh : h < 1)
    (data : SiteLimits L h s R V₀ Vp Vm U) :
    4*(1-h)^2 * U ≤ ((1+L)^4 * (2+4*h^2)) * (V₀ + Vp + Vm) :=
  (localProbe_of_sites lp data).bound h₀ hh (by positivity)

#print axioms mean_bounds
#print axioms localProbe_of_sites
#print axioms comparison_of_sites
end NJL
