import DW.LimitDet
import DW.LimitGeneric

/-! # The functional at the nodes and its leading term -/

open PowerSeries Finset

namespace DW.Limit

section
variable {k : Type} [Field k] [CharZero k]

/-- `u` has the expansion `∑ c_r (ε α)^r` modulo `ε^n`. -/
def Good {n : ℕ} (α : Fin n → k) (u c : Fin n → k⟦X⟧) : Prop :=
  ∃ e : Fin n → k⟦X⟧, ∀ i, u i = ∑ r : Fin n, (C (α i) * X) ^ (r : ℕ) * c r + X ^ n * e i

theorem good_ev {n : ℕ} (α : Fin n → k) (f : ℚ⟦X⟧) :
    Good α (fun i => ev (α i) f) (fun r => C (algebraMap ℚ k (coeff (r : ℕ) f))) := by
  choose g hg using fun i => ev_split (α i) n f
  exact ⟨g, hg⟩

omit [CharZero k] in
theorem Good.add {n : ℕ} {α : Fin n → k} {u c u' c' : Fin n → k⟦X⟧} (h : Good α u c)
    (h' : Good α u' c') : Good α (fun i => u i + u' i) (fun r => c r + c' r) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨fun i => e i + e' i, fun i => ?_⟩
  beta_reduce
  rw [he, he']
  simp only [mul_add, sum_add_distrib]
  ring

omit [CharZero k] in
theorem Good.smul {n : ℕ} {α : Fin n → k} {u c : Fin n → k⟦X⟧} (h : Good α u c) (x : k⟦X⟧) :
    Good α (fun i => x * u i) (fun r => x * c r) := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun i => x * e i, fun i => ?_⟩
  beta_reduce
  rw [he, mul_add, mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · ring

omit [CharZero k] in
theorem good_zero {n : ℕ} (α : Fin n → k) : Good α (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ => 0, fun i => by simp⟩

omit [CharZero k] in
theorem good_sum {n : ℕ} {α : Fin n → k} (N : ℕ) (u c : ℕ → Fin n → k⟦X⟧)
    (h : ∀ t < N, Good α (u t) (c t)) :
    Good α (fun i => ∑ t ∈ range N, u t i) (fun r => ∑ t ∈ range N, c t r) := by
  induction N with
  | zero => simpa using good_zero α
  | succ N ih =>
    simp_rw [sum_range_succ]
    exact (ih fun t ht => h t (by omega)).add (h N (by omega))

/-- Common leading factor of all node determinants. -/
noncomputable def lead {n : ℕ} (α : Fin n → k) : k⟦X⟧ :=
  C (Matrix.vandermonde α).det * X ^ (∑ r : Fin n, (r : ℕ))

omit [CharZero k] in
theorem lead_ne {n : ℕ} {α : Fin n → k} (hα : Function.Injective α) : lead α ≠ 0 :=
  mul_ne_zero (by
    rw [Ne, map_eq_zero_iff _ C_injective]; exact Matrix.det_vandermonde_ne_zero_iff.2 hα)
    (pow_ne_zero _ X_ne_zero)

omit [CharZero k] in
theorem det_good {n : ℕ} {α : Fin n → k} (hα : Function.Injective α)
    (u c : Fin n → Fin n → k⟦X⟧) (h : ∀ j, Good α (u j) (c j)) :
    ∃ D : k⟦X⟧, Matrix.det (Matrix.of fun i j => u j i) = lead α * D ∧
      constantCoeff D = Matrix.det (Matrix.of fun r j => constantCoeff (c j r)) := by
  choose e he using h
  exact det_nodes α hα _ (fun r j => c j r) (fun i j => e j i) fun i j => he j i

variable {K : Type} [Field K] [Algebra k⟦X⟧ K]

/-- The functional at the node `ε α` attached to a moment sequence. -/
noncomputable def phi (K : Type) [Field K] [Algebra k⟦X⟧ K] (F : ℕ → ℚ⟦X⟧) (α : k) :
    K × K →ₗ[K] K :=
  algebraMap k⟦X⟧ K (ev α (F 1)) • LinearMap.fst K K K +
    algebraMap k⟦X⟧ K (ev α (F 0)) • LinearMap.snd K K K

theorem phi_apply (F : ℕ → ℚ⟦X⟧) (α : k) (g : K × K) :
    phi K F α g = algebraMap k⟦X⟧ K (ev α (F 1)) * g.1 + algebraMap k⟦X⟧ K (ev α (F 0)) * g.2 := rfl

theorem phi_pw {F : ℕ → ℚ⟦X⟧} (hF : Rec F) (α : k) :
    ∀ m, phi K F α (pw (algebraMap k⟦X⟧ K (C α * X)) m) = algebraMap k⟦X⟧ K (ev α (F m)) := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simp [phi_apply, pw]
  | one => simp [phi_apply, pw, mulX]
  | more m h0 h1 =>
    have hr : ev α (F (m + 2)) = (1 - 4 * (C α * X) + (C α * X) ^ 2) * ev α (F (m + 1)) -
        (C α * X) ^ 2 * ev α (F m) := by
      rw [hF m, ← ev_X]
      simp only [map_sub, map_mul (ev α), map_add, map_pow, map_one, map_ofNat]
    rw [hr]
    generalize (C α * X : k⟦X⟧) = s at h0 h1 ⊢
    simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]
    rw [← h0, ← h1]
    simp only [phi_apply, pw, mulX]
    ring

/-- The functional at the nodes, divided by the leading factor, reduces to `L`. -/
theorem nodeL_lead {n : ℕ} {a : ℕ → k} (ha : Function.Injective a) {F : ℕ → ℚ⟦X⟧} (hF : Rec F)
    [CharZero K] (P : MvPolynomial (Fin n × Bool) ℚ) :
    ∃ D : k⟦X⟧, nodeL n (fun i => algebraMap k⟦X⟧ K (C (a i) * X)) (fun i => phi K F (a i))
        (MvPolynomial.map (algebraMap ℚ K) P) =
      algebraMap k⟦X⟧ K (lead (fun i : Fin n => a i) * D) ∧
      constantCoeff D = algebraMap ℚ k (L n F P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨D, h1, h2⟩ := hP
    obtain ⟨D', h1', h2'⟩ := hQ
    exact ⟨D + D', by rw [map_add, map_add, h1, h1', ← map_add, mul_add],
      by rw [map_add, map_add, map_add, h2, h2']⟩
  | monomial u q =>
    obtain ⟨D, h1, h2⟩ := det_good (α := fun i : Fin n => a i)
      (fun i j h => Fin.ext (ha h))
      (fun j i => ev (a i) (X ^ u (j, false) * F (u (j, true)))) _ (fun j => good_ev _ _)
    refine ⟨C (algebraMap ℚ k q) * D, ?_, ?_⟩
    · have e : MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.monomial u q) =
          (algebraMap ℚ K q) • MvPolynomial.basisMonomials (Fin n × Bool) K u := by
        rw [MvPolynomial.map_monomial, MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial]
        simp
      rw [e, map_smul, nodeL, Module.Basis.constr_basis, smul_eq_mul]
      have e2 : algebraMap k⟦X⟧ K (C (algebraMap ℚ k q)) = algebraMap ℚ K q := by
        exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
          (((algebraMap k⟦X⟧ K).comp (C : k →+* k⟦X⟧)).comp (algebraMap ℚ k)) (algebraMap ℚ K))) q
      rw [mul_left_comm, map_mul, e2, ← h1, RingHom.map_det]
      congr 2
      ext1 i j
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [phi_pw hF, map_mul (ev _), map_pow, ev_X, map_mul (algebraMap k⟦X⟧ K) (_ ^ _), map_pow]
    · have e : (MvPolynomial.monomial u q : MvPolynomial (Fin n × Bool) ℚ) =
          q • MvPolynomial.basisMonomials (Fin n × Bool) ℚ u := by
        rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial]; simp
      rw [e, map_smul, L, Module.Basis.constr_basis, smul_eq_mul, map_mul, map_mul, h2, RingHom.map_det]
      simp only [constantCoeff_C]
      congr 1

end

end DW.Limit
