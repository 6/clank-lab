import Hurwitz.Alg

/-! The two classical inputs for one irreducible group with a Coxeter element, and what follows
from the matrix `df_i(X_j)`: the Coxeter number is an integer, `2 ≤ d_i ≤ h`, and the
discriminant is a weighted homogeneous polynomial in the invariants. -/

open MvPolynomial Complex

namespace CaseFree

/-- One irreducible reflection group with its basic invariants, basic fields and a Coxeter
element. -/
structure Dat (n : ℕ) where
  W : Subgroup (GLn n)
  npos : 0 < n
  refl : IsReflectionGroup W
  irr : Irreducible W
  ne : W ≠ ⊥
  f : Fin n → MvPolynomial (Fin n) ℂ
  d : Fin n → ℕ
  hom : ∀ i, (f i).IsHomogeneous (d i)
  dpos : ∀ i, 0 < d i
  ai : AlgebraicIndependent ℂ f
  gen : ∀ g, IsInvariant W g ↔ g ∈ Algebra.adjoin ℂ (Set.range f)
  prodd : ∏ i, d i = Nat.card W
  sumd : ∑ i, (d i - 1) = (reflections W).ncard
  jac : ∀ v, (Matrix.of fun i j => eval v (pderiv j (f i))).det ≠ 0 ↔ Regular W v
  X : Fin n → Fin n → MvPolynomial (Fin n) ℂ
  m : Fin n → ℕ
  Xhom : ∀ j k, (X j k).IsHomogeneous (m j)
  Xeq : ∀ j, IsEquivariant W (X j)
  summ : ∑ j, m j = (mirrors W).ncard
  detX : ∀ v, (Matrix.of fun k j => eval v (X j k)).det ≠ 0 ↔ Regular W v
  c : GLn n
  hc : c ∈ W
  v : Fin n → ℂ
  reg : Regular W v
  hcv : c v = Complex.exp (2 * Real.pi * Complex.I / coxeterNumber W) • v

namespace Dat

variable {n : ℕ} (S : Dat n)

/-- The value of `X_j` at `x`. -/
noncomputable def Xv (j : Fin n) (x : Fin n → ℂ) : Fin n → ℂ := fun k => eval x (S.X j k)

/-- `df_i(X_j)`. -/
noncomputable def M (i j : Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ k, pderiv k (S.f i) * S.X j k

lemma eval_M (i j : Fin n) (x : Fin n → ℂ) : eval x (S.M i j) = dv (S.f i) x (S.Xv j x) := by
  simp [M, dv, Xv]

lemma f_inv (i : Fin n) : IsInvariant S.W (S.f i) :=
  (S.gen _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)

lemma M_inv (i j : Fin n) : IsInvariant S.W (S.M i j) := by
  intro w hw x
  have h : S.Xv j (w x) = w (S.Xv j x) := S.Xeq j w hw x
  rw [eval_M, eval_M, h, dv_invariant (S.f_inv i) hw]

lemma M_smul (i j : Fin n) (t : ℂ) (x : Fin n → ℂ) :
    eval (t • x) (S.M i j) = t ^ (S.d i - 1 + S.m j) * eval x (S.M i j) := by
  have h : S.Xv j (t • x) = t ^ S.m j • S.Xv j x := by
    funext k; exact eval_smul_of_hom (S.Xhom j k) t x
  rw [eval_M, eval_M, h, dv_smul_left (S.hom i), dv_smul_right, pow_add]; ring

/-- `det (df_i(X_j))`. -/
noncomputable def P : MvPolynomial (Fin n) ℂ := (Matrix.of S.M).det

lemma eval_P (x : Fin n → ℂ) : eval x S.P = (Matrix.of fun i j => eval x (S.M i j)).det := by
  rw [P, RingHom.map_det]; rfl

lemma eval_P_mul (x : Fin n → ℂ) : eval x S.P =
    (Matrix.of fun i j => eval x (pderiv j (S.f i))).det *
      (Matrix.of fun k j => eval x (S.X j k)).det := by
  rw [eval_P, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [M, Matrix.mul_apply]

lemma P_ne (x : Fin n → ℂ) : eval x S.P ≠ 0 ↔ Regular S.W x := by
  rw [eval_P_mul, mul_ne_zero_iff, S.jac, S.detX, and_self]

lemma P_inv : IsInvariant S.W S.P := by
  intro w hw x
  rw [eval_P, eval_P]
  congr 1
  ext i j
  exact S.M_inv i j w hw x

/-- A vector fixed by all of `W` is zero. -/
lemma fixed_zero {u : Fin n → ℂ} (hu : ∀ w ∈ S.W, w u = u) : u = 0 := by
  by_contra h0
  have hU : ∀ w ∈ S.W, ∀ x ∈ Submodule.span ℂ {u}, w x ∈ Submodule.span ℂ {u} := by
    intro w hw x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, hu w hw]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rcases S.irr (Submodule.span ℂ {u}) hU with h | h
  · exact h0 (Submodule.span_singleton_eq_bot.1 h)
  · refine S.ne (Subgroup.eq_bot_iff_forall _ |>.2 fun w hw => ?_)
    refine LinearEquiv.ext fun x => ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top : x ∈ _)
    rw [map_smul, hu w hw]; rfl

lemma m_pos (j : Fin n) : 1 ≤ S.m j := by
  by_contra h
  have h0 : S.m j = 0 := by omega
  have hconst : ∀ x, S.Xv j x = S.Xv j 0 := fun x => by
    funext k
    have := eval_smul_of_hom (S.Xhom j k) 0 x
    rw [h0, pow_zero, one_mul, zero_smul] at this
    exact this.symm
  have h1 : S.Xv j S.v = 0 := S.fixed_zero fun w hw => by
    have h : S.Xv j (w S.v) = w (S.Xv j S.v) := S.Xeq j w hw S.v
    rw [← h, hconst, hconst S.v]
  refine (S.detX S.v).2 S.reg (Matrix.det_eq_zero_of_column_eq_zero j fun k => ?_)
  exact congrFun h1 k

lemma two_le (i : Fin n) : 2 ≤ S.d i := by
  by_contra h
  have h0 : S.d i = 1 := by have := S.dpos i; omega
  -- `df_i` is constant
  have hconst : ∀ x y, dv (S.f i) x y = dv (S.f i) S.v y := fun x y => by
    have h1 := dv_smul_left (S.hom i) 0 x y
    have h2 := dv_smul_left (S.hom i) 0 S.v y
    rw [h0, pow_zero, one_mul, zero_smul] at h1 h2
    rw [← h1, ← h2]
  let φ : (Fin n → ℂ) →ₗ[ℂ] ℂ := ∑ j, eval S.v (pderiv j (S.f i)) • LinearMap.proj j
  have hφ : ∀ y, φ y = dv (S.f i) S.v y := fun y => by simp [φ, dv]
  have hw : ∀ w ∈ S.W, ∀ x, φ (w x) = φ x := fun w hw x => by
    rw [hφ, hφ, ← hconst (w S.v), dv_invariant (S.f_inv i) hw]
  rcases S.irr (LinearMap.ker φ) (fun w hw' x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [hw w hw', hx]) with h | h
  · refine S.ne (Subgroup.eq_bot_iff_forall _ |>.2 fun w hw' => LinearEquiv.ext fun x => ?_)
    refine LinearMap.ker_eq_bot.1 h ?_
    exact hw w hw' x
  · refine (S.jac S.v).2 S.reg (Matrix.det_eq_zero_of_row_eq_zero i fun k => ?_)
    have : φ (Pi.single k 1) = 0 := by
      have : (Pi.single k 1 : Fin n → ℂ) ∈ LinearMap.ker φ := h ▸ Submodule.mem_top
      exact this
    rw [hφ] at this
    simpa [dv, Pi.single_apply] using this

/-- The Coxeter number is a natural number, and every degree is at most `h`. -/
lemma exists_h : ∃ h : ℕ, coxeterNumber S.W = h ∧ (∀ i, S.d i ≤ h) ∧
    ∑ i, (S.d i - 1) + ∑ j, S.m j = n * h := by
  obtain ⟨σ, hσ⟩ := exists_perm (M := Matrix.of fun j i => eval S.v (S.M i j)) (by
    rw [show (Matrix.of fun j i => eval S.v (S.M i j)) =
      (Matrix.of fun i j => eval S.v (S.M i j)).transpose from rfl, Matrix.det_transpose, ← eval_P]
    exact (S.P_ne S.v).2 S.reg)
  have hn : (0 : ℝ) < n := by exact_mod_cast S.npos
  set e : Fin n → ℕ := fun i => S.d i - 1 + S.m (σ i) with he
  have hsum : ∑ i, e i = ∑ i, (S.d i - 1) + ∑ j, S.m j := by
    rw [he, Finset.sum_add_distrib, Equiv.sum_comp σ S.m]
  have hH : (∑ i, (e i : ℝ)) = n * coxeterNumber S.W := by
    have : ((∑ i, e i : ℕ) : ℝ) = (reflections S.W).ncard + (mirrors S.W).ncard := by
      rw [hsum, S.sumd, S.summ]; push_cast; rfl
    rw [Nat.cast_sum] at this
    rw [this, coxeterNumber]; field_simp
  have hepos : ∀ i, 1 ≤ e i := fun i => by have := S.m_pos (σ i); simp only [he]; omega
  have hhpos : 0 < coxeterNumber S.W := by
    have h1 : (0 : ℝ) < ∑ i, (e i : ℝ) :=
      Finset.sum_pos (fun i _ => by exact_mod_cast hepos i) ⟨⟨0, S.npos⟩, Finset.mem_univ _⟩
    rw [hH] at h1
    exact (mul_pos_iff_of_pos_left hn).1 h1
  -- each exponent is a multiple of `h`
  have hmul : ∀ i, coxeterNumber S.W ≤ e i := by
    intro i
    have h1 := S.M_inv i (σ i) S.c S.hc S.v
    rw [S.hcv, S.M_smul] at h1
    have h2 : Complex.exp (2 * Real.pi * Complex.I / coxeterNumber S.W) ^ e i = 1 :=
      mul_right_cancel₀ (hσ i) (by rw [one_mul]; exact h1)
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h2
    obtain ⟨k, hk⟩ := h2
    have h3 : (e i : ℝ) = k * coxeterNumber S.W := by
      have hh : (coxeterNumber S.W : ℂ) ≠ 0 := by exact_mod_cast hhpos.ne'
      have h4 : (e i : ℂ) = k * coxeterNumber S.W := by
        have := two_pi_I_ne_zero
        field_simp at hk
        rw [mul_comm]; exact hk
      exact_mod_cast h4
    have hk1 : (1 : ℤ) ≤ k := by
      by_contra hk0
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      have h5 : (1 : ℝ) ≤ e i := by exact_mod_cast hepos i
      nlinarith
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [h3]; nlinarith
  have heq : ∀ i, (e i : ℝ) = coxeterNumber S.W := by
    have h1 : ∑ i : Fin n, coxeterNumber S.W = ∑ i, (e i : ℝ) := by simp [hH]
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hmul i).1 h1 i (Finset.mem_univ i)).symm
  refine ⟨e ⟨0, S.npos⟩, (heq _).symm, fun i => ?_, ?_⟩
  · have h1 : e i = e ⟨0, S.npos⟩ := by exact_mod_cast (heq i).trans (heq _).symm
    have := S.m_pos (σ i)
    rw [← h1]; simp only [he]; omega
  · rw [← hsum]
    have : ∀ i, e i = e ⟨0, S.npos⟩ := fun i => by exact_mod_cast (heq i).trans (heq _).symm
    rw [Finset.sum_congr rfl fun i _ => this i]; simp

/-- The discriminant as a polynomial in the invariants. -/
lemma exists_disc : ∃ D : MvPolynomial (Fin n) ℂ,
    (∀ x, eval (fun i => eval x (S.f i)) D = eval x S.P) ∧
    ∀ (t : ℂ) a, eval (fun i => t ^ S.d i * a i) D =
      t ^ (∑ i, (S.d i - 1) + ∑ j, S.m j) * eval a D := by
  have h1 := (S.gen _).1 S.P_inv
  rw [Algebra.adjoin_range_eq_range_aeval] at h1
  obtain ⟨D, hD⟩ := h1
  have hD' : aeval S.f D = S.P := hD
  have hP : ∀ x, eval (fun i => eval x (S.f i)) D = eval x S.P := fun x => by rw [← eval_subst, hD']
  refine ⟨D, hP, fun t a => ?_⟩
  have hPt : ∀ x, eval (t • x) S.P = t ^ (∑ i, (S.d i - 1) + ∑ j, S.m j) * eval x S.P := by
    intro x
    have h2 : (Matrix.of fun i j => eval (t • x) (S.M i j)) = Matrix.of fun i j =>
        t ^ (S.d i - 1) * (Matrix.of fun i j => t ^ S.m j * eval x (S.M i j)) i j := by
      ext i j
      simp only [Matrix.of_apply]
      rw [S.M_smul, pow_add]; ring
    rw [eval_P, h2, Matrix.det_mul_column, eval_P,
      show (Matrix.of fun i j => t ^ S.m j * eval x (S.M i j)) = Matrix.of fun i j =>
        t ^ S.m j * (Matrix.of fun i j => eval x (S.M i j)) i j from rfl, Matrix.det_mul_row,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]; ring
  -- the difference is a relation between the invariants
  let Q : MvPolynomial (Fin n) ℂ := aeval (fun i => C (t ^ S.d i) * MvPolynomial.X i) D -
    C (t ^ (∑ i, (S.d i - 1) + ∑ j, S.m j)) * D
  have hQ : ∀ a, eval a Q = eval (fun i => t ^ S.d i * a i) D -
      t ^ (∑ i, (S.d i - 1) + ∑ j, S.m j) * eval a D := fun a => by
    simp only [Q, map_sub, map_mul, eval_C]
    rw [eval_subst]
    simp only [map_mul, eval_C, eval_X]
  have hQ0 : Q = 0 := by
    refine S.ai ?_
    rw [map_zero]
    refine MvPolynomial.funext fun x => ?_
    rw [eval_subst, hQ, map_zero, sub_eq_zero, hP, ← hPt, ← hP]
    exact congrArg (fun a => eval a D) (funext fun i => (eval_smul_of_hom (S.hom i) t x).symm)
  have := hQ a
  rw [hQ0, map_zero] at this
  exact (sub_eq_zero.1 this.symm)

/-- Fibres of the invariants are orbits. -/
lemma orb {x y : Fin n → ℂ} (h : ∀ i, eval x (S.f i) = eval y (S.f i)) : ∃ w ∈ S.W, w x = y := by
  have := S.refl.finite
  refine orbit_of_invariants fun p hp => ?_
  have h1 := (S.gen _).1 hp
  rw [Algebra.adjoin_range_eq_range_aeval] at h1
  obtain ⟨Q, hQ⟩ := h1
  have hQ' : aeval S.f Q = p := hQ
  rw [← hQ', eval_subst, eval_subst]
  exact congrArg (fun a => eval a Q) (funext h)

end Dat

end CaseFree
