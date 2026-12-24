import LimitCycles.Statements

/-!
# A cubic system with three algebraic limit cycles

Definitions, the explicit system, and the statements proved. A polynomial in two variables is an
element of `MvPolynomial (Fin 2) ℝ`; variable `0` is `x` and variable `1` is `y`.
-/

open MvPolynomial Set

namespace Challenge

noncomputable section

/-- The value of a polynomial at a point of the plane. -/
def value (F : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ := eval ![p.1, p.2] F

/-- `γ` solves `x' = P(x, y)`, `y' = Q(x, y)` for all time. -/
def IsSolution (P Q : MvPolynomial (Fin 2) ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t, HasDerivAt γ (value P (γ t), value Q (γ t)) t

/-- The degree of the system: the larger of the two total degrees. -/
def systemDegree (P Q : MvPolynomial (Fin 2) ℝ) : ℕ := max P.totalDegree Q.totalDegree

/-- `Γ` is the image of a nonconstant periodic solution. -/
def IsPeriodicOrbit (P Q : MvPolynomial (Fin 2) ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsSolution P Q γ ∧ 0 < T ∧ (∀ t, γ (t + T) = γ t) ∧
    (∃ t, γ t ≠ γ 0) ∧ range γ = Γ

/-- `Γ` is a periodic orbit with a neighborhood that contains no other periodic orbit. -/
def IsLimitCycle (P Q : MvPolynomial (Fin 2) ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit P Q Γ ∧
    ∃ U, IsOpen U ∧ Γ ⊆ U ∧ ∀ Γ', IsPeriodicOrbit P Q Γ' → Γ' ⊆ U → Γ' = Γ

/-- `f = 0` is an irreducible invariant algebraic curve: `P f_x + Q f_y = K f`. -/
def IsInvariantCurve (P Q f : MvPolynomial (Fin 2) ℝ) : Prop :=
  Irreducible f ∧ ∃ K, P * pderiv 0 f + Q * pderiv 1 f = K * f

/-- A limit cycle contained in an irreducible invariant algebraic curve. -/
def IsAlgebraicLimitCycle (P Q : MvPolynomial (Fin 2) ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsLimitCycle P Q Γ ∧ ∃ f, IsInvariantCurve P Q f ∧ ∀ p ∈ Γ, value f p = 0

/-- The divergence `P_x + Q_y`. -/
def divergence (P Q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ := pderiv 0 P + pderiv 1 Q

/-- The curve `y³ + x(x²-1)y² + (x²-1)²(17(3x+1)/20000 + y/10)`. -/
def f : MvPolynomial (Fin 2) ℝ :=
  X 1 ^ 3 + X 0 * (X 0 ^ 2 - 1) * X 1 ^ 2 +
    (X 0 ^ 2 - 1) ^ 2 * (C (17 / 20000) * (C 3 * X 0 + 1) + C (1 / 10) * X 1)

/-- `x' = -xy² - (x²-1)(51(3x+1)/20000 + y/5)`. -/
def P : MvPolynomial (Fin 2) ℝ :=
  -(X 0 * X 1 ^ 2) - (X 0 ^ 2 - 1) * (C (51 / 20000) * (C 3 * X 0 + 1) + C (1 / 5) * X 1)

/-- `y' = -3y³ + 2xy² + (x²-1)(17(3x+1)/10000 + y/5) - 4xy(17(3x+1)/20000 + y/10)
  - 51(x²-1)y/20000`. -/
def Q : MvPolynomial (Fin 2) ℝ :=
  -(C 3 * X 1 ^ 3) + C 2 * X 0 * X 1 ^ 2 +
    (X 0 ^ 2 - 1) * (C (17 / 10000) * (C 3 * X 0 + 1) + C (1 / 5) * X 1) -
    C 4 * X 0 * X 1 * (C (17 / 20000) * (C 3 * X 0 + 1) + C (1 / 10) * X 1) -
    C (51 / 20000) * (X 0 ^ 2 - 1) * X 1

/-- The cofactor of `f`. -/
def K : MvPolynomial (Fin 2) ℝ :=
  C (647 / 4000) * X 0 ^ 2 + C (14 / 5) * X 0 * X 1 - C (51 / 5000) * X 0 - C 9 * X 1 ^ 2 -
    C (3847 / 20000)

/-- Three disjoint regions of the plane. -/
def region : Fin 3 → Set (ℝ × ℝ) :=
  ![{p | -13.6 ≤ p.1 ∧ p.1 ≤ -3.5 ∧ |p.2 + 0.051 * p.1 + 0.01905| ≤ 0.045},
    {p | -0.995 ≤ p.1 ∧ p.1 ≤ -0.64 ∧ -0.26 ≤ p.2 ∧ p.2 ≤ -0.01},
    {p | 0.67 ≤ p.1 ∧ p.1 ≤ 0.98 ∧ 0.02 ≤ p.2 ∧ p.2 ≤ 0.25}]

/-- The part of the curve `f = 0` in each region. -/
def oval (i : Fin 3) : Set (ℝ × ℝ) := {p | p ∈ region i ∧ value f p = 0}

theorem region_eq (i : Fin 3) : region i = AlgebraicLimitCycles.boxes i := by
  fin_cases i <;> ext p <;>
    simp only [region, AlgebraicLimitCycles.boxes, AlgebraicLimitCycles.box, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Set.mem_ofPred_eq, abs_le] <;>
    constructor <;> rintro h <;> (refine ⟨?_, ?_⟩ <;> try refine ⟨?_, ?_⟩) <;>
    first
      | linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
      | linarith [h.1.1, h.1.2, h.2.1, h.2.2]
      | (constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2])

theorem oval_eq (i : Fin 3) : oval i = AlgebraicLimitCycles.ovals i := by
  have h : oval i = AlgebraicLimitCycles.boxes i ∩ AlgebraicLimitCycles.curve ⁻¹' {0} := by
    rw [← region_eq]; rfl
  rw [h]; fin_cases i <;> rfl

/-- The system has degree three, `f` is an irreducible invariant curve of degree five, and the
parts of `f = 0` in the three regions are pairwise disjoint limit cycles. Over any period of a
solution along one of them, the integral of the divergence is twice the integral of `x' / y`, and
it is positive. -/
theorem three_algebraic_limit_cycles :
    systemDegree P Q = 3 ∧ f.totalDegree = 5 ∧ IsInvariantCurve P Q f ∧
      (∀ i j, i ≠ j → Disjoint (oval i) (oval j)) ∧
      ∀ i, IsLimitCycle P Q (oval i) ∧
        ∀ (γ : ℝ → ℝ × ℝ) (T : ℝ), IsSolution P Q γ → 0 < T → (∀ t, γ (t + T) = γ t) →
          range γ = oval i →
          (∫ t in (0 : ℝ)..T, value (divergence P Q) (γ t)) =
              2 * ∫ t in (0 : ℝ)..T, value P (γ t) / (γ t).2 ∧
            0 < ∫ t in (0 : ℝ)..T, value (divergence P Q) (γ t) := by
  refine ⟨AlgebraicLimitCycles.degree_eq, AlgebraicLimitCycles.totalDegree_fP,
    ⟨AlgebraicLimitCycles.irreducible_fP, _, AlgebraicLimitCycles.invariant⟩, ?_, ?_⟩
  · intro i j h
    rw [oval_eq, oval_eq]
    exact AlgebraicLimitCycles.ovals_disjoint i j h
  · intro i
    rw [oval_eq]
    exact ⟨(AlgebraicLimitCycles.ovals_spec i).1, fun γ T hγ hT hp hr =>
      AlgebraicLimitCycles.ovals_divergence i γ T hγ hT hp hr⟩

/-- The system has at least three algebraic limit cycles. -/
theorem exists_three : ∃ S : Finset (Set (ℝ × ℝ)), S.card = 3 ∧
    ∀ Γ ∈ S, IsAlgebraicLimitCycle P Q Γ := by
  classical
  obtain ⟨-, -, hf, hd, h⟩ := three_algebraic_limit_cycles
  have hinj : Function.Injective oval := by
    intro i j hij
    by_contra hne
    have h1 := hd i j hne
    rw [← hij, disjoint_self] at h1
    obtain ⟨γ, -, -, -, -, -, hr⟩ := (h i).1.1
    rw [h1] at hr
    exact (range_nonempty γ).ne_empty hr
  refine ⟨Finset.univ.image oval, by rw [Finset.card_image_of_injective _ hinj]; rfl, ?_⟩
  intro G hG
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hG
  exact ⟨(h i).1, f, hf, fun p hp => hp.2⟩

/-- Llibre and Zhang (2021), Open problem 2, has a negative answer: not every cubic system has at
most two algebraic limit cycles. -/
theorem cubic_bound_fails :
    ¬ ∀ P Q : MvPolynomial (Fin 2) ℝ, systemDegree P Q = 3 →
      ∀ S : Finset (Set (ℝ × ℝ)), (∀ Γ ∈ S, IsAlgebraicLimitCycle P Q Γ) → S.card ≤ 2 := by
  intro H
  obtain ⟨S, hS, h⟩ := exists_three
  have := H P Q three_algebraic_limit_cycles.1 S h
  omega

/-- For `n = 3`, the maximum number of algebraic limit cycles of a system of degree `n` is not
`1 + (n-1)(n-2)/2`. -/
theorem formula_fails :
    ¬ IsGreatest {k : ℕ | ∃ P Q : MvPolynomial (Fin 2) ℝ, systemDegree P Q = 3 ∧
      ∃ S : Finset (Set (ℝ × ℝ)), S.card = k ∧ ∀ Γ ∈ S, IsAlgebraicLimitCycle P Q Γ}
      (1 + (3 - 1) * (3 - 2) / 2) := by
  intro H
  obtain ⟨S, hS, h⟩ := exists_three
  have := H.2 ⟨P, Q, three_algebraic_limit_cycles.1, S, hS, h⟩
  norm_num at this

/-- At `(1, 0)` and at `(-1, 0)` the curve is singular and its Hessian determinant is zero. -/
theorem singular_points :
    (value f (1, 0) = 0 ∧ value (pderiv 0 f) (1, 0) = 0 ∧ value (pderiv 1 f) (1, 0) = 0 ∧
      value (pderiv 0 (pderiv 0 f) * pderiv 1 (pderiv 1 f) - pderiv 0 (pderiv 1 f) ^ 2) (1, 0) = 0) ∧
    (value f (-1, 0) = 0 ∧ value (pderiv 0 f) (-1, 0) = 0 ∧ value (pderiv 1 f) (-1, 0) = 0 ∧
      value (pderiv 0 (pderiv 0 f) * pderiv 1 (pderiv 1 f) - pderiv 0 (pderiv 1 f) ^ 2)
        (-1, 0) = 0) :=
  AlgebraicLimitCycles.singular_points

/-- The identities behind the example, with `q = x² - 1`. -/
theorem identities :
    (X 0 ^ 2 - 1) * P = X 1 * pderiv 1 f - C 3 * f ∧
    (X 0 ^ 2 - 1) * Q = C 2 * f - X 1 * pderiv 0 f ∧
    (X 0 ^ 2 - 1) * K = C 2 * pderiv 1 f - C 3 * pderiv 0 f ∧
    P * pderiv 0 f + Q * pderiv 1 f = K * f ∧
    X 1 * K = C 2 * P + C 3 * Q ∧
    X 1 * (X 0 ^ 2 - 1) * (divergence P Q - K) =
      (X 0 ^ 2 - 1) * Q - C 2 * X 0 * X 1 * P - C 2 * f :=
  AlgebraicLimitCycles.identities

/-- Each region satisfies the hypotheses of the criterion `AlgebraicLimitCycles.oval_criterion`. -/
theorem regions (i : Fin 3) : Nonempty (AlgebraicLimitCycles.OvalData
    (fun p => (value P p, value Q p)) (value f) (value K) (region i)) := by
  rw [region_eq]; exact AlgebraicLimitCycles.boxes_data i

end

end Challenge

/-- info: 'Challenge.three_algebraic_limit_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.three_algebraic_limit_cycles

/-- info: 'Challenge.cubic_bound_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.cubic_bound_fails

/-- info: 'Challenge.formula_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.formula_fails

/-- info: 'AlgebraicLimitCycles.oval_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms AlgebraicLimitCycles.oval_criterion

/-- info: 'Challenge.regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.regions

/-- info: 'Challenge.identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.identities

/-- info: 'Challenge.singular_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.singular_points
