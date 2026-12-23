import DW

/-!
# The statements of the paper

Theorem 2 is `ice_eq_tilings`, Theorem 3 is `alternating`, Lemma 4 is `column_formula`, Lemma 5 is
`tiling_determinant`, Proposition 6 is `node_spaces` and Proposition 7 is `coalescing`. Proposition 1,
the step from domino tilings to families of paths, is cited in the paper and does not appear here.

The definitions are in `DW/Defs.lean`. The examples below unfold them.
-/

open PowerSeries DW

namespace Challenge

/-- A configuration on `n` columns and `n + k` rows: arrays `h`, `v`, `d` of occupied east, south and
southeast edges. The first `n` west edges and all south edges are occupied, the other external edges
are empty, and at each vertex as many occupied edges enter as leave. -/
example {n k : ℕ} (c : Ice n k) : c.Valid ↔
    (∀ y, c.h 0 y = decide (y.val < n)) ∧ (∀ y, c.h (Fin.last n) y = false) ∧
    (∀ i, c.v i 0 = false) ∧ (∀ i, c.v i (Fin.last _) = true) ∧
    (∀ y, c.d 0 y = false) ∧ (∀ y, c.d (Fin.last n) y = false) ∧
    (∀ i, c.d i 0 = false) ∧ (∀ i, c.d i (Fin.last _) = false) ∧
    ∀ (i : Fin n) (y : Fin (n + k)),
      (c.h i.castSucc y).toNat + (c.v i y.castSucc).toNat + (c.d i.castSucc y.castSucc).toNat =
      (c.h i.succ y).toNat + (c.v i y.succ).toNat + (c.d i.succ y.succ).toNat := Iff.rfl

example (n k : ℕ) : iceCount n k = Fintype.card {c : Ice n k // c.Valid} := rfl

/-- `n` lists of steps `(1,1)`, `(1,-1)`, `(2,0)`, the `i`-th leading from `(0, 2i)` to
`(2i+1, 2i+1)` at heights `0, …, 2n - 1 + k`, no two of them visiting a common lattice point. -/
example (n k : ℕ) (f : Fin n → List Step) : f ∈ Families n k ↔
    (∀ i : Fin n, (visits (0, 2 * i) (f i)).getLast? = some ((2 * i + 1 : ℤ), (2 * i + 1 : ℤ)) ∧
      ∀ z ∈ visits (0, 2 * i) (f i), 0 ≤ z.2 ∧ z.2 < 2 * n + k) ∧
    ∀ i j : Fin n, i ≠ j → List.Disjoint (visits (0, 2 * i) (f i)) (visits (0, 2 * j) (f j)) := Iff.rfl

example (n k : ℕ) : tilingCount n k = (Families n k).ncard := rfl

/-- The lattice points visited by a list of steps, the starting point included. -/
example (p : ℤ × ℤ) : visits p [] = [p] := rfl
example (p : ℤ × ℤ) (l : List Step) :
    visits p (.up :: l) = p :: visits (p.1 + 1, p.2 + 1) l ∧
    visits p (.down :: l) = p :: visits (p.1 + 1, p.2 - 1) l ∧
    visits p (.flat :: l) = p :: visits (p.1 + 2, p.2) l := ⟨rfl, rfl, rfl⟩

/-- `x` and `t` are the roots of `Z² - (1 - s) Z + s`, and `s` is written `X`. -/
example (x t : ℚ⟦X⟧) : Roots x t ↔
    x + t = 1 - X ∧ x * t = X ∧ constantCoeff x = 1 ∧ constantCoeff t = 0 := Iff.rfl

/-- The values `φ_k(X^m)`. -/
example (x t : ℚ⟦X⟧) (k m : ℕ) :
    Fice x t k m = x ^ (2 * m + k + 1) - t ^ (2 * m + k + 1) := rfl

/-- The sequences `F m = φ(X^m)` of a linear map `φ` on the quadratic algebra. -/
example (F : ℕ → ℚ⟦X⟧) : Rec F ↔
    ∀ m, F (m + 2) = (1 - 4 * X + X ^ 2) * F (m + 1) - X ^ 2 * F m := Iff.rfl

/-- The product over `i < j` of `X_i + s_i s_j`. -/
example (n : ℕ) : kern n = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (MvPolynomial.X (i, true) + MvPolynomial.X (i, false) * MvPolynomial.X (j, false)) := rfl

/-- The functional `L` on a monomial. -/
theorem L_monomial (n : ℕ) (F : ℕ → ℚ⟦X⟧) (m : Fin n × Bool →₀ ℕ) :
    L n F (MvPolynomial.monomial m 1) = Matrix.det (Matrix.of fun r j : Fin n =>
      coeff (r : ℕ) (X ^ m (j, false) * F (m (j, true)))) := by
  have h := (MvPolynomial.basisMonomials (Fin n × Bool) ℚ).constr_basis ℚ
    (fun m => Matrix.det (Matrix.of fun r j : Fin n =>
      coeff (r : ℕ) (X ^ m (j, false) * F (m (j, true))))) m
  rwa [MvPolynomial.coe_basisMonomials] at h

example (n : ℕ) (F : ℕ → ℚ⟦X⟧) : tileDet n F = Matrix.det (Matrix.of fun r j : Fin n =>
    coeff (r : ℕ) (F (n - 1 - j) * (1 - X ^ (2 * ((j : ℕ) + 1))))) := rfl

/-- The roots `x` and `t` of `Z² - (1 - s) Z + s` exist. -/
theorem roots : ∃ x t, Roots x t := exists_roots

/-! ## Distinct nodes

The field `Limit.KK` is the fraction field of the power series in `ε` over the rational functions in
`α_0, α_1, …`, and the nodes are `Limit.node i = ε α_i`. The pair `(p, q)` stands for `X p + q`, where
`X² = (1 - 4a + a²) X - a²` at the node `a`. -/

example (i : ℕ) : Limit.node i =
    algebraMap Limit.k0⟦X⟧ Limit.KK (C (Limit.alpha i) * X) := rfl

example (a : Limit.KK) (g : Limit.KK × Limit.KK) :
    mulX a g = ((1 - 4 * a + a ^ 2) * g.1 + g.2, -a ^ 2 * g.1) := rfl

example (a : Limit.KK) (m : ℕ) : pw a 0 = (0, 1) ∧ pw a (m + 1) = mulX a (pw a m) := ⟨rfl, rfl⟩

/-- Multiplication by `v + c` at the node `a`. -/
example (c a : Limit.KK) (g : Limit.KK × Limit.KK) :
    act c a g = (c * g.1 - g.2 / a, a * g.1 + (a + 1 / a - 4 + c) * g.2) := rfl

/-- The element `v` satisfies `v X = a`. -/
example (a : Limit.KK) : act 0 a (1, 0) = (0, a) := by simp [act]

example (T : Finset ℕ) (i : ℕ) : oneOn (K := Limit.KK) T i = if i ∈ T then (0, 1) else 0 := rfl

/-- Drop the node `b` and multiply by `v + a_b` at the others. -/
example (b : ℕ) (g : ℕ → Limit.KK × Limit.KK) (i : ℕ) : del Limit.node b g i =
    if i = b then 0 else act (Limit.node b) (Limit.node i) (g i) := rfl

/-- The alternating sum in Proposition 6 (iii), on monomials. -/
theorem nodeL_monomial (n : ℕ) (φ : Fin n → (Limit.KK × Limit.KK →ₗ[Limit.KK] Limit.KK))
    (m : Fin n × Bool →₀ ℕ) :
    nodeL n Limit.node φ (MvPolynomial.monomial m 1) = Matrix.det (Matrix.of fun i j : Fin n =>
      Limit.node i ^ m (j, false) * φ i (pw (Limit.node i) (m (j, true)))) := by
  have h := (MvPolynomial.basisMonomials (Fin n × Bool) Limit.KK).constr_basis Limit.KK
    (fun m => Matrix.det (Matrix.of fun i j : Fin n =>
      Limit.node i ^ m (j, false) * φ i (pw (Limit.node i) (m (j, true))))) m
  rwa [MvPolynomial.coe_basisMonomials] at h

/-- Proposition 6. An element of `G T` is a function on all nodes that vanishes outside `T`. -/
theorem node_spaces : ∃ G : Finset ℕ → Submodule Limit.KK (ℕ → Limit.KK × Limit.KK),
    (∀ T, T.Nonempty → (∀ g ∈ G T, ∀ i ∉ T, g i = 0) ∧
      Module.finrank Limit.KK (G T) + 1 = T.card ∧ oneOn T ∉ G T) ∧
    (∀ T, 2 ≤ T.card → ∀ b ∈ T, del Limit.node b '' (G T) =
      (G (T.erase b) ⊔ Submodule.span Limit.KK {oneOn (T.erase b)} : Submodule _ _)) ∧
    (∀ T, 2 ≤ T.card → ∀ g ∈ G T, ∃ p q : Polynomial Limit.KK,
      p.natDegree ≤ T.card - 2 ∧ q.natDegree ≤ T.card - 2 ∧
      (∀ i ∈ T, g i = (p.eval (Limit.node i), q.eval (Limit.node i))) ∧
      q.coeff 0 = (∏ i ∈ T, -Limit.node i) * p.coeff (T.card - 2)) ∧
    ∀ n, 1 ≤ n → ∃ g : ℕ → ℕ → Limit.KK × Limit.KK,
      (∀ j, j + 1 < n → g j ∈ G (Finset.range n)) ∧ g (n - 1) = oneOn (Finset.range n) ∧
      ∀ φ : Fin n → (Limit.KK × Limit.KK →ₗ[Limit.KK] Limit.KK),
        Matrix.det (Matrix.of fun i j : Fin n => φ i (g j i)) =
          nodeL n Limit.node φ (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (MvPolynomial.X (i, true) + MvPolynomial.X (i, false) * MvPolynomial.X (j, false))) := by
  obtain ⟨G, h⟩ := node_statement Limit.KK Limit.node Limit.node_generic
  exact ⟨G, fun T hT => ⟨h.supp T, h.dim T hT, h.one T hT⟩, fun T hT b hb => h.del T b hb hT,
    h.deg, h.det⟩

/-- Lemma 4. -/
theorem column_formula {x t : ℚ⟦X⟧} (hx : Roots x t) (n k : ℕ) :
    (iceCount n k : ℚ) = L n (Fice x t k) (kern n) := ice_statement x t hx n k

/-- Lemma 5. -/
theorem tiling_determinant {x t : ℚ⟦X⟧} (hx : Roots x t) (n k : ℕ) :
    (tilingCount n k : ℚ) = tileDet n (Fice x t k) := by
  rw [← reflect_statement x t hx, ← lgv_statement]; simp

/-- Proposition 7. -/
theorem coalescing (n : ℕ) :
    ∃ c : ℚ, ∀ F, Rec F → L n F (kern n) = c * limDet n F :=
  limit_of_nodes node_statement n

/-- Theorem 3. -/
theorem alternating (n : ℕ) (F : ℕ → ℚ⟦X⟧) (hF : Rec F) :
    L n F (kern n) = tileDet n F := core_of_limit (limit_of_nodes node_statement) n F hF

/-- Theorem 2. -/
theorem ice_eq_tilings (n k : ℕ) : iceCount n k = tilingCount n k :=
  main_of_inputs ice_statement lgv_statement reflect_statement
    (core_of_limit (limit_of_nodes node_statement)) n k

end Challenge

/-- info: 'Challenge.L_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.L_monomial

/-- info: 'Challenge.roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.roots

/-- info: 'Challenge.nodeL_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.nodeL_monomial

/-- info: 'Challenge.node_spaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.node_spaces

/-- info: 'Challenge.column_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.column_formula

/-- info: 'Challenge.tiling_determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.tiling_determinant

/-- info: 'Challenge.coalescing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.coalescing

/-- info: 'Challenge.alternating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.alternating

/-- info: 'Challenge.ice_eq_tilings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.ice_eq_tilings
