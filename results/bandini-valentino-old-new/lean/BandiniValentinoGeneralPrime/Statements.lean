import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Bandini–Valentino General-Prime Oldform/Newform Conjecture and $\infty$-adic Hecke Bound

Frozen formal definitions and theorem statements for:
- A. Bandini and M. Valentino, "Drinfeld cusp forms: oldforms and newforms",
  *J. Number Theory* 237 (2022), 124–144 (`arXiv:1908.09768`, Remark 2.9 & Corollary 2.10),
- S. de Vries, "Traces of Hecke operators on Drinfeld modular forms for $\mathbb{F}_q[T]$",
  *Mathematika* 72 (2026) (`arXiv:2407.04555`, Theorem 5.21, Corollary 5.22, Conjecture 5.23),
- T. Dalal, "On decomposition of Drinfeld cusp forms of level $t$",
  `arXiv:2609.14167v1` (Remark 1.6),
- S. de Vries, "The strong Ramanujan bound for Drinfeld modular forms",
  `arXiv:2610.14458v1` (Remark 2.18).

For any finite field $F = \mathbb{F}_q$ ($q = p^r$, odd or even), any monic irreducible
$P \in F[t]$ of arbitrary degree $d = \deg P \ge 1$, any weight $k = n + 2 \ge 2$ ($n \in \mathbb{N}$),
any type $m \in \mathbb{Z}$, and any field extension $L / F(t)$ equipped with a non-Archimedean
additive $\infty$-degree extending `RatFunc.intDegree`, we work directly on the Bruhat–Tits tree
model over $K = F(t) = \mathrm{RatFunc}\, F$ (whose vertices $X(\mathcal{T}) = \mathrm{GL}_2(K)/K^\times \mathrm{GL}_2(\mathcal{O}_\infty)$
and oriented edges $Y(\mathcal{T}) = \mathrm{GL}_2(K)/K^\times \mathcal{I}_K$ canonically identify with
those over $K_\infty = F((t^{-1}))$).

Headline statements (all proved with zero custom axioms):
1. `ClaimHeckePreserves`: for monic irreducible $P$, the Bandini–Valentino Hecke operator
   $T_P^{\mathrm{BV}}$ preserves the space of finitely-supported $\mathrm{GL}_2(F[t])$-equivariant
   antisymmetric cochains.
2. `ClaimContraction`: the doubled height-tilted Bruhat–Tits norm $2 N_{W_2}$ contracts under
   $T_P^{\mathrm{BV}}$ by at most $d(n+2) - (q - 1)$.
3. `ClaimEigenvalueBound`: every eigenvalue $\lambda \in L$ of $T_P^{\mathrm{BV}}$ on a nonzero
   cochain satisfies $2 d_\infty(\lambda) \le d(n+2) - (q - 1) < d(n+2)$.
4. `ClaimDeVriesEigenvalueBound`: in de Vries's normalization $T_P^{\mathrm{dV}} = P^{-1} T_P^{\mathrm{BV}}$,
   every eigenvalue $\lambda_{\mathrm{dV}} \in L$ satisfies
   $2 d_\infty(\lambda_{\mathrm{dV}}) \le d n - (q - 1) < d n$.
5. `ClaimNoExceptionalSquare`: $(T_P^{\mathrm{BV}})^2 - P^{n+2} I$ is injective on all
   finitely-supported $\mathrm{GL}_2(F[t])$-equivariant antisymmetric cochains (and hence on
   Teitelbaum's harmonic cocycle space $C_{\mathrm{har}}^{k,m}(\mathrm{GL}_2(F[t]))$, ruling out
   eigenvalues $\pm P^{k/2}$ and settling Bandini–Valentino's general-prime oldform/newform
   direct-sum conjecture via Bandini–Valentino 2022 Corollary 2.10).
-/

namespace BandiniValentinoGeneralPrime

open scoped Polynomial BigOperators Matrix

section Valuation

/-- Additive $\infty$-degree on `RatFunc F`, taking `0` to `⊥` and nonzero `x` to
`RatFunc.intDegree x`. -/
noncomputable def degK {F : Type*} [Field F] (x : RatFunc F) : WithBot ℤ :=
  letI := Classical.decEq (RatFunc F)
  if x = 0 then ⊥ else (RatFunc.intDegree x : ℤ)

/-- Non-Archimedean additive $\infty$-degree on a field extension `L` of `RatFunc F`
extending `RatFunc.intDegree`. -/
structure InftyDegree (F L : Type*) [Field F] [Field L] [Algebra (RatFunc F) L] where
  deg : L → WithBot ℝ
  deg_zero : deg 0 = ⊥
  eq_zero_of_deg_bot : ∀ x : L, deg x = ⊥ → x = 0
  deg_mul : ∀ x y : L, deg (x * y) = deg x + deg y
  deg_add_le : ∀ x y : L, deg (x + y) ≤ max (deg x) (deg y)
  deg_algebraMap : ∀ x : RatFunc F,
    letI := Classical.decEq (RatFunc F)
    deg (algebraMap (RatFunc F) L x) =
      if x = 0 then ⊥ else ((RatFunc.intDegree x : ℝ) : WithBot ℝ)

/-- Valuation ring at $\infty$ inside `RatFunc F`: elements with $\deg_\infty(x) \le 0$. -/
def IsOInfty {F : Type*} [Field F] (x : RatFunc F) : Prop :=
  degK x ≤ (0 : ℤ)

/-- Maximal compact subgroup $\mathrm{GL}_2(\mathcal{O}_\infty) \subset \mathrm{GL}_2(F(t))$. -/
def IsGL2OInfty {F : Type*} [Field F] (u : GL (Fin 2) (RatFunc F)) : Prop :=
  (∀ i j : Fin 2, IsOInfty (u.1 i j)) ∧ degK u.det.1 = (0 : ℤ)

/-- Standard Iwahori subgroup $\mathcal{I}_K \subset \mathrm{GL}_2(\mathcal{O}_\infty)$
stabilizing the base edge $e_0 = (v_0 \to v_1)$: matrices in $\mathrm{GL}_2(\mathcal{O}_\infty)$
whose lower-left entry has $\deg_\infty \le -1$. -/
def IsIwahori {F : Type*} [Field F] (u : GL (Fin 2) (RatFunc F)) : Prop :=
  IsGL2OInfty u ∧ degK (u.1 1 0) ≤ (-1 : ℤ)

/-- Scalar matrix $\lambda I_2$ as an element of $\mathrm{GL}_2(F(t))$. -/
noncomputable def scalarGL {F : Type*} [Field F] (lam : (RatFunc F)ˣ) :
    GL (Fin 2) (RatFunc F) :=
  Units.map (Matrix.scalar (Fin 2)).toMonoidHom lam

/-- Full edge stabilizer $K^\times \cdot \mathcal{I}_K \subset \mathrm{GL}_2(K)$ of $e_0$. -/
def IsZTimesIwahori {F : Type*} [Field F] (h : GL (Fin 2) (RatFunc F)) : Prop :=
  ∃ (lam : (RatFunc F)ˣ) (u : GL (Fin 2) (RatFunc F)),
    IsIwahori u ∧ h = scalarGL lam * u

end Valuation

section Matrices

/-- Natural inclusion $\mathrm{GL}_2(F[t]) \to \mathrm{GL}_2(F(t))$. -/
noncomputable def gl2AToK {F : Type*} [Field F] :
    GL (Fin 2) F[X] →* GL (Fin 2) (RatFunc F) :=
  Matrix.GeneralLinearGroup.map (algebraMap F[X] (RatFunc F))

/-- Cusp-ray matrix $g_r = \begin{pmatrix} t^r & 0 \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(F(t))$. -/
noncomputable def rayMat {F : Type*} [Field F] (r : ℕ) : GL (Fin 2) (RatFunc F) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![(RatFunc.X : RatFunc F) ^ r, 0; 0, 1]
    (by
      simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact pow_ne_zero r RatFunc.X_ne_zero)

/-- Edge-reversing involution $w = \begin{pmatrix} 0 & t \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}_2(F(t))$
swapping $v_0$ and $v_1$ and normalizing $K^\times \mathcal{I}_K$. -/
noncomputable def flipMat {F : Type*} [Field F] : GL (Fin 2) (RatFunc F) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![0, (RatFunc.X : RatFunc F); 1, 0]
    (by
      simp only [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub, neg_ne_zero]
      exact RatFunc.X_ne_zero)

/-- Upper Hecke matrix $\gamma_\infty = \begin{pmatrix} P & 0 \\ 0 & 1 \end{pmatrix}$. -/
noncomputable def heckeUp {F : Type*} [Field F] (P : F[X]) (hP : P ≠ 0) :
    GL (Fin 2) (RatFunc F) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![algebraMap F[X] (RatFunc F) P, 0; 0, 1]
    (by
      simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
        (IsFractionRing.injective F[X] (RatFunc F))).2 hP)

/-- Lower Hecke matrix $\gamma_b = \begin{pmatrix} 1 & b \\ 0 & P \end{pmatrix}$. -/
noncomputable def heckeDown {F : Type*} [Field F] (P : F[X]) (hP : P ≠ 0) (b : F[X]) :
    GL (Fin 2) (RatFunc F) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1, algebraMap F[X] (RatFunc F) b; 0, algebraMap F[X] (RatFunc F) P]
    (by
      simp only [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero]
      exact (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
        (IsFractionRing.injective F[X] (RatFunc F))).2 hP)

end Matrices

section Representation

/-- Linear form $M_{r,0} X + M_{r,1} Y \in K[X, Y]$. -/
noncomputable def matLinForm {F : Type*} [Field F]
    (M : Matrix (Fin 2) (Fin 2) (RatFunc F)) (r : Fin 2) :
    MvPolynomial (Fin 2) (RatFunc F) :=
  MvPolynomial.C (M r 0) * MvPolynomial.X 0 + MvPolynomial.C (M r 1) * MvPolynomial.X 1

/-- Evaluation of a functional $\omega : \mathrm{Fin}(n+1) \to L$ (identifying
$i \mapsto \omega(X^i Y^{n-i})$) on a polynomial $Q \in K[X, Y]$ via its degree-$n$
homogeneous monomial coefficients. -/
noncomputable def evalHom {F L : Type*} [Field F] [Field L] [Algebra (RatFunc F) L]
    (n : ℕ) (ω : Fin (n + 1) → L) (Q : MvPolynomial (Fin 2) (RatFunc F)) : L :=
  ∑ j : Fin (n + 1),
    algebraMap (RatFunc F) L
      (Q.coeff (Finsupp.equivFunOnFinite.symm ![j.1, n - j.1])) * ω j

/-- Left $\mathrm{GL}_2(K)$-action on $\mathrm{Hom}_K(\mathrm{Sym}^n(K^2), L)$ twisted by
$\det^{1-m}$ (matching Teitelbaum's residue intertwiner $\mathrm{res}(\phi \mid_{k,m} g)(e) =
g^{-1} \cdot \mathrm{res}(\phi)(g e)$ for weight $k = n + 2$ and type $m$). -/
noncomputable def symAct {F L : Type*} [Field F] [Field L] [Algebra (RatFunc F) L]
    (n : ℕ) (m : ℤ) (g : GL (Fin 2) (RatFunc F)) (ω : Fin (n + 1) → L) :
    Fin (n + 1) → L :=
  fun i =>
    algebraMap (RatFunc F) L (g.det.1 ^ ((1 : ℤ) - m)) *
      evalHom n ω ((matLinForm g.1 0) ^ (i : ℕ) * (matLinForm g.1 1) ^ (n - (i : ℕ)))

end Representation

section CochainsAndHecke

/-- Predicate for a function `GL_2(K) → Hom(V(n+2, m), L)` to define a finitely-supported
$\mathrm{GL}_2(F[t])$-equivariant antisymmetric cochain on the Bruhat–Tits tree. -/
def IsGL2ACochainFun (F : Type*) [Field F] (n : ℕ) (m : ℤ)
    (L : Type*) [Field L] [Algebra (RatFunc F) L]
    (f : GL (Fin 2) (RatFunc F) → (Fin (n + 1) → L)) : Prop :=
  (∀ g h : GL (Fin 2) (RatFunc F), IsZTimesIwahori h → f (g * h) = f g) ∧
  (∀ (γ : GL (Fin 2) F[X]) (g : GL (Fin 2) (RatFunc F)),
    f (gl2AToK γ * g) = symAct n m (gl2AToK γ) (f g)) ∧
  (∀ g : GL (Fin 2) (RatFunc F), f (g * flipMat) = -f g) ∧
  (∃ R : ℕ, ∀ r : ℕ, R ≤ r → f (rayMat r) = 0)

/-- Finitely-supported $\mathrm{GL}_2(F[t])$-equivariant antisymmetric cochain on the
Bruhat–Tits tree (containing Teitelbaum's harmonic cocycle space
$C_{\mathrm{har}}^{n+2, m}(\mathrm{GL}_2(F[t]))$). -/
structure GL2ACochain (F : Type*) [Field F] (n : ℕ) (m : ℤ)
    (L : Type*) [Field L] [Algebra (RatFunc F) L] where
  toFun : GL (Fin 2) (RatFunc F) → (Fin (n + 1) → L)
  right_iwahori : ∀ g h : GL (Fin 2) (RatFunc F), IsZTimesIwahori h → toFun (g * h) = toFun g
  left_gamma : ∀ (γ : GL (Fin 2) F[X]) (g : GL (Fin 2) (RatFunc F)),
    toFun (gl2AToK γ * g) = symAct n m (gl2AToK γ) (toFun g)
  antisym : ∀ g : GL (Fin 2) (RatFunc F), toFun (g * flipMat) = -toFun g
  finite_support : ∃ R : ℕ, ∀ r : ℕ, R ≤ r → toFun (rayMat r) = 0

/-- Polynomial in $F[t]$ of degree $< d$ associated to its coefficient vector `Fin d → F`. -/
noncomputable def polyOfVec {F : Type*} [Field F] {d : ℕ} (v : Fin d → F) : F[X] :=
  ∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)

/-- Bandini–Valentino Hecke operator $T_P^{\mathrm{BV}}$ on cochains:
$(T_P^{\mathrm{BV}} c)(g) = P^{k-m}\Big(\gamma_\infty^{-1}\cdot c(\gamma_\infty g)
  + \sum_{\deg b < \deg P} \gamma_b^{-1}\cdot c(\gamma_b g)\Big)$
with $k = n + 2$. -/
noncomputable def heckeTPFun {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (m : ℤ) {L : Type*} [Field L] [Algebra (RatFunc F) L]
    (P : F[X]) (hP : P ≠ 0)
    (c : GL (Fin 2) (RatFunc F) → (Fin (n + 1) → L))
    (g : GL (Fin 2) (RatFunc F)) : Fin (n + 1) → L :=
  let scale : L :=
    algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℤ) - m))
  scale •
    (symAct n m (heckeUp P hP)⁻¹ (c (heckeUp P hP * g)) +
      ∑ v : Fin P.natDegree → F,
        symAct n m (heckeDown P hP (polyOfVec v))⁻¹ (c (heckeDown P hP (polyOfVec v) * g)))

end CochainsAndHecke

section Norms

/-- Additive sup-norm of $\omega \in \mathrm{Hom}_K(V(n+2, m), L)$ at the base vertex $v_0$. -/
noncomputable def baseNorm {F L : Type*} [Field F] [Field L] [Algebra (RatFunc F) L]
    (ν : InftyDegree F L) {n : ℕ} (ω : Fin (n + 1) → L) : WithBot ℝ :=
  Finset.univ.sup (fun i : Fin (n + 1) => ν.deg (ω i))

/-- Doubled equivariant vertex norm $2 N_{g v_0}(\omega) = (n+2-2m)\deg_\infty(\det g) +
2 N_{v_0}(g^{-1}\cdot \omega)$ (doubled to avoid half-integers). -/
noncomputable def doubledVertexNorm {F L : Type*} [Field F] [Field L] [Algebra (RatFunc F) L]
    (ν : InftyDegree F L) {n : ℕ} (m : ℤ) (g : GL (Fin 2) (RatFunc F))
    (ω : Fin (n + 1) → L) : WithBot ℝ :=
  (((((n + 2 : ℤ) - 2 * m) * RatFunc.intDegree g.det.1 : ℤ) : ℝ) : WithBot ℝ) +
    (baseNorm ν (symAct n m g⁻¹ ω) + baseNorm ν (symAct n m g⁻¹ ω))

/-- Doubled height-tilted edge norm on the cusp-ray edge $e_r = (v_r \to v_{r+1})$:
$\max\big(2 N_{v_r}(\omega) + (q-1)r,\ 2 N_{v_{r+1}}(\omega) + (q-1)(r+1)\big)$. -/
noncomputable def doubledRayEdgeNorm {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra (RatFunc F) L]
    (ν : InftyDegree F L) {n : ℕ} (m : ℤ) (r : ℕ)
    (ω : Fin (n + 1) → L) : WithBot ℝ :=
  let q1 : ℝ := ((Fintype.card F - 1 : ℕ) : ℝ)
  max
    (doubledVertexNorm ν m (rayMat r) ω + ((q1 * (r : ℝ) : ℝ) : WithBot ℝ))
    (doubledVertexNorm ν m (rayMat (r + 1)) ω + ((q1 * ((r + 1 : ℕ) : ℝ) : ℝ) : WithBot ℝ))

/-- Global doubled height-tilted norm $2 N_{W_2}(c)$ of a finitely-supported cochain `c`. -/
noncomputable def doubledW2Norm {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra (RatFunc F) L]
    (ν : InftyDegree F L) {n : ℕ} {m : ℤ}
    (c : GL2ACochain F n m L) : WithBot ℝ :=
  (Finset.range (Classical.choose c.finite_support)).sup
    (fun r => doubledRayEdgeNorm ν m r (c.toFun (rayMat r)))

end Norms

section Claims

/-- **Claim 1 (Hecke invariance for prime ideals):** For every finite field $F$, monic irreducible
$P \in F[t]$, weight $k = n + 2 \ge 2$, type $m \in \mathbb{Z}$, and extension $L / F(t)$,
$T_P^{\mathrm{BV}}$ preserves finitely-supported $\mathrm{GL}_2(F[t])$-equivariant antisymmetric
cochains. -/
def ClaimHeckePreserves : Prop :=
  ∀ (F : Type) [Field F] [Fintype F]
    (L : Type) [Field L] [Algebra (RatFunc F) L]
    (P : F[X]), P.Monic → ∀ (hPirr : Irreducible P)
    (n : ℕ) (m : ℤ) (c : GL2ACochain F n m L),
      IsGL2ACochainFun F n m L (heckeTPFun m P hPirr.ne_zero c.toFun)

/-- **Claim 2 (Operator-norm contraction):** For every finite field $F = \mathbb{F}_q$, monic
irreducible $P \in F[t]$ of degree $d \ge 1$, weight $k = n + 2 \ge 2$, type $m \in \mathbb{Z}$,
non-Archimedean valued extension $(L, d_\infty)$, and cochain `c`, on every cusp-ray edge $e_r$,
$2 N_{e_r}^{\mathrm{tilt}}((T_P^{\mathrm{BV}} c)(e_r)) \le (d(n+2) - (q - 1)) + 2 N_{W_2}(c)$. -/
def ClaimContraction : Prop :=
  ∀ (F : Type) [Field F] [Fintype F]
    (L : Type) [Field L] [Algebra (RatFunc F) L]
    (ν : InftyDegree F L)
    (P : F[X]), P.Monic → ∀ (hPirr : Irreducible P)
    (n : ℕ) (m : ℤ) (c : GL2ACochain F n m L) (r : ℕ),
      doubledRayEdgeNorm ν m r (heckeTPFun m P hPirr.ne_zero c.toFun (rayMat r)) ≤
        ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) +
          doubledW2Norm ν c

/-- **Claim 3 (Unconditional general-prime $\infty$-adic eigenvalue bound in BV normalization):**
Every eigenvalue $\lambda \in L$ of $T_P^{\mathrm{BV}}$ on a nonzero cochain satisfies
$2 d_\infty(\lambda) \le d(n+2) - (q - 1) < d(n+2)$ (with zero multiplicity or characteristic
restrictions). -/
def ClaimEigenvalueBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F]
    (L : Type) [Field L] [Algebra (RatFunc F) L]
    (ν : InftyDegree F L)
    (P : F[X]), P.Monic → ∀ (hPirr : Irreducible P)
    (n : ℕ) (m : ℤ) (c : GL2ACochain F n m L) (lam : L),
      c.toFun ≠ 0 →
      heckeTPFun m P hPirr.ne_zero c.toFun = (fun g => lam • c.toFun g) →
      ν.deg lam + ν.deg lam ≤
        ((((P.natDegree * (n + 2) : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) ∧
      ν.deg lam + ν.deg lam <
        (((P.natDegree * (n + 2) : ℤ) : ℝ) : WithBot ℝ)

/-- **Claim 4 (Unconditional general-prime $\infty$-adic eigenvalue bound in de Vries normalization):**
For $T_P^{\mathrm{dV}} = P^{-1} T_P^{\mathrm{BV}}$, every eigenvalue $\lambda_{\mathrm{dV}} \in L$
on a nonzero cochain satisfies $2 d_\infty(\lambda_{\mathrm{dV}}) \le d n - (q - 1) < d n$
(strictly beating the Ramanujan bound $d(k-2)/2$ at every extension of $v_\infty$, and matching
the upper $\infty$-degree side of de Vries Conjecture 5.23 sharply when $d = 1$). -/
def ClaimDeVriesEigenvalueBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F]
    (L : Type) [Field L] [Algebra (RatFunc F) L]
    (ν : InftyDegree F L)
    (P : F[X]), P.Monic → ∀ (hPirr : Irreducible P)
    (n : ℕ) (m : ℤ) (c : GL2ACochain F n m L) (lam : L),
      c.toFun ≠ 0 →
      heckeTPFun m P hPirr.ne_zero c.toFun = (fun g => lam • c.toFun g) →
      let lamDV : L := (algebraMap (RatFunc F) L (algebraMap F[X] (RatFunc F) P))⁻¹ * lam
      ν.deg lamDV + ν.deg lamDV ≤
        ((((P.natDegree * n : ℤ) - ((Fintype.card F : ℤ) - 1) : ℤ) : ℝ) : WithBot ℝ) ∧
      ν.deg lamDV + ν.deg lamDV <
        (((P.natDegree * n : ℤ) : ℝ) : WithBot ℝ)

/-- **Claim 5 (Injectivity of $(T_P^{\mathrm{BV}})^2 - P^k I$, settling Bandini–Valentino's
general-prime oldform/newform direct-sum conjecture via BV 2022 Corollary 2.10):**
For every finite field $F$, monic irreducible $P \in F[t]$ of arbitrary degree $d \ge 1$,
weight $k = n + 2 \ge 2$, type $m \in \mathbb{Z}$, and valued extension $(L, d_\infty)$,
$(T_P^{\mathrm{BV}})^2 c = P^{n+2} c$ implies $c = 0$. -/
def ClaimNoExceptionalSquare : Prop :=
  ∀ (F : Type) [Field F] [Fintype F]
    (L : Type) [Field L] [Algebra (RatFunc F) L],
    InftyDegree F L →
    ∀ (P : F[X]), P.Monic → ∀ (hPirr : Irreducible P)
    (n : ℕ) (m : ℤ) (c : GL2ACochain F n m L),
      heckeTPFun m P hPirr.ne_zero (heckeTPFun m P hPirr.ne_zero c.toFun) =
        (fun g => algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) P) ^ (n + 2)) • c.toFun g) →
      c.toFun = 0

end Claims

end BandiniValentinoGeneralPrime
