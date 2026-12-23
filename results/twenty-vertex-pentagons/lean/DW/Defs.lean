import Mathlib

/-!
# Definitions and the pieces of the proof

The two counts of Di Francesco and Guitter's Conjecture 11 (arXiv: 6.2), and the statements the
proof is assembled from.
-/

open PowerSeries

namespace DW

/-! ## The twenty-vertex model with extended DWBC3 -/

/-- Occupied edges on `n` columns and `n + k` rows (rows from the top, steps east, south and
southeast). `h i y` is the east edge entering column `i` at row `y`; `h n y` leaves the last column.
`v i y` is the south edge of column `i` entering row `y`; `v i (n + k)` leaves the last row.
`d i y` is the southeast edge arriving at column `i` and row `y`; `d (i+1) (y+1)` leaves `(i, y)`. -/
structure Ice (n k : ℕ) where
  h : Fin (n + 1) → Fin (n + k) → Bool
  v : Fin n → Fin (n + k + 1) → Bool
  d : Fin (n + 1) → Fin (n + k + 1) → Bool
  deriving DecidableEq, Fintype

/-- The first `n` west edges and all `n` south edges are occupied, every other external edge is
empty, and each vertex has as many occupied incoming as outgoing edges. -/
def Ice.Valid {n k : ℕ} (c : Ice n k) : Prop :=
  (∀ y, c.h 0 y = decide (y.val < n)) ∧ (∀ y, c.h (Fin.last n) y = false) ∧
  (∀ i, c.v i 0 = false) ∧ (∀ i, c.v i (Fin.last _) = true) ∧
  (∀ y, c.d 0 y = false) ∧ (∀ y, c.d (Fin.last n) y = false) ∧
  (∀ i, c.d i 0 = false) ∧ (∀ i, c.d i (Fin.last _) = false) ∧
  ∀ (i : Fin n) (y : Fin (n + k)),
    (c.h i.castSucc y).toNat + (c.v i y.castSucc).toNat + (c.d i.castSucc y.castSucc).toNat =
    (c.h i.succ y).toNat + (c.v i y.succ).toNat + (c.d i.succ y.succ).toNat

instance {n k : ℕ} (c : Ice n k) : Decidable c.Valid := by unfold Ice.Valid; infer_instance

/-- The number of configurations on `P_{n,k}`. -/
def iceCount (n k : ℕ) : ℕ := Fintype.card {c : Ice n k // c.Valid}

/-! ## Schröder paths under the raised ceiling -/

/-- Steps `(1,1)`, `(1,-1)`, `(2,0)`. -/
inductive Step | up | down | flat
  deriving DecidableEq

/-- The lattice points visited from `(x, y)`, the first one included. -/
def visits : ℤ × ℤ → List Step → List (ℤ × ℤ)
  | p, [] => [p]
  | p, .up :: s => p :: visits (p.1 + 1, p.2 + 1) s
  | p, .down :: s => p :: visits (p.1 + 1, p.2 - 1) s
  | p, .flat :: s => p :: visits (p.1 + 2, p.2) s

/-- `s` leads from `p` to `q` and stays at heights `0, …, M - 1`. -/
def IsPath (M : ℤ) (p q : ℤ × ℤ) (s : List Step) : Prop :=
  (visits p s).getLast? = some q ∧ ∀ z ∈ visits p s, 0 ≤ z.2 ∧ z.2 < M

/-- Families of `n` pairwise disjoint Schröder paths, the `i`-th from `(0, 2i)` to
`(2i+1, 2i+1)`, at heights at most `2n - 1 + k`. This is the path description of the tilings of
`T_{n,k}` by which Section 6.3.2 of the source defines that domain. -/
def Families (n k : ℕ) : Set (Fin n → List Step) :=
  {f | (∀ i : Fin n, IsPath (2 * n + k) (0, 2 * i) (2 * i + 1, 2 * i + 1) (f i)) ∧
    ∀ i j : Fin n, i ≠ j → List.Disjoint (visits (0, 2 * i) (f i)) (visits (0, 2 * j) (f j))}

/-- The number of tilings of `T_{n,k}`. -/
noncomputable def tilingCount (n k : ℕ) : ℕ := (Families n k).ncard

/-! ## The path determinant -/

/-- Number of paths from `(0, a)` to `(x, y)` strictly below height `M`. -/
def W (M a : ℤ) : ℕ → ℤ → ℤ
  | 0, y => if y = a then 1 else 0
  | 1, y => if y < M then W M a 0 (y - 1) + W M a 0 (y + 1) else 0
  | x + 2, y => if y < M then W M a (x + 1) (y - 1) + W M a (x + 1) (y + 1) + W M a x y else 0

/-- The determinant of Section 6.3.2. -/
def tilingDet (n k : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin n => W (2 * n + k) (2 * i) (2 * j + 1) (2 * j + 1))

/-! ## The coefficient functional

`F m` stands for the value on the `m`-th power of the root variable. -/

/-- The linear functional sending `∏ i, s i ^ b i * z i ^ a i` to
`det (coeff r (X ^ b j * F (a j)))`, rows `r = 0, …, n-1`. The variable `(i, false)` is `s i`
and `(i, true)` is `z i`. -/
noncomputable def L (n : ℕ) (F : ℕ → ℚ⟦X⟧) : MvPolynomial (Fin n × Bool) ℚ →ₗ[ℚ] ℚ :=
  (MvPolynomial.basisMonomials (Fin n × Bool) ℚ).constr ℚ fun m =>
    Matrix.det (Matrix.of fun r j : Fin n =>
      coeff (r : ℕ) (X ^ m (j, false) * F (m (j, true))))

/-- `∏ i<j, (z i + s i * s j)`. -/
noncomputable def kernR (R : Type) [CommRing R] (n : ℕ) : MvPolynomial (Fin n × Bool) R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (MvPolynomial.X (i, true) + MvPolynomial.X (i, false) * MvPolynomial.X (j, false))

noncomputable abbrev kern (n : ℕ) : MvPolynomial (Fin n × Bool) ℚ := kernR ℚ n

/-- The recursion for the two roots of `Z² - (1 - 4s + s²) Z + s²`. -/
def Rec (F : ℕ → ℚ⟦X⟧) : Prop := ∀ m, F (m + 2) = (1 - 4 * X + X ^ 2) * F (m + 1) - X ^ 2 * F m

/-- The tiling columns. -/
noncomputable def tileDet (n : ℕ) (F : ℕ → ℚ⟦X⟧) : ℚ :=
  Matrix.det (Matrix.of fun r j : Fin n =>
    coeff (r : ℕ) (F (n - 1 - j) * (1 - X ^ (2 * ((j : ℕ) + 1)))))

/-- The recursive matrices of the limit space: `M (d+1) = (4 - J - M d)⁻¹`, `M d` padded by a zero
last row and column and `J` the adjacency matrix of a path. -/
noncomputable def Mat : (d : ℕ) → ℕ → ℕ → ℚ
  | 0 => fun _ _ => 0
  | d + 1 => fun i j =>
      if h : i < d + 1 ∧ j < d + 1 then
        ((Matrix.of fun a b : Fin (d + 1) =>
          (if a = b then 4 else 0) - (if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then 1 else 0)
            - Mat d a b)⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) ⟨i, h.1⟩ ⟨j, h.2⟩
      else 0

/-- Columns of the limit space `A_n`: `X^j F 1 + ∑ l < n-2, M l j X^(l+1) F 0` for `j < n-1`
(no sum when `j = n-2`), then `F 0`. -/
noncomputable def limCol (n : ℕ) (F : ℕ → ℚ⟦X⟧) (j : ℕ) : ℚ⟦X⟧ :=
  if j + 1 < n then
    X ^ j * F 1 + ∑ l ∈ Finset.range (n - 2), C (Mat (n - 2) l j) * X ^ (l + 1) * F 0
  else F 0

noncomputable def limDet (n : ℕ) (F : ℕ → ℚ⟦X⟧) : ℚ :=
  Matrix.det (Matrix.of fun r j : Fin n => coeff (r : ℕ) (limCol n F j))

/-- `x` and `t` are the roots of `Z² - (1 - s) Z + s` with constant terms `1` and `0`. -/
def Roots (x t : ℚ⟦X⟧) : Prop :=
  x + t = 1 - X ∧ x * t = X ∧ constantCoeff x = 1 ∧ constantCoeff t = 0

/-- The specialisation belonging to the two counts. -/
noncomputable def Fice (x t : ℚ⟦X⟧) (k m : ℕ) : ℚ⟦X⟧ := x ^ (2 * m + k + 1) - t ^ (2 * m + k + 1)

/-! ## Distinct nodes

At a node `s` the pair `(p, q)` stands for `X p + q`, where `X² = (1 - 4s + s²) X - s²`. -/

section Nodes
variable {K : Type} [Field K]

/-- Multiplication by `X`. -/
def mulX (s : K) (g : K × K) : K × K := ((1 - 4 * s + s ^ 2) * g.1 + g.2, -s ^ 2 * g.1)

/-- The powers of `X`. -/
def pw (s : K) : ℕ → K × K
  | 0 => (0, 1)
  | m + 1 => mulX s (pw s m)

/-- Multiplication by `v + c`, where `v X = s`. -/
def act (c s : K) (g : K × K) : K × K :=
  (c * g.1 - g.2 / s, s * g.1 + (s + 1 / s - 4 + c) * g.2)

/-- The constant `1` on the nodes of `T`. -/
def oneOn (T : Finset ℕ) : ℕ → K × K := fun i => if i ∈ T then (0, 1) else 0

/-- Drop node `b`, multiply by `v + a b` elsewhere. -/
def del (a : ℕ → K) (b : ℕ) (g : ℕ → K × K) : ℕ → K × K :=
  fun i => if i = b then 0 else act (a b) (a i) (g i)

/-- What is used about the nodes. -/
structure Generic (a : ℕ → K) : Prop where
  ne_zero : ∀ i, a i ≠ 0
  inj : Function.Injective a
  d_ne : ∀ i j, i ≠ j → a i + a j * (1 - 4 * a i + a i ^ 2) + a j ^ 2 * a i ≠ 0
  swap : ∀ i j, ∃ σ : K ≃+* K, ∀ l, σ (a l) = a (Equiv.swap i j l)
  small : ∃ (O : Subring K) (k : Type) (_ : Field k) (_ : CharZero k) (π : O →+* k),
    ∀ l, ∃ h : a l ∈ O, π ⟨a l, h⟩ = 0

/-- The functional at distinct nodes: rows are nodes, columns are slots, and `φ i` is an arbitrary
functional at node `i`. -/
noncomputable def nodeL (n : ℕ) (a : ℕ → K) (φ : Fin n → (K × K →ₗ[K] K)) :
    MvPolynomial (Fin n × Bool) K →ₗ[K] K :=
  (MvPolynomial.basisMonomials (Fin n × Bool) K).constr K fun m =>
    Matrix.det (Matrix.of fun i j : Fin n =>
      a i ^ m (j, false) * φ i (pw (a i) (m (j, true))))

/-- The spaces `G T`. -/
structure Spaces (a : ℕ → K) (G : Finset ℕ → Submodule K (ℕ → K × K)) : Prop where
  supp : ∀ T, ∀ g ∈ G T, ∀ i ∉ T, g i = 0
  dim : ∀ T, T.Nonempty → Module.finrank K (G T) + 1 = T.card
  one : ∀ T, T.Nonempty → oneOn T ∉ G T
  del : ∀ T, ∀ b ∈ T, 2 ≤ T.card →
    (DW.del a b) '' (G T) = (G (T.erase b) ⊔ Submodule.span K {oneOn (T.erase b)} : Submodule K _)
  deg : ∀ T, 2 ≤ T.card → ∀ g ∈ G T, ∃ p q : Polynomial K,
    p.natDegree ≤ T.card - 2 ∧ q.natDegree ≤ T.card - 2 ∧
    (∀ i ∈ T, g i = (p.eval (a i), q.eval (a i))) ∧
    q.coeff 0 = (∏ i ∈ T, -a i) * p.coeff (T.card - 2)
  det : ∀ n, 1 ≤ n → ∃ g : ℕ → ℕ → K × K,
    (∀ j, j + 1 < n → g j ∈ G (Finset.range n)) ∧ g (n - 1) = oneOn (Finset.range n) ∧
    ∀ φ : Fin n → (K × K →ₗ[K] K),
      Matrix.det (Matrix.of fun i j : Fin n => φ i (g j i)) = nodeL n a φ (kernR K n)

end Nodes

/-! ## The pieces -/

/-- The spaces exist at generic nodes. -/
def NodeStatement : Prop := ∀ (K : Type) [Field K] [CharZero K] (a : ℕ → K), Generic a →
  ∃ G, Spaces a G

/-- Column formula. -/
def IceStatement : Prop := ∀ x t, Roots x t → ∀ n k,
  (iceCount n k : ℚ) = L n (Fice x t k) (kern n)
/-- Lindström–Gessel–Viennot. -/
def LGVStatement : Prop := ∀ n k, (tilingCount n k : ℤ) = tilingDet n k
/-- Reflection and change of rows. -/
def ReflectStatement : Prop := ∀ x t, Roots x t → ∀ n k,
  (tilingDet n k : ℚ) = tileDet n (Fice x t k)
/-- The functional of the kernel is a constant times the determinant of the limit space. -/
def LimitStatement : Prop := ∀ n, ∃ c : ℚ, ∀ F, Rec F → L n F (kern n) = c * limDet n F
/-- The alternating identity. -/
def CoreStatement : Prop := ∀ n F, Rec F → L n F (kern n) = tileDet n F

end DW
