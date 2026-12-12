import BandiniValentinoGeneralPrime.Action
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Bruhat–Tits Tree Reduction (Serre's Theorem) and Height-Drop Bound

Establishes:
- Subgroup closure for `IsIwahori` and `IsZTimesIwahori`, plus `flipMat` normalization.
- Unipotent stabilizer `gl2A_unipotent f` of `rayMat r` for `deg f ≤ r`.
- **Serre's vertex and edge reduction theorems** (`serre_vertex_reduction`, `serre_edge_reduction`)
  proved constructively via Euclidean row reduction on $M_2(F[t])$.
- **Step 3 (`height_drop_le`):** $h(v_r) - h(\gamma_b v_r) \le \deg P$ (4-line determinant +
  first-column proof) and uniqueness of height (`rayMat_height_unique`).
- Consequence: a `GL2ACochain` vanishing on all `rayMat r` vanishes identically (`cochain_eq_zero_of_rayMat`),
  and every vertex-endpoint evaluation on `c (g)` is bounded by `doubledW2Norm ν c`.
-/

namespace BandiniValentinoGeneralPrime

open scoped Polynomial BigOperators Matrix

section SubgroupClosure

variable {F : Type*} [Field F]

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

lemma scalarGL_one : scalarGL (1 : (RatFunc F)ˣ) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL]

lemma scalarGL_mul (a b : (RatFunc F)ˣ) :
    scalarGL (a * b) = scalarGL a * scalarGL b := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL]

lemma scalarGL_inv (a : (RatFunc F)ˣ) :
    (scalarGL a)⁻¹ = scalarGL a⁻¹ := by
  have h : scalarGL a * scalarGL a⁻¹ = 1 := by
    rw [← scalarGL_mul, mul_inv_cancel, scalarGL_one]
  exact (eq_inv_of_mul_eq_one_right h).symm

lemma scalarGL_mul_comm (a : (RatFunc F)ˣ) (g : GL (Fin 2) (RatFunc F)) :
    scalarGL a * g = g * scalarGL a := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma isIwahori_one : IsIwahori (1 : GL (Fin 2) (RatFunc F)) := by
  refine ⟨isGL2OInfty_one, ?_⟩
  change degK (0 : RatFunc F) ≤ (-1 : ℤ)
  rw [degK_zero]
  exact bot_le

lemma isIwahori_mul {u v : GL (Fin 2) (RatFunc F)}
    (hu : IsIwahori u) (hv : IsIwahori v) : IsIwahori (u * v) := by
  refine ⟨isGL2OInfty_mul hu.1 hv.1, ?_⟩
  change degK (∑ k : Fin 2, u.1 1 k * v.1 k 0) ≤ (-1 : ℤ)
  rw [Fin.sum_univ_two]
  refine le_trans (degK_add_le _ _) (max_le ?_ ?_)
  · rw [degK_mul]
    exact (add_le_add hu.2 (hv.1.1 0 0)).trans (by simp)
  · rw [degK_mul]
    exact (add_le_add (hu.1.1 1 1) hv.2).trans (by simp)

lemma isIwahori_inv {u : GL (Fin 2) (RatFunc F)} (hu : IsIwahori u) :
    IsIwahori u⁻¹ := by
  refine ⟨isGL2OInfty_inv hu.1, ?_⟩
  have hdet_ne : u.det.1 ≠ 0 := u.det.ne_zero
  have hdet_eq : u.1.det = u.det.1 := rfl
  have hdet_int : RatFunc.intDegree u.det.1 = 0 := by
    have := hu.1.2
    rw [degK_of_ne_zero hdet_ne] at this
    exact WithBot.coe_injective this
  have hdet_inv : degK u.det.1⁻¹ = (0 : ℤ) := by
    rw [degK_inv _ hdet_ne, hdet_int]
    rfl
  have hinv_mat : u⁻¹.1 = u.det.1⁻¹ • Matrix.adjugate u.1 := by
    have h1 : u.1 * (u.det.1⁻¹ • Matrix.adjugate u.1) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, hdet_eq,
        smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    have h2 : u⁻¹.1 * (u.1 * (u.det.1⁻¹ • Matrix.adjugate u.1)) = u⁻¹.1 := by rw [h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc] at h2
    have h3 : u⁻¹.1 * u.1 = 1 := by
      change (u⁻¹ * u).1 = (1 : GL (Fin 2) (RatFunc F)).1
      rw [inv_mul_cancel]
    rw [h3, Matrix.one_mul] at h2
    exact h2.symm
  rw [hinv_mat]
  change degK (u.det.1⁻¹ * Matrix.adjugate u.1 1 0) ≤ (-1 : ℤ)
  rw [Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [degK_mul, hdet_inv, degK_neg]
  exact (add_le_add le_rfl hu.2).trans (by simp)

lemma isZTimesIwahori_one : IsZTimesIwahori (1 : GL (Fin 2) (RatFunc F)) :=
  ⟨1, 1, isIwahori_one, by simp [scalarGL_one]⟩

lemma isZTimesIwahori_of_isIwahori {u : GL (Fin 2) (RatFunc F)} (hu : IsIwahori u) :
    IsZTimesIwahori u :=
  ⟨1, u, hu, by simp [scalarGL_one]⟩

lemma isZTimesIwahori_mul {h₁ h₂ : GL (Fin 2) (RatFunc F)}
    (hh₁ : IsZTimesIwahori h₁) (hh₂ : IsZTimesIwahori h₂) :
    IsZTimesIwahori (h₁ * h₂) := by
  rcases hh₁ with ⟨l₁, u₁, hu₁, rfl⟩
  rcases hh₂ with ⟨l₂, u₂, hu₂, rfl⟩
  refine ⟨l₁ * l₂, u₁ * u₂, isIwahori_mul hu₁ hu₂, ?_⟩
  rw [scalarGL_mul, mul_assoc, ← mul_assoc u₁, ← scalarGL_mul_comm l₂ u₁, mul_assoc, mul_assoc]

lemma isZTimesIwahori_inv {h : GL (Fin 2) (RatFunc F)} (hh : IsZTimesIwahori h) :
    IsZTimesIwahori h⁻¹ := by
  rcases hh with ⟨l, u, hu, rfl⟩
  refine ⟨l⁻¹, u⁻¹, isIwahori_inv hu, ?_⟩
  rw [mul_inv_rev, scalarGL_inv, scalarGL_mul_comm]

lemma flipMat_mul_flipMat :
    (flipMat (F := F)) * flipMat = scalarGL (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flipMat, scalarGL, Matrix.mul_apply, Fin.sum_univ_two]

lemma isZTimesIwahori_conj_flipMat {h : GL (Fin 2) (RatFunc F)} (hh : IsZTimesIwahori h) :
    IsZTimesIwahori (flipMat⁻¹ * h * flipMat) := by
  rcases hh with ⟨l, u, hu, rfl⟩
  have hcomm : flipMat⁻¹ * (scalarGL l * u) * flipMat = scalarGL l * (flipMat⁻¹ * u * flipMat) := by
    rw [← mul_assoc flipMat⁻¹, ← scalarGL_mul_comm l flipMat⁻¹, mul_assoc, mul_assoc, mul_assoc]
  rw [hcomm]
  refine ⟨l, flipMat⁻¹ * u * flipMat, ?_, rfl⟩
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hinv_flip : (flipMat (F := F))⁻¹.1 = !![0, 1; (RatFunc.X : RatFunc F)⁻¹, 0] := by
    have hmul : (flipMat (F := F)).1 * !![0, 1; (RatFunc.X : RatFunc F)⁻¹, 0] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [flipMat, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hX]
    have h2 : (flipMat (F := F))⁻¹.1 * ((flipMat (F := F)).1 * !![0, 1; (RatFunc.X : RatFunc F)⁻¹, 0]) =
        (flipMat (F := F))⁻¹.1 := by rw [hmul, Matrix.mul_one]
    rw [← Matrix.mul_assoc] at h2
    have h3 : (flipMat (F := F))⁻¹.1 * (flipMat (F := F)).1 = 1 := by
      change ((flipMat (F := F))⁻¹ * flipMat).1 = 1
      rw [inv_mul_cancel]; rfl
    rw [h3, Matrix.one_mul] at h2
    exact h2.symm
  have hconj : (flipMat⁻¹ * u * flipMat).1 =
      !![u.1 1 1, (RatFunc.X : RatFunc F) * u.1 1 0;
         (RatFunc.X : RatFunc F)⁻¹ * u.1 0 1, u.1 0 0] := by
    change flipMat⁻¹.1 * u.1 * flipMat.1 = _
    rw [hinv_flip]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [flipMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        mul_comm, mul_inv_cancel_left₀ hX]
  have hdet : (flipMat⁻¹ * u * flipMat).det.1 = u.det.1 := by
    have h1 : (flipMat⁻¹ * u * flipMat).det.1 = (flipMat⁻¹).det.1 * u.det.1 * flipMat.det.1 := by
      simp [Matrix.GeneralLinearGroup.det]
    have h2 : ((flipMat (F := F))⁻¹).det.1 * flipMat.det.1 = 1 := by
      have : (((flipMat (F := F))⁻¹).det * flipMat.det).1 = (1 : (RatFunc F)ˣ).1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      exact this
    rw [h1]
    linear_combination u.det.1 * h2
  have hdegX : degK (RatFunc.X : RatFunc F) = (1 : ℤ) := degK_X
  have hdegXinv : degK (RatFunc.X : RatFunc F)⁻¹ = (-1 : ℤ) := by
    rw [degK_inv _ hX, RatFunc.intDegree_X]
  refine ⟨⟨fun i j => ?_, by rw [hdet]; exact hu.1.2⟩, ?_⟩
  · rw [hconj]
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hu.1.1 1 1
    · unfold IsOInfty
      rw [degK_mul, hdegX]
      refine (add_le_add le_rfl hu.2).trans ?_
      rw [← WithBot.coe_add]
      exact WithBot.coe_le_coe.mpr (by omega)
    · unfold IsOInfty
      rw [degK_mul, hdegXinv]
      refine (add_le_add le_rfl (hu.1.1 0 1)).trans ?_
      rw [← WithBot.coe_add]
      exact WithBot.coe_le_coe.mpr (by omega)
    · exact hu.1.1 0 0
  · rw [hconj]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [degK_mul, hdegXinv]
    refine (add_le_add le_rfl (hu.1.1 0 1)).trans ?_
    rw [← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr (by omega)

/-- Upper unipotent matrix $\begin{pmatrix} 1 & f \\ 0 & 1 \end{pmatrix} \in \mathrm{GL}_2(F[t])$. -/
noncomputable def gl2AUnip (f : F[X]) : GL (Fin 2) F[X] :=
  ⟨!![1, f; 0, 1], !![1, -f; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma gl2AUnip_val (f : F[X]) : (gl2AUnip f).1 = !![1, f; 0, 1] := rfl

lemma gl2AUnip_mul (f g : F[X]) : gl2AUnip f * gl2AUnip g = gl2AUnip (f + g) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2AUnip, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma gl2AUnip_zero : gl2AUnip (0 : F[X]) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2AUnip]

lemma gl2AUnip_inv (f : F[X]) : (gl2AUnip f)⁻¹ = gl2AUnip (-f) := by
  have h : gl2AUnip f * gl2AUnip (-f) = 1 := by
    rw [gl2AUnip_mul, add_neg_cancel, gl2AUnip_zero]
  exact (eq_inv_of_mul_eq_one_right h).symm

/-- Conjugating `gl2AUnip f` by `rayMat r` gives `!![1, f * t^{-r}; 0, 1]`. -/
lemma rayMat_inv_mul_gl2AUnip_mul_rayMat (r : ℕ) (f : F[X]) :
    ((rayMat r)⁻¹ * gl2AToK (gl2AUnip f) * rayMat r).1 =
      !![1, algebraMap F[X] (RatFunc F) f * (RatFunc.X : RatFunc F)⁻¹ ^ r; 0, 1] := by
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hinv_ray : (rayMat (F := F) r)⁻¹.1 = !![(RatFunc.X : RatFunc F)⁻¹ ^ r, 0; 0, 1] := by
    have hmul : (rayMat (F := F) r).1 * !![(RatFunc.X : RatFunc F)⁻¹ ^ r, 0; 0, 1] = 1 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [rayMat, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ (pow_ne_zero r hX)]
    have h2 : (rayMat (F := F) r)⁻¹.1 * ((rayMat (F := F) r).1 * !![(RatFunc.X : RatFunc F)⁻¹ ^ r, 0; 0, 1]) =
        (rayMat (F := F) r)⁻¹.1 := by rw [hmul, Matrix.mul_one]
    rw [← Matrix.mul_assoc] at h2
    have h3 : (rayMat (F := F) r)⁻¹.1 * (rayMat (F := F) r).1 = 1 := by
      change ((rayMat (F := F) r)⁻¹ * rayMat r).1 = 1
      rw [inv_mul_cancel]; rfl
    rw [h3, Matrix.one_mul] at h2
    exact h2.symm
  change (rayMat r)⁻¹.1 * (gl2AToK (gl2AUnip f)).1 * (rayMat r).1 = _
  rw [hinv_ray]
  ext i j
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [rayMat, gl2AToK, gl2AUnip, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      mul_comm, mul_inv_cancel₀ (pow_ne_zero r hX)]

/-- If `deg f ≤ r`, then `gl2AUnip f` stabilizes the ray edge `rayMat r` (i.e. its conjugate by
`rayMat r` lies in the Iwahori subgroup `IsIwahori`). -/
lemma isIwahori_rayMat_conj_unip {r : ℕ} {f : F[X]} (hf : f = 0 ∨ f.natDegree ≤ r) :
    IsIwahori ((rayMat r)⁻¹ * gl2AToK (gl2AUnip f) * rayMat r) := by
  have hmat := rayMat_inv_mul_gl2AUnip_mul_rayMat r f
  have hdet : ((rayMat r)⁻¹ * gl2AToK (gl2AUnip f) * rayMat r).det.1 = 1 := by
    have h1 : ((rayMat r)⁻¹ * gl2AToK (gl2AUnip f) * rayMat r).1.det = 1 := by
      rw [hmat]; simp
    exact h1
  refine ⟨⟨fun i j => ?_, by rw [hdet]; exact degK_one⟩, ?_⟩
  · rw [hmat]
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact isOInfty_one
    · rcases hf with rfl | hdeg
      · simp [isOInfty_zero]
      · by_cases hf0 : f = 0
        · subst hf0; simp [isOInfty_zero]
        · unfold IsOInfty
          rw [degK_mul, degK_algebraMap_poly_of_ne_zero hf0,
            degK_pow_of_ne_zero (inv_ne_zero RatFunc.X_ne_zero)]
          have hinvX : RatFunc.intDegree (RatFunc.X : RatFunc F)⁻¹ = -1 := by
            have h := degK_inv (RatFunc.X : RatFunc F) RatFunc.X_ne_zero
            rw [degK_of_ne_zero (inv_ne_zero RatFunc.X_ne_zero), RatFunc.intDegree_X] at h
            exact WithBot.coe_injective h
          rw [hinvX, ← WithBot.coe_add]
          exact WithBot.coe_le_coe.mpr (by omega)
    · exact isOInfty_zero
    · exact isOInfty_one
  · rw [hmat]
    change degK (0 : RatFunc F) ≤ (-1 : ℤ)
    rw [degK_zero]
    exact bot_le

end SubgroupClosure

section SerreReduction

variable {F : Type*} [Field F]

/-- Row max-degree of a pair of polynomials $(a, b) \in F[t]^2$. -/
def rowDeg (a b : F[X]) : ℕ := max a.natDegree b.natDegree

/-- Elementary swap matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}_2(F[t])$. -/
noncomputable def gl2ASwap : GL (Fin 2) F[X] :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma poly_coeff_mul_add_of_natDegree_le {d0 d1 : ℕ} {p q : F[X]}
    (hp : p.natDegree ≤ d0) (hq : q.natDegree ≤ d1) :
    (p * q).coeff (d0 + d1) = p.coeff d0 * q.coeff d1 := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d0, d1)]
  · intro x hx hne
    have hsum : x.1 + x.2 = d0 + d1 := Finset.mem_antidiagonal.mp hx
    have hgt : d0 < x.1 ∨ d1 < x.2 := by
      by_contra hle
      push Not at hle
      apply hne
      ext <;> dsimp <;> omega
    rcases hgt with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro hnot
    have hmem : (d0, d1) ∈ Finset.antidiagonal (d0 + d1) := Finset.mem_antidiagonal.mpr rfl
    exact absurd hmem hnot

/-- Euclidean row reduction on $M \in M_2(F[t])$ with $\det M \neq 0$: there exists
$\gamma \in \mathrm{GL}_2(F[t])$ such that $N = \gamma M$ has row degrees $d_0 \ge d_1$ and
$\deg(\det N) = d_0 + d_1$. -/
lemma poly_row_reduction (M : Matrix (Fin 2) (Fin 2) F[X]) (hdet : M.det ≠ 0) :
    ∃ (γ : GL (Fin 2) F[X]) (d0 d1 : ℕ),
      d1 ≤ d0 ∧
      rowDeg ((γ.1 * M) 0 0) ((γ.1 * M) 0 1) = d0 ∧
      rowDeg ((γ.1 * M) 1 0) ((γ.1 * M) 1 1) = d1 ∧
      (γ.1 * M).det.natDegree = d0 + d1 ∧
      ((γ.1 * M) 0 0).coeff d0 * ((γ.1 * M) 1 1).coeff d1 -
        ((γ.1 * M) 0 1).coeff d0 * ((γ.1 * M) 1 0).coeff d1 ≠ 0 := by
  classical
  -- Strong induction on rowDeg(row 0) + rowDeg(row 1)
  suffices h : ∀ S : ℕ, ∀ M : Matrix (Fin 2) (Fin 2) F[X],
      M.det ≠ 0 → rowDeg (M 0 0) (M 0 1) + rowDeg (M 1 0) (M 1 1) ≤ S →
      ∃ (γ : GL (Fin 2) F[X]) (d0 d1 : ℕ),
        d1 ≤ d0 ∧
        rowDeg ((γ.1 * M) 0 0) ((γ.1 * M) 0 1) = d0 ∧
        rowDeg ((γ.1 * M) 1 0) ((γ.1 * M) 1 1) = d1 ∧
        (γ.1 * M).det.natDegree = d0 + d1 ∧
        ((γ.1 * M) 0 0).coeff d0 * ((γ.1 * M) 1 1).coeff d1 -
          ((γ.1 * M) 0 1).coeff d0 * ((γ.1 * M) 1 0).coeff d1 ≠ 0 from
    h _ M hdet le_rfl
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro M hdet hS
    -- First reduce to the case rowDeg(row 1) ≤ rowDeg(row 0) by swapping rows if needed
    have hsorted : ∀ M' : Matrix (Fin 2) (Fin 2) F[X],
        M'.det ≠ 0 →
        rowDeg (M' 1 0) (M' 1 1) ≤ rowDeg (M' 0 0) (M' 0 1) →
        rowDeg (M' 0 0) (M' 0 1) + rowDeg (M' 1 0) (M' 1 1) ≤ S →
        ∃ (γ : GL (Fin 2) F[X]) (d0 d1 : ℕ),
          d1 ≤ d0 ∧
          rowDeg ((γ.1 * M') 0 0) ((γ.1 * M') 0 1) = d0 ∧
          rowDeg ((γ.1 * M') 1 0) ((γ.1 * M') 1 1) = d1 ∧
          (γ.1 * M').det.natDegree = d0 + d1 ∧
          ((γ.1 * M') 0 0).coeff d0 * ((γ.1 * M') 1 1).coeff d1 -
            ((γ.1 * M') 0 1).coeff d0 * ((γ.1 * M') 1 0).coeff d1 ≠ 0 := by
      intro M' hdet' hle' hS'
      set d0 := rowDeg (M' 0 0) (M' 0 1)
      set d1 := rowDeg (M' 1 0) (M' 1 1)
      set v00 := (M' 0 0).coeff d0
      set v01 := (M' 0 1).coeff d0
      set v10 := (M' 1 0).coeff d1
      set v11 := (M' 1 1).coeff d1
      have hd00 : (M' 0 0).natDegree ≤ d0 := le_max_left _ _
      have hd01 : (M' 0 1).natDegree ≤ d0 := le_max_right _ _
      have hd10 : (M' 1 0).natDegree ≤ d1 := le_max_left _ _
      have hd11 : (M' 1 1).natDegree ≤ d1 := le_max_right _ _
      by_cases hlead : v00 * v11 - v01 * v10 ≠ 0
      · -- Already reduced!
        refine ⟨1, d0, d1, hle', by simp [d0], by simp [d1], ?_, by simpa using hlead⟩
        simp only [Units.val_one, Matrix.one_mul]
        have hdet_eq : M'.det = M' 0 0 * M' 1 1 - M' 0 1 * M' 1 0 := Matrix.det_fin_two M'
        have hdeg_le : M'.det.natDegree ≤ d0 + d1 := by
          rw [hdet_eq]
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hd00 hd11)
          · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hd01 hd10)
        have hcoeff_det : M'.det.coeff (d0 + d1) = v00 * v11 - v01 * v10 := by
          rw [hdet_eq, Polynomial.coeff_sub,
            poly_coeff_mul_add_of_natDegree_le hd00 hd11,
            poly_coeff_mul_add_of_natDegree_le hd01 hd10]
        have hdeg_ge : d0 + d1 ≤ M'.det.natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_det]; exact hlead)
        exact le_antisymm hdeg_le hdeg_ge
      · -- Leading vectors are linearly dependent; reduce row 0 using row 1
        push Not at hlead
        have hrow1_ne : v10 ≠ 0 ∨ v11 ≠ 0 := by
          by_contra h0
          push Not at h0
          rcases h0 with ⟨h10, h11⟩
          have hm10 : M' 1 0 = 0 := by
            by_contra hne
            rcases eq_or_lt_of_le hd10 with heq | hlt
            · exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq]; exact h10)
            · have hm11 : (M' 1 1).natDegree = d1 := by
                dsimp only [d1, rowDeg] at hlt ⊢
                omega
              have hne11 : M' 1 1 ≠ 0 := by
                intro h0; rw [h0, Polynomial.natDegree_zero] at hm11; omega
              exact Polynomial.leadingCoeff_ne_zero.mpr hne11 (by rw [Polynomial.leadingCoeff, hm11]; exact h11)
          have hm11 : M' 1 1 = 0 := by
            by_contra hne
            rcases eq_or_lt_of_le hd11 with heq | hlt
            · exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq]; exact h11)
            · have hm10' : (M' 1 0).natDegree = d1 := by
                dsimp only [d1, rowDeg] at hlt ⊢
                omega
              rw [hm10, Polynomial.natDegree_zero] at hm10'
              omega
          apply hdet'
          rw [Matrix.det_fin_two, hm10, hm11]
          simp
        have hα : ∃ α : F, v00 = α * v10 ∧ v01 = α * v11 := by
          rcases hrow1_ne with h10 | h11
          · refine ⟨v00 / v10, by field_simp [h10], ?_⟩
            have h1 : v00 * v11 = v01 * v10 := sub_eq_zero.mp hlead
            field_simp [h10]
            linear_combination h1.symm
          · refine ⟨v01 / v11, ?_, by field_simp [h11]⟩
            have h1 : v00 * v11 = v01 * v10 := sub_eq_zero.mp hlead
            field_simp [h11]
            linear_combination h1
        obtain ⟨α, hα0, hα1⟩ := hα
        let shift : F[X] := Polynomial.C α * Polynomial.X ^ (d0 - d1)
        let E : GL (Fin 2) F[X] := gl2AUnip (-shift)
        let M'' : Matrix (Fin 2) (Fin 2) F[X] := E.1 * M'
        have hM''_det : M''.det ≠ 0 := by
          have : M''.det = M'.det := by
            dsimp only [M'', E, gl2AUnip]
            rw [Matrix.det_mul]
            simp
          rw [this]
          exact hdet'
        have hrow1_eq0 : M'' 1 0 = M' 1 0 := by
          simp [M'', E, gl2AUnip, Matrix.vecMul, dotProduct]
        have hrow1_eq1 : M'' 1 1 = M' 1 1 := by
          simp [M'', E, gl2AUnip, Matrix.vecMul, dotProduct]
        have hrow0_eq0 : M'' 0 0 = M' 0 0 - shift * M' 1 0 := by
          simp [M'', E, gl2AUnip, Matrix.vecMul, dotProduct, sub_eq_add_neg]
        have hrow0_eq1 : M'' 0 1 = M' 0 1 - shift * M' 1 1 := by
          simp [M'', E, gl2AUnip, Matrix.vecMul, dotProduct, sub_eq_add_neg]
        have hcoeff_shift : ∀ (q : F[X]) (k : ℕ), d0 ≤ k → q.natDegree ≤ d1 →
            (shift * q).coeff k = if k = d0 then α * q.coeff d1 else 0 := by
          intro q k hk hq
          dsimp only [shift]
          rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ (d0 - d1)),
            Polynomial.coeff_mul_X_pow']
          have hge : d0 - d1 ≤ k := by omega
          simp only [hge, ↓reduceIte]
          split_ifs with hkd0
          · subst hkd0
            have hsub : d0 - (d0 - d1) = d1 := by omega
            rw [hsub]
          · have hlt : d1 < k - (d0 - d1) := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hlt), mul_zero]
        have hlt_d0 : ∀ (p q : F[X]), p.natDegree ≤ d0 → q.natDegree ≤ d1 →
            p.coeff d0 = α * q.coeff d1 →
            (p - shift * q = 0) ∨ (p - shift * q).natDegree < d0 := by
          intro p q hp hq hcancel
          by_cases h0 : p - shift * q = 0
          · exact Or.inl h0
          · right
            by_contra hge
            push Not at hge
            set k := (p - shift * q).natDegree
            have hne_c : (p - shift * q).coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
            rw [Polynomial.coeff_sub, hcoeff_shift q k hge hq] at hne_c
            by_cases hkd0 : k = d0
            · simp only [hkd0, ↓reduceIte, hcancel, sub_self] at hne_c
              exact hne_c rfl
            · simp only [hkd0, ↓reduceIte, sub_zero] at hne_c
              have hlt : d0 < k := lt_of_le_of_ne hge (Ne.symm hkd0)
              exact hne_c (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hlt))
        have h0_lt := hlt_d0 (M' 0 0) (M' 1 0) hd00 hd10 hα0
        have h1_lt := hlt_d0 (M' 0 1) (M' 1 1) hd01 hd11 hα1
        have hd0_pos : 0 < d0 := by
          by_contra hd00'
          have hd0z : d0 = 0 := by omega
          have hm00 : M'' 0 0 = 0 := by
            rw [hrow0_eq0]
            rcases h0_lt with h | h
            · exact h
            · omega
          have hm01 : M'' 0 1 = 0 := by
            rw [hrow0_eq1]
            rcases h1_lt with h | h
            · exact h
            · omega
          apply hM''_det
          rw [Matrix.det_fin_two, hm00, hm01]
          simp
        have hnew_row0 : rowDeg (M'' 0 0) (M'' 0 1) < d0 := by
          unfold rowDeg
          rw [hrow0_eq0, hrow0_eq1]
          refine max_lt ?_ ?_
          · rcases h0_lt with h | h
            · rw [h, Polynomial.natDegree_zero]; exact hd0_pos
            · exact h
          · rcases h1_lt with h | h
            · rw [h, Polynomial.natDegree_zero]; exact hd0_pos
            · exact h
        have hnew_sum : rowDeg (M'' 0 0) (M'' 0 1) + rowDeg (M'' 1 0) (M'' 1 1) < S := by
          rw [hrow1_eq0, hrow1_eq1]
          omega
        obtain ⟨γ', d0', d1', hle'', hr0, hr1, hdet'', hlead''⟩ :=
          ih _ hnew_sum M'' hM''_det le_rfl
        have hmulM : (γ' * E).1 * M' = γ'.1 * M'' := Matrix.mul_assoc γ'.1 E.1 M'
        refine ⟨γ' * E, d0', d1', hle'', ?_, ?_, ?_, ?_⟩
        · rw [hmulM]; exact hr0
        · rw [hmulM]; exact hr1
        · rw [hmulM]; exact hdet''
        · rw [hmulM]; exact hlead''
    by_cases hle : rowDeg (M 1 0) (M 1 1) ≤ rowDeg (M 0 0) (M 0 1)
    · exact hsorted M hdet hle hS
    · let M' := gl2ASwap.1 * M
      have hM'00 : M' 0 0 = M 1 0 := by simp [M', gl2ASwap, Matrix.vecMul, dotProduct]
      have hM'01 : M' 0 1 = M 1 1 := by simp [M', gl2ASwap, Matrix.vecMul, dotProduct]
      have hM'10 : M' 1 0 = M 0 0 := by simp [M', gl2ASwap, Matrix.vecMul, dotProduct]
      have hM'11 : M' 1 1 = M 0 1 := by simp [M', gl2ASwap, Matrix.vecMul, dotProduct]
      have hdet' : M'.det ≠ 0 := by
        have : M'.det = -M.det := by
          dsimp only [M', gl2ASwap]
          rw [Matrix.det_mul]
          simp
        rw [this, neg_ne_zero]
        exact hdet
      have hle' : rowDeg (M' 1 0) (M' 1 1) ≤ rowDeg (M' 0 0) (M' 0 1) := by
        rw [hM'00, hM'01, hM'10, hM'11]; omega
      have hS' : rowDeg (M' 0 0) (M' 0 1) + rowDeg (M' 1 0) (M' 1 1) ≤ S := by
        rw [hM'00, hM'01, hM'10, hM'11]; omega
      obtain ⟨γ', d0', d1', hle'', hr0, hr1, hdet'', hlead''⟩ := hsorted M' hdet' hle' hS'
      have hmulM : (γ' * gl2ASwap).1 * M = γ'.1 * M' := Matrix.mul_assoc γ'.1 gl2ASwap.1 M
      refine ⟨γ' * gl2ASwap, d0', d1', hle'', ?_, ?_, ?_, ?_⟩
      · rw [hmulM]; exact hr0
      · rw [hmulM]; exact hr1
      · rw [hmulM]; exact hdet''
      · rw [hmulM]; exact hlead''

/-- Clear denominators of any $g \in \mathrm{GL}_2(F(t))$: there exists a nonzero polynomial
$D \in F[t]$ and $M \in M_2(F[t])$ with $M.\mathrm{det} \neq 0$ and
$g = D^{-1} \cdot M$. -/
lemma clear_denominators_gl2 (g : GL (Fin 2) (RatFunc F)) :
    ∃ (D : F[X]) (_hD : D ≠ 0) (M : Matrix (Fin 2) (Fin 2) F[X]),
      M.det ≠ 0 ∧
      ∀ i j : Fin 2, algebraMap F[X] (RatFunc F) D * g.1 i j = algebraMap F[X] (RatFunc F) (M i j) := by
  have hex : ∀ i j : Fin 2, ∃ (p q : F[X]), q ≠ 0 ∧
      algebraMap F[X] (RatFunc F) q * g.1 i j = algebraMap F[X] (RatFunc F) p := by
    intro i j
    refine ⟨(g.1 i j).num, (g.1 i j).denom, RatFunc.denom_ne_zero (g.1 i j), ?_⟩
    have h := RatFunc.num_div_denom (g.1 i j)
    have hq : algebraMap F[X] (RatFunc F) (g.1 i j).denom ≠ 0 :=
      (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
        (IsFractionRing.injective F[X] (RatFunc F))).2 (RatFunc.denom_ne_zero _)
    calc
      algebraMap F[X] (RatFunc F) (g.1 i j).denom * g.1 i j
          = algebraMap F[X] (RatFunc F) (g.1 i j).denom *
              (algebraMap F[X] (RatFunc F) (g.1 i j).num /
               algebraMap F[X] (RatFunc F) (g.1 i j).denom) := by rw [h]
      _ = algebraMap F[X] (RatFunc F) (g.1 i j).num := mul_div_cancel₀ _ hq
  let D : F[X] := (g.1 0 0).denom * (g.1 0 1).denom * (g.1 1 0).denom * (g.1 1 1).denom
  have hD : D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (RatFunc.denom_ne_zero _) (RatFunc.denom_ne_zero _))
      (RatFunc.denom_ne_zero _)) (RatFunc.denom_ne_zero _)
  let M : Matrix (Fin 2) (Fin 2) F[X] :=
    !![(g.1 0 0).num * (g.1 0 1).denom * (g.1 1 0).denom * (g.1 1 1).denom,
       (g.1 0 0).denom * (g.1 0 1).num * (g.1 1 0).denom * (g.1 1 1).denom;
       (g.1 0 0).denom * (g.1 0 1).denom * (g.1 1 0).num * (g.1 1 1).denom,
       (g.1 0 0).denom * (g.1 0 1).denom * (g.1 1 0).denom * (g.1 1 1).num]
  have hrel : ∀ i j : Fin 2,
      algebraMap F[X] (RatFunc F) D * g.1 i j = algebraMap F[X] (RatFunc F) (M i j) := by
    have hnd : ∀ i j : Fin 2,
        algebraMap F[X] (RatFunc F) (g.1 i j).denom * g.1 i j =
          algebraMap F[X] (RatFunc F) (g.1 i j).num := by
      intro i j
      have hq : algebraMap F[X] (RatFunc F) (g.1 i j).denom ≠ 0 :=
        (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
          (IsFractionRing.injective F[X] (RatFunc F))).2 (RatFunc.denom_ne_zero _)
      calc
        algebraMap F[X] (RatFunc F) (g.1 i j).denom * g.1 i j
            = algebraMap F[X] (RatFunc F) (g.1 i j).denom *
                (algebraMap F[X] (RatFunc F) (g.1 i j).num /
                 algebraMap F[X] (RatFunc F) (g.1 i j).denom) := by
                rw [RatFunc.num_div_denom]
        _ = algebraMap F[X] (RatFunc F) (g.1 i j).num := mul_div_cancel₀ _ hq
    intro i j
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp only [D, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]
    · calc
        _ = (algebraMap F[X] (RatFunc F) (g.1 0 0).denom * g.1 0 0) *
              algebraMap F[X] (RatFunc F) (g.1 0 1).denom *
              algebraMap F[X] (RatFunc F) (g.1 1 0).denom *
              algebraMap F[X] (RatFunc F) (g.1 1 1).denom := by ring
        _ = _ := by rw [hnd 0 0]
    · calc
        _ = algebraMap F[X] (RatFunc F) (g.1 0 0).denom *
              (algebraMap F[X] (RatFunc F) (g.1 0 1).denom * g.1 0 1) *
              algebraMap F[X] (RatFunc F) (g.1 1 0).denom *
              algebraMap F[X] (RatFunc F) (g.1 1 1).denom := by ring
        _ = _ := by rw [hnd 0 1]
    · calc
        _ = algebraMap F[X] (RatFunc F) (g.1 0 0).denom *
              algebraMap F[X] (RatFunc F) (g.1 0 1).denom *
              (algebraMap F[X] (RatFunc F) (g.1 1 0).denom * g.1 1 0) *
              algebraMap F[X] (RatFunc F) (g.1 1 1).denom := by ring
        _ = _ := by rw [hnd 1 0]
    · calc
        _ = algebraMap F[X] (RatFunc F) (g.1 0 0).denom *
              algebraMap F[X] (RatFunc F) (g.1 0 1).denom *
              algebraMap F[X] (RatFunc F) (g.1 1 0).denom *
              (algebraMap F[X] (RatFunc F) (g.1 1 1).denom * g.1 1 1) := by ring
        _ = _ := by rw [hnd 1 1]
  have hMdet : M.det ≠ 0 := by
    intro h0
    have hmap : algebraMap F[X] (RatFunc F) M.det = 0 := by rw [h0, map_zero]
    have hdet_eq : algebraMap F[X] (RatFunc F) M.det =
        (algebraMap F[X] (RatFunc F) D) ^ 2 * g.det.1 := by
      have hgdet : g.det.1 = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := Matrix.det_fin_two g.1
      rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, ← hrel 0 0, ← hrel 1 1,
        ← hrel 0 1, ← hrel 1 0, hgdet]
      ring
    rw [hdet_eq] at hmap
    have hDK : algebraMap F[X] (RatFunc F) D ≠ 0 :=
      (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
        (IsFractionRing.injective F[X] (RatFunc F))).2 hD
    exact mul_ne_zero (pow_ne_zero 2 hDK) g.det.ne_zero hmap
  exact ⟨D, hD, M, hMdet, hrel⟩

/-- **Serre's Vertex & Edge Reduction Theorem:**
Every $g \in \mathrm{GL}_2(F(t))$ decomposes as:
1. Vertex form: $g = \gamma \cdot g_r \cdot (\lambda u)$ with $\gamma \in \mathrm{GL}_2(F[t])$,
   $r \in \mathbb{N}$, $\lambda \in F(t)^\times$, and $u \in \mathrm{GL}_2(\mathcal{O}_\infty)$.
2. Edge form: $g = \gamma \cdot g_r \cdot h$ OR $g = \gamma \cdot g_r \cdot w \cdot h$ with
   $\gamma \in \mathrm{GL}_2(F[t])$, $r \in \mathbb{N}$, and $h \in K^\times \cdot \mathcal{I}_K$;
   moreover, if in (1) we already have $r = 0$, then in (2) we get the orientation-preserving
   form $g = \gamma' \cdot g_0 \cdot h$ (i.e. $h(g v_0) = 0 \implies g e_0 \in \mathrm{GL}_2(A) \cdot e_0$). -/
lemma serre_edge_and_vertex_reduction (g : GL (Fin 2) (RatFunc F)) :
    (∃ (γ : GL (Fin 2) F[X]) (r : ℕ) (lam : (RatFunc F)ˣ) (u : GL (Fin 2) (RatFunc F)),
      IsGL2OInfty u ∧ g = gl2AToK γ * rayMat r * scalarGL lam * u) ∧
    (∃ (γ : GL (Fin 2) F[X]) (r : ℕ) (h : GL (Fin 2) (RatFunc F)),
      IsZTimesIwahori h ∧ (g = gl2AToK γ * rayMat r * h ∨ g = gl2AToK γ * rayMat r * flipMat * h)) := by
  obtain ⟨D, hD, M, hMdet, hrel⟩ := clear_denominators_gl2 g
  obtain ⟨γ0, d0, d1, hle, hr0, hr1, hdetN, hlead⟩ := poly_row_reduction M hMdet
  set N : Matrix (Fin 2) (Fin 2) F[X] := γ0.1 * M
  set r : ℕ := d0 - d1
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hDK : algebraMap F[X] (RatFunc F) D ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).2 hD
  let lam : (RatFunc F)ˣ := Units.mk0 ((RatFunc.X : RatFunc F) ^ d1 / algebraMap F[X] (RatFunc F) D)
    (div_ne_zero (pow_ne_zero d1 hX) hDK)
  -- Construct u = !![N00 / t^{d0}, N01 / t^{d0}; N10 / t^{d1}, N11 / t^{d1}]
  let uMat : Matrix (Fin 2) (Fin 2) (RatFunc F) :=
    !![algebraMap F[X] (RatFunc F) (N 0 0) / (RatFunc.X : RatFunc F) ^ d0,
       algebraMap F[X] (RatFunc F) (N 0 1) / (RatFunc.X : RatFunc F) ^ d0;
       algebraMap F[X] (RatFunc F) (N 1 0) / (RatFunc.X : RatFunc F) ^ d1,
       algebraMap F[X] (RatFunc F) (N 1 1) / (RatFunc.X : RatFunc F) ^ d1]
  have huDet_eq : uMat.det =
      algebraMap F[X] (RatFunc F) N.det / (RatFunc.X : RatFunc F) ^ (d0 + d1) := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]
    simp only [uMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pow_add]
    field_simp [hX]
  have hNdet_ne : N.det ≠ 0 := by
    have : N.det = γ0.det.1 * M.det := by
      dsimp only [N]; rw [Matrix.det_mul]; rfl
    rw [this]
    exact mul_ne_zero γ0.det.ne_zero hMdet
  have hNdetK : algebraMap F[X] (RatFunc F) N.det ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).2 hNdet_ne
  have huDet_ne : uMat.det ≠ 0 := by
    rw [huDet_eq]
    exact div_ne_zero hNdetK (pow_ne_zero _ hX)
  let u : GL (Fin 2) (RatFunc F) := Matrix.GeneralLinearGroup.mkOfDetNeZero uMat huDet_ne
  have hdiv_oInfty : ∀ (p : F[X]) (d : ℕ), p.natDegree ≤ d →
      IsOInfty (algebraMap F[X] (RatFunc F) p / (RatFunc.X : RatFunc F) ^ d) := by
    intro p d hp
    by_cases hp0 : p = 0
    · subst hp0; simp [isOInfty_zero]
    · unfold IsOInfty
      rw [div_eq_mul_inv, degK_mul, degK_algebraMap_poly_of_ne_zero hp0,
        degK_inv _ (pow_ne_zero d hX)]
      have hpow : RatFunc.intDegree ((RatFunc.X : RatFunc F) ^ d) = (d : ℤ) := by
        have h := degK_pow_of_ne_zero hX d
        rw [degK_of_ne_zero (pow_ne_zero d hX), RatFunc.intDegree_X, mul_one] at h
        exact WithBot.coe_injective h
      rw [hpow, ← WithBot.coe_add]
      exact WithBot.coe_le_coe.mpr (by omega)
  have hu_gl2 : IsGL2OInfty u := by
    refine ⟨fun i j => ?_, ?_⟩
    · rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl
      · exact hdiv_oInfty _ _ (hr0 ▸ le_max_left _ _)
      · exact hdiv_oInfty _ _ (hr0 ▸ le_max_right _ _)
      · exact hdiv_oInfty _ _ (hr1 ▸ le_max_left _ _)
      · exact hdiv_oInfty _ _ (hr1 ▸ le_max_right _ _)
    · have hdetu : u.det.1 = uMat.det := rfl
      rw [hdetu, huDet_eq, div_eq_mul_inv, degK_mul, degK_algebraMap_poly_of_ne_zero hNdet_ne,
        degK_inv _ (pow_ne_zero _ hX)]
      have hpow : RatFunc.intDegree ((RatFunc.X : RatFunc F) ^ (d0 + d1)) = ((d0 + d1 : ℕ) : ℤ) := by
        have h := degK_pow_of_ne_zero hX (d0 + d1)
        rw [degK_of_ne_zero (pow_ne_zero _ hX), RatFunc.intDegree_X, mul_one] at h
        exact WithBot.coe_injective h
      rw [hpow, hdetN, ← WithBot.coe_add]
      simp
  -- Verify g = gl2AToK γ0⁻¹ * rayMat r * scalarGL lam * u
  have hg_eq : g = gl2AToK γ0⁻¹ * rayMat r * scalarGL lam * u := by
    have hleft : gl2AToK γ0 * g = rayMat r * scalarGL lam * u := by
      apply Units.ext
      ext i j
      have hNij : algebraMap F[X] (RatFunc F) D * (gl2AToK γ0 * g).1 i j =
          algebraMap F[X] (RatFunc F) (N i j) := by
        change algebraMap F[X] (RatFunc F) D * (∑ k : Fin 2, algebraMap F[X] (RatFunc F) (γ0.1 i k) * g.1 k j) =
          algebraMap F[X] (RatFunc F) (∑ k : Fin 2, γ0.1 i k * M k j)
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, ← hrel k j]
        ring
      have hmul_eq : (gl2AToK γ0 * g).1 i j =
          algebraMap F[X] (RatFunc F) (N i j) / algebraMap F[X] (RatFunc F) D := by
        rw [← hNij, mul_div_cancel_left₀ _ hDK]
      rw [hmul_eq]
      have hd0_eq : r + d1 = d0 := Nat.sub_add_cancel hle
      have hmul_rhs : ∀ a b : Fin 2,
          (rayMat r * scalarGL lam * u).1 a b =
            (if a = 0 then (RatFunc.X : RatFunc F) ^ r else 1) * lam.1 * uMat a b := by
        intro a b
        rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
          simp [rayMat, scalarGL, u, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul_rhs i j]
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp only [uMat, lam, Units.val_mk0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, one_ne_zero, one_mul]
      · rw [← hd0_eq, pow_add]; field_simp [hX, hDK]
      · rw [← hd0_eq, pow_add]; field_simp [hX, hDK]
      · field_simp [hX, hDK]
      · field_simp [hX, hDK]
    calc
      g = gl2AToK γ0⁻¹ * (gl2AToK γ0 * g) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      _ = gl2AToK γ0⁻¹ * (rayMat r * scalarGL lam * u) := by rw [hleft]
      _ = gl2AToK γ0⁻¹ * rayMat r * scalarGL lam * u := by group
  refine ⟨⟨γ0⁻¹, r, lam, u, hu_gl2, hg_eq⟩, ?_⟩
  -- Now deduce the edge form from u and the leading vectors (v00, v01), (v10, v11)
  set v00 := (N 0 0).coeff d0
  set v01 := (N 0 1).coeff d0
  set v10 := (N 1 0).coeff d1
  set v11 := (N 1 1).coeff d1
  have hdiv_lt : ∀ (p : F[X]) (d : ℕ), p.natDegree ≤ d → p.coeff d = 0 →
      degK (algebraMap F[X] (RatFunc F) p / (RatFunc.X : RatFunc F) ^ d) ≤ (-1 : ℤ) := by
    intro p d hp hc
    by_cases hp0 : p = 0
    · subst hp0; rw [map_zero, zero_div, degK_zero]; exact bot_le
    · have hlt : p.natDegree < d := by
        refine lt_of_le_of_ne hp ?_
        intro heq
        exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (by rw [Polynomial.leadingCoeff, heq]; exact hc)
      rw [div_eq_mul_inv, degK_mul, degK_algebraMap_poly_of_ne_zero hp0,
        degK_inv _ (pow_ne_zero d hX)]
      have hpow : RatFunc.intDegree ((RatFunc.X : RatFunc F) ^ d) = (d : ℤ) := by
        have h := degK_pow_of_ne_zero hX d
        rw [degK_of_ne_zero (pow_ne_zero d hX), RatFunc.intDegree_X, mul_one] at h
        exact WithBot.coe_injective h
      rw [hpow, ← WithBot.coe_add]
      exact WithBot.coe_le_coe.mpr (by omega)
  by_cases hr0' : r = 0
  · -- r = 0: d0 = d1; use K0 = !![C v00, C v01; C v10, C v11] in GL_2(F) ⊂ GL_2(F[t])
    have hd_eq : d0 = d1 := by omega
    let detK0F : F := v00 * v11 - v01 * v10
    have hdetK0F : detK0F ≠ 0 := hlead
    let K0 : GL (Fin 2) F[X] :=
      ⟨!![Polynomial.C v00, Polynomial.C v01; Polynomial.C v10, Polynomial.C v11],
       !![Polynomial.C (detK0F⁻¹ * v11), Polynomial.C (-(detK0F⁻¹ * v01));
          Polynomial.C (-(detK0F⁻¹ * v10)), Polynomial.C (detK0F⁻¹ * v00)],
        by
          apply Matrix.ext; intro i j
          rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
              zero_ne_one, one_ne_zero, not_false_eq_true]
          · rw [← map_mul, ← map_mul, ← map_add, ← map_one (Polynomial.C (R := F))]
            exact congrArg Polynomial.C (by
              rw [show v00 * (detK0F⁻¹ * v11) + v01 * -(detK0F⁻¹ * v10) = detK0F⁻¹ * detK0F by
                dsimp only [detK0F]; ring, inv_mul_cancel₀ hdetK0F])
          · rw [← map_mul, ← map_mul, ← map_add, ← map_zero (Polynomial.C (R := F))]
            exact congrArg Polynomial.C (by ring)
          · rw [← map_mul, ← map_mul, ← map_add, ← map_zero (Polynomial.C (R := F))]
            exact congrArg Polynomial.C (by ring)
          · rw [← map_mul, ← map_mul, ← map_add, ← map_one (Polynomial.C (R := F))]
            exact congrArg Polynomial.C (by
              rw [show v10 * -(detK0F⁻¹ * v01) + v11 * (detK0F⁻¹ * v00) = detK0F⁻¹ * detK0F by
                dsimp only [detK0F]; ring, inv_mul_cancel₀ hdetK0F]),
        by
          apply Matrix.ext; intro i j
          rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
              zero_ne_one, one_ne_zero, not_false_eq_true]
          · rw [← map_mul, ← map_mul, ← map_add, ← map_one (Polynomial.C (R := F))]
            exact congrArg Polynomial.C (by
              rw [show detK0F⁻¹ * v11 * v00 + -(detK0F⁻¹ * v01) * v10 = detK0F⁻¹ * detK0F by
                dsimp only [detK0F]; ring, inv_mul_cancel₀ hdetK0F])
          · rw [← map_mul, ← map_mul, ← map_add, ← map_zero (Polynomial.C (R := F))]
            exact congrArg Polynomial.C (by ring)
          · rw [← map_mul, ← map_mul, ← map_add, ← map_zero (Polynomial.C (R := F))]
            exact congrArg Polynomial.C (by ring)
          · rw [← map_mul, ← map_mul, ← map_add, ← map_one (Polynomial.C (R := F))]
            exact congrArg Polynomial.C (by
              rw [show -(detK0F⁻¹ * v10) * v01 + detK0F⁻¹ * v00 * v11 = detK0F⁻¹ * detK0F by
                dsimp only [detK0F]; ring, inv_mul_cancel₀ hdetK0F])⟩
    have hK0_gl2O : IsGL2OInfty (gl2AToK K0) := by
      have hC_isO : ∀ c : F, IsOInfty (algebraMap F[X] (RatFunc F) (Polynomial.C c)) := by
        intro c
        by_cases hc : c = 0
        · simp [hc, isOInfty_zero]
        · unfold IsOInfty
          rw [degK_algebraMap_poly_of_ne_zero (Polynomial.C_ne_zero.mpr hc), Polynomial.natDegree_C]
          exact le_rfl
      refine ⟨fun i j => ?_, ?_⟩
      · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          exact hC_isO _
      · rw [degK_of_ne_zero (gl2AToK K0).det.ne_zero, gl2AToK_det_intDegree]
    let u' : GL (Fin 2) (RatFunc F) := (gl2AToK K0)⁻¹ * u
    have hu'_iw : IsIwahori u' := by
      refine ⟨isGL2OInfty_mul (isGL2OInfty_inv hK0_gl2O) hu_gl2, ?_⟩
      have hu'10 : u'.1 1 0 =
          algebraMap F[X] (RatFunc F) (Polynomial.C detK0F⁻¹) *
            (algebraMap F[X] (RatFunc F) (Polynomial.C v00 * N 1 0 - Polynomial.C v10 * N 0 0) /
              (RatFunc.X : RatFunc F) ^ d1) := by
        have hK0inv : (gl2AToK K0)⁻¹ = gl2AToK K0⁻¹ := (map_inv gl2AToK K0).symm
        change ((gl2AToK K0)⁻¹.1 * u.1) 1 0 = _
        rw [hK0inv]
        have hu00 : u.1 0 0 = algebraMap F[X] (RatFunc F) (N 0 0) / (RatFunc.X : RatFunc F) ^ d1 := by
          rw [← hd_eq]; rfl
        have hu10 : u.1 1 0 = algebraMap F[X] (RatFunc F) (N 1 0) / (RatFunc.X : RatFunc F) ^ d1 := rfl
        have hk10 : (gl2AToK K0⁻¹).1 1 0 = algebraMap F[X] (RatFunc F) (Polynomial.C (-(detK0F⁻¹ * v10))) := rfl
        have hk11 : (gl2AToK K0⁻¹).1 1 1 = algebraMap F[X] (RatFunc F) (Polynomial.C (detK0F⁻¹ * v00)) := rfl
        rw [Matrix.mul_apply, Fin.sum_univ_two, hk10, hk11, hu00, hu10]
        simp only [map_neg, map_mul, map_sub]
        ring
      rw [hu'10, degK_mul]
      have hdetC_ne : Polynomial.C detK0F⁻¹ ≠ (0 : F[X]) := Polynomial.C_ne_zero.mpr (inv_ne_zero hdetK0F)
      have hdet_deg0 : degK (algebraMap F[X] (RatFunc F) (Polynomial.C detK0F⁻¹)) = (0 : ℤ) := by
        rw [degK_algebraMap_poly_of_ne_zero hdetC_ne, Polynomial.natDegree_C]
        rfl
      rw [hdet_deg0]
      have hnum_deg : (Polynomial.C v00 * N 1 0 - Polynomial.C v10 * N 0 0).natDegree ≤ d1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact hr1 ▸ le_max_left _ _)
        · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add, ← hd_eq]; exact hr0 ▸ le_max_left _ _)
      have hnum_coeff : (Polynomial.C v00 * N 1 0 - Polynomial.C v10 * N 0 0).coeff d1 = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        dsimp only [v00, v10]
        rw [hd_eq]; ring
      exact (add_le_add le_rfl (hdiv_lt _ _ hnum_deg hnum_coeff)).trans (by simp)
    refine ⟨γ0⁻¹ * K0, 0, scalarGL lam * u', ⟨lam, u', hu'_iw, rfl⟩, Or.inl ?_⟩
    have hray0 : rayMat (F := F) 0 = 1 := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rayMat]
    rw [hg_eq, hr0', hray0, map_mul]
    simp only [mul_one, u']
    calc gl2AToK γ0⁻¹ * scalarGL lam * u
        = gl2AToK γ0⁻¹ * (scalarGL lam * gl2AToK K0) * ((gl2AToK K0)⁻¹ * u) := by group
      _ = gl2AToK γ0⁻¹ * (gl2AToK K0 * scalarGL lam) * ((gl2AToK K0)⁻¹ * u) := by
            rw [scalarGL_mul_comm lam (gl2AToK K0)]
      _ = gl2AToK γ0⁻¹ * gl2AToK K0 * (scalarGL lam * ((gl2AToK K0)⁻¹ * u)) := by group
  · -- r ≥ 1
    by_cases hv10 : v10 = 0
    · -- Already Iwahori!
      have hu_iw : IsIwahori u := by
        refine ⟨hu_gl2, ?_⟩
        exact hdiv_lt (N 1 0) d1 (hr1 ▸ le_max_left _ _) hv10
      exact ⟨γ0⁻¹, r, scalarGL lam * u, ⟨lam, u, hu_iw, rfl⟩, Or.inl (by rw [hg_eq]; group)⟩
    · -- Downward edge: use U = gl2AUnip (C (v00 / v10) * X^r) and flipMat!
      let α : F := v00 / v10
      let U : GL (Fin 2) F[X] := gl2AUnip (Polynomial.C α * Polynomial.X ^ r)
      have hr_ge : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0'
      have hray_split : rayMat (F := F) r = rayMat (r - 1) * rayMat 1 := by
        apply Units.ext; ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [rayMat, Matrix.mul_apply, Fin.sum_univ_two]
        rw [← pow_succ, Nat.sub_add_cancel hr_ge]
      let u' : GL (Fin 2) (RatFunc F) := flipMat⁻¹ * rayMat 1 * ((rayMat r)⁻¹ * (gl2AToK U)⁻¹ * rayMat r) * u
      have hu'_eq : u'.1 =
          !![u.1 1 0, u.1 1 1;
             u.1 0 0 - algebraMap F[X] (RatFunc F) (Polynomial.C α) * u.1 1 0,
             u.1 0 1 - algebraMap F[X] (RatFunc F) (Polynomial.C α) * u.1 1 1] := by
        have hconjU : ((rayMat r)⁻¹ * (gl2AToK U)⁻¹ * rayMat r).1 =
            !![1, -algebraMap F[X] (RatFunc F) (Polynomial.C α); 0, 1] := by
          have hUinv : (gl2AToK U)⁻¹ = gl2AToK (gl2AUnip (-(Polynomial.C α * Polynomial.X ^ r))) := by
            rw [← map_inv]; congr 1; exact gl2AUnip_inv _
          rw [hUinv, rayMat_inv_mul_gl2AUnip_mul_rayMat]
          ext i j
          rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            simp [map_neg, map_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hX)]
        have hflip_ray1 : ((flipMat (F := F))⁻¹ * rayMat 1).1 = !![0, 1; 1, 0] := by
          have hmul : (flipMat (F := F)).1 * !![0, 1; 1, 0] = (rayMat 1).1 := by
            ext i j; rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
              simp [flipMat, rayMat, Matrix.mul_apply, Fin.sum_univ_two]
          have h2 : (flipMat (F := F))⁻¹.1 * ((flipMat (F := F)).1 * !![0, 1; 1, 0]) =
              (flipMat (F := F))⁻¹.1 * (rayMat 1).1 := congrArg _ hmul
          rw [← Matrix.mul_assoc] at h2
          have h3 : (flipMat (F := F))⁻¹.1 * (flipMat (F := F)).1 = 1 := by
            change ((flipMat (F := F))⁻¹ * flipMat).1 = 1; rw [inv_mul_cancel]; rfl
          rw [h3, Matrix.one_mul] at h2
          exact h2.symm
        change (flipMat⁻¹ * rayMat 1).1 * ((rayMat r)⁻¹ * (gl2AToK U)⁻¹ * rayMat r).1 * u.1 = _
        rw [hflip_ray1, hconjU]
        ext i j
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
      have hu'_iw : IsIwahori u' := by
        have hCα_oInfty : IsOInfty (algebraMap F[X] (RatFunc F) (Polynomial.C α)) := by
          by_cases hα0 : α = 0
          · rw [hα0]; simp [isOInfty_zero]
          · unfold IsOInfty
            rw [degK_algebraMap_poly_of_ne_zero (Polynomial.C_ne_zero.mpr hα0), Polynomial.natDegree_C]
            rfl
        have hdet_u' : u'.det.1 = -u.det.1 := by
          have h1 : u'.1.det = -u.1.det := by
            rw [hu'_eq, Matrix.det_fin_two_of, Matrix.det_fin_two]
            ring
          exact h1
        refine ⟨⟨fun i j => ?_, by rw [hdet_u', degK_neg]; exact hu_gl2.2⟩, ?_⟩
        · rw [hu'_eq]
          rcases fin2_cases i with rfl | rfl <;>
            rcases fin2_cases j with rfl | rfl <;>
            simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          · exact hu_gl2.1 1 0
          · exact hu_gl2.1 1 1
          · exact isOInfty_sub (hu_gl2.1 0 0) (isOInfty_mul hCα_oInfty (hu_gl2.1 1 0))
          · exact isOInfty_sub (hu_gl2.1 0 1) (isOInfty_mul hCα_oInfty (hu_gl2.1 1 1))
        · rw [hu'_eq]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hd0_eq : d1 + r = d0 := by omega
          have hu00 : u.1 0 0 = algebraMap F[X] (RatFunc F) (N 0 0) / (RatFunc.X : RatFunc F) ^ d0 := rfl
          have hu10 : u.1 1 0 = algebraMap F[X] (RatFunc F) (N 1 0) / (RatFunc.X : RatFunc F) ^ d1 := rfl
          have hval : u.1 0 0 - algebraMap F[X] (RatFunc F) (Polynomial.C α) * u.1 1 0 =
              algebraMap F[X] (RatFunc F) (N 0 0 - Polynomial.C α * Polynomial.X ^ r * N 1 0) /
                (RatFunc.X : RatFunc F) ^ d0 := by
            rw [hu00, hu10, map_sub, map_mul, map_mul, map_pow, RatFunc.algebraMap_X, ← hd0_eq, pow_add]
            field_simp [hX]
          rw [hval]
          have hdeg_le : (N 0 0 - Polynomial.C α * Polynomial.X ^ r * N 1 0).natDegree ≤ d0 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (hr0 ▸ le_max_left _ _) ?_)
            calc
              (Polynomial.C α * Polynomial.X ^ r * N 1 0).natDegree
                  ≤ (Polynomial.C α * Polynomial.X ^ r).natDegree + (N 1 0).natDegree :=
                    Polynomial.natDegree_mul_le
              _ ≤ (Polynomial.C α).natDegree + (Polynomial.X ^ r : F[X]).natDegree + d1 :=
                    Nat.add_le_add Polynomial.natDegree_mul_le (hr1 ▸ le_max_left _ _)
              _ = 0 + r + d1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
              _ = d0 := by omega
          have hcoeff0 : (N 0 0 - Polynomial.C α * Polynomial.X ^ r * N 1 0).coeff d0 = 0 := by
            rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
              mul_comm (Polynomial.X ^ r), Polynomial.coeff_mul_X_pow']
            have hge_r : r ≤ d0 := by omega
            simp only [hge_r, ↓reduceIte]
            have hsub : d0 - r = d1 := by omega
            rw [hsub]
            change v00 - α * v10 = 0
            dsimp only [α]
            field_simp [hv10]
            ring
          exact hdiv_lt _ _ hdeg_le hcoeff0
      refine ⟨γ0⁻¹ * U, r - 1, scalarGL lam * u', ⟨lam, u', hu'_iw, rfl⟩, Or.inr ?_⟩
      have hkey : rayMat r * u = gl2AToK U * rayMat (r - 1) * flipMat * u' := by
        dsimp only [u']
        rw [hray_split]
        group
      rw [hg_eq, map_mul]
      calc gl2AToK γ0⁻¹ * rayMat r * scalarGL lam * u
          = gl2AToK γ0⁻¹ * (rayMat r * scalarGL lam) * u := by group
        _ = gl2AToK γ0⁻¹ * (scalarGL lam * rayMat r) * u := by rw [← scalarGL_mul_comm lam (rayMat r)]
        _ = gl2AToK γ0⁻¹ * scalarGL lam * (rayMat r * u) := by group
        _ = gl2AToK γ0⁻¹ * scalarGL lam * (gl2AToK U * rayMat (r - 1) * flipMat * u') := by rw [hkey]
        _ = gl2AToK γ0⁻¹ * (scalarGL lam * (gl2AToK U * rayMat (r - 1) * flipMat)) * u' := by group
        _ = gl2AToK γ0⁻¹ * ((gl2AToK U * rayMat (r - 1) * flipMat) * scalarGL lam) * u' := by
              rw [scalarGL_mul_comm lam]
        _ = gl2AToK γ0⁻¹ * gl2AToK U * rayMat (r - 1) * flipMat * (scalarGL lam * u') := by group

lemma serre_vertex_reduction (g : GL (Fin 2) (RatFunc F)) :
    ∃ (γ : GL (Fin 2) F[X]) (r : ℕ) (lam : (RatFunc F)ˣ) (u : GL (Fin 2) (RatFunc F)),
      IsGL2OInfty u ∧ g = gl2AToK γ * rayMat r * scalarGL lam * u :=
  (serre_edge_and_vertex_reduction g).1

lemma serre_edge_reduction (g : GL (Fin 2) (RatFunc F)) :
    ∃ (γ : GL (Fin 2) F[X]) (r : ℕ) (h : GL (Fin 2) (RatFunc F)),
      IsZTimesIwahori h ∧ (g = gl2AToK γ * rayMat r * h ∨ g = gl2AToK γ * rayMat r * flipMat * h) :=
  (serre_edge_and_vertex_reduction g).2

/-- If a `GL2ACochain` vanishes on all cusp-ray edges `rayMat r`, it vanishes identically. -/
lemma cochain_eq_zero_of_rayMat {n : ℕ} {m : ℤ} {L : Type*} [Field L] [Algebra (RatFunc F) L]
    (c : GL2ACochain F n m L) (h : ∀ r : ℕ, c.toFun (rayMat r) = 0) :
    c.toFun = 0 := by
  funext g
  obtain ⟨γ, r, h', hh', hcase⟩ := serre_edge_reduction g
  rcases hcase with rfl | rfl
  · rw [c.right_iwahori _ _ hh', c.left_gamma, h r, symAct_zero]
    rfl
  · rw [c.right_iwahori _ _ hh', c.antisym, c.left_gamma, h r, symAct_zero, neg_zero]
    rfl

end SerreReduction

section HeightDrop

variable {F : Type*} [Field F]

/-- **Step 3 (`height_drop_le`):** If $\gamma_b v_r = \gamma v_{r'}$ (i.e.
`heckeDown P hP b * rayMat r = gl2AToK γ * rayMat r' * scalarGL lam * u` with `IsGL2OInfty u`),
then $r - r' \le \deg P$. (4-line determinant + first-column proof.) -/
lemma height_drop_le {P : F[X]} (hP : P ≠ 0) (b : F[X]) (r r' : ℕ)
    (γ : GL (Fin 2) F[X]) (lam : (RatFunc F)ˣ) {u : GL (Fin 2) (RatFunc F)}
    (hu : IsGL2OInfty u)
    (heq : heckeDown P hP b * rayMat r = gl2AToK γ * rayMat r' * scalarGL lam * u) :
    (r : ℤ) - (r' : ℤ) ≤ (P.natDegree : ℤ) := by
  set M : GL (Fin 2) (RatFunc F) := (gl2AToK γ)⁻¹ * heckeDown P hP b * rayMat r
  have hM_eq : M = rayMat r' * scalarGL lam * u := by
    dsimp only [M]
    rw [mul_assoc, heq]
    group
  -- 1. Determinant degree: r + deg P = r' + 2 * deg(lam)
  have hdet_lhs : RatFunc.intDegree M.det.1 = (r : ℤ) + (P.natDegree : ℤ) := by
    have h1 : M.det.1 = (gl2AToK γ)⁻¹.det.1 * (heckeDown P hP b).det.1 * (rayMat r).det.1 := by
      simp [M, Matrix.GeneralLinearGroup.det]
    have hg0 : RatFunc.intDegree (gl2AToK γ)⁻¹.det.1 = 0 := by
      have : (gl2AToK γ)⁻¹ = gl2AToK γ⁻¹ := (map_inv gl2AToK γ).symm
      rw [this]; exact gl2AToK_det_intDegree γ⁻¹
    have hdP : RatFunc.intDegree (heckeDown P hP b).det.1 = (P.natDegree : ℤ) := by
      have h : (heckeDown P hP b).det.1 = algebraMap F[X] (RatFunc F) P := by
        simp [heckeDown, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two_of]
      rw [h, RatFunc.intDegree_polynomial]
    have hdr : RatFunc.intDegree (rayMat (F := F) r).det.1 = (r : ℤ) := by
      have h : (rayMat (F := F) r).det.1 = (RatFunc.X : RatFunc F) ^ r := by
        simp [rayMat, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two_of]
      rw [h]
      have hp := degK_pow_of_ne_zero (RatFunc.X_ne_zero (K := F)) r
      rw [degK_of_ne_zero (pow_ne_zero r RatFunc.X_ne_zero), RatFunc.intDegree_X, mul_one] at hp
      exact WithBot.coe_injective hp
    rw [h1, RatFunc.intDegree_mul (mul_ne_zero (gl2AToK γ)⁻¹.det.ne_zero (heckeDown P hP b).det.ne_zero)
      (rayMat r).det.ne_zero,
      RatFunc.intDegree_mul (gl2AToK γ)⁻¹.det.ne_zero (heckeDown P hP b).det.ne_zero,
      hg0, hdP, hdr]
    ring
  have hdet_rhs : RatFunc.intDegree M.det.1 = (r' : ℤ) + 2 * RatFunc.intDegree lam.1 := by
    rw [hM_eq]
    have h1 : (rayMat r' * scalarGL lam * u).det.1 =
        (rayMat r').det.1 * lam.1 ^ 2 * u.det.1 := by
      have h2 : (rayMat r' * scalarGL lam * u).det.1 =
          (rayMat r').det.1 * (scalarGL lam).det.1 * u.det.1 := by
        simp [Matrix.GeneralLinearGroup.det]
      rw [h2, scalarGL_det]
    have hdr' : RatFunc.intDegree (rayMat (F := F) r').det.1 = (r' : ℤ) := by
      have h : (rayMat (F := F) r').det.1 = (RatFunc.X : RatFunc F) ^ r' := by
        simp [rayMat, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two_of]
      rw [h]
      have hp := degK_pow_of_ne_zero (RatFunc.X_ne_zero (K := F)) r'
      rw [degK_of_ne_zero (pow_ne_zero r' RatFunc.X_ne_zero), RatFunc.intDegree_X, mul_one] at hp
      exact WithBot.coe_injective hp
    have hu0 : RatFunc.intDegree u.det.1 = 0 := by
      have := hu.2
      rw [degK_of_ne_zero u.det.ne_zero] at this
      exact WithBot.coe_injective this
    rw [h1, RatFunc.intDegree_mul (mul_ne_zero (rayMat r').det.ne_zero (pow_ne_zero 2 lam.ne_zero)) u.det.ne_zero,
      hu0, add_zero, RatFunc.intDegree_mul (rayMat r').det.ne_zero (pow_ne_zero 2 lam.ne_zero),
      hdr', pow_two, RatFunc.intDegree_mul lam.ne_zero lam.ne_zero]
    ring
  -- 2. First column of M: at least one entry has degK ≥ r
  have hcol0 : ∃ i : Fin 2, ((r : ℤ) : WithBot ℤ) ≤ degK (M.1 i 0) := by
    have hcol_ne : (γ⁻¹.1 0 0 : F[X]) ≠ 0 ∨ (γ⁻¹.1 1 0 : F[X]) ≠ 0 := by
      by_contra h0
      push Not at h0
      have hdet0 : γ⁻¹.1.det = 0 := by
        rw [Matrix.det_fin_two, h0.1, h0.2]; simp
      exact γ⁻¹.det.ne_zero hdet0
    have hentry : ∀ i : Fin 2,
        M.1 i 0 = algebraMap F[X] (RatFunc F) (γ⁻¹.1 i 0) * (RatFunc.X : RatFunc F) ^ r := by
      intro i
      have hγinv : (gl2AToK γ)⁻¹ = gl2AToK γ⁻¹ := (map_inv gl2AToK γ).symm
      change (((gl2AToK γ)⁻¹ * heckeDown P hP b * rayMat r).1 i 0) = _
      rw [hγinv, Units.val_mul, Units.val_mul]
      have h0 : ∀ a b : Fin 2, (gl2AToK γ⁻¹).1 a b = algebraMap F[X] (RatFunc F) (γ⁻¹.1 a b) := fun _ _ => rfl
      have hD : (heckeDown P hP b).1 =
          !![1, algebraMap F[X] (RatFunc F) b; 0, algebraMap F[X] (RatFunc F) P] := rfl
      have hR : (rayMat r).1 = !![(RatFunc.X : RatFunc F) ^ r, 0; 0, 1] := rfl
      rw [hD, hR]
      rcases fin2_cases i with rfl | rfl <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one, h0]
    have hdeg_ge : ∀ i : Fin 2, (γ⁻¹.1 i 0 : F[X]) ≠ 0 → ((r : ℤ) : WithBot ℤ) ≤ degK (M.1 i 0) := by
      intro i hi
      rw [hentry i, degK_mul, degK_algebraMap_poly_of_ne_zero hi,
        degK_pow_of_ne_zero RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one, ← WithBot.coe_add]
      exact WithBot.coe_le_coe.mpr (by omega)
    rcases hcol_ne with h0 | h1
    · exact ⟨0, hdeg_ge 0 h0⟩
    · exact ⟨1, hdeg_ge 1 h1⟩
  -- 3. Upper bound on RHS entries: every entry of M has degK ≤ deg(lam) + r'
  have hrhs_le : ∀ i : Fin 2, degK (M.1 i 0) ≤ ((RatFunc.intDegree lam.1 + (r' : ℤ) : ℤ) : WithBot ℤ) := by
    intro i
    rw [hM_eq]
    rcases fin2_cases i with rfl | rfl
    · have h00 : (rayMat r' * scalarGL lam * u).1 0 0 =
          (RatFunc.X : RatFunc F) ^ r' * lam.1 * u.1 0 0 := by
        simp [rayMat, scalarGL, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00, degK_mul, degK_mul, degK_pow_of_ne_zero RatFunc.X_ne_zero,
        RatFunc.intDegree_X, mul_one, degK_of_ne_zero lam.ne_zero]
      refine le_trans (add_le_add le_rfl (hu.1 0 0)) ?_
      rw [← WithBot.coe_add, ← WithBot.coe_add]
      exact WithBot.coe_le_coe.mpr (by omega)
    · have h10 : (rayMat r' * scalarGL lam * u).1 1 0 = lam.1 * u.1 1 0 := by
        simp [rayMat, scalarGL, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h10, degK_mul, degK_of_ne_zero lam.ne_zero]
      refine le_trans (add_le_add le_rfl (hu.1 1 0)) ?_
      rw [← WithBot.coe_add]
      exact WithBot.coe_le_coe.mpr (by omega)
  -- 4. Combine: r ≤ deg(lam) + r' and 2 * deg(lam) = r + deg P - r' => r - r' ≤ deg P
  obtain ⟨i, hi⟩ := hcol0
  have hle_z : (r : ℤ) ≤ RatFunc.intDegree lam.1 + (r' : ℤ) :=
    WithBot.coe_le_coe.mp (le_trans hi (hrhs_le i))
  omega

/-- Specializing `height_drop_le` to $P = 1, b = 0$ gives uniqueness of Bruhat–Tits vertex height. -/
lemma rayMat_height_unique {r r' : ℕ} (γ : GL (Fin 2) F[X]) (lam : (RatFunc F)ˣ)
    {u : GL (Fin 2) (RatFunc F)} (hu : IsGL2OInfty u)
    (heq : rayMat r = gl2AToK γ * rayMat r' * scalarGL lam * u) :
    r = r' := by
  have h1 : heckeDown (1 : F[X]) one_ne_zero 0 = 1 := by
    apply Units.ext; apply Matrix.ext; intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [heckeDown]
  have hle1 : (r : ℤ) - (r' : ℤ) ≤ 0 := by
    have := height_drop_le (P := (1 : F[X])) one_ne_zero 0 r r' γ lam hu (by rw [h1, one_mul]; exact heq)
    simpa [Polynomial.natDegree_one] using this
  have hrev : rayMat r' = gl2AToK γ⁻¹ * rayMat r * scalarGL lam⁻¹ * u⁻¹ := by
    have h2 : (gl2AToK γ)⁻¹ * rayMat r * (scalarGL lam * u)⁻¹ = rayMat r' := by
      rw [heq]; group
    rw [← h2, map_inv, mul_inv_rev, scalarGL_inv]
    calc (gl2AToK γ)⁻¹ * rayMat r * (u⁻¹ * scalarGL lam⁻¹)
        = (gl2AToK γ)⁻¹ * rayMat r * (scalarGL lam⁻¹ * u⁻¹) := by rw [← scalarGL_mul_comm lam⁻¹ u⁻¹]
      _ = (gl2AToK γ)⁻¹ * rayMat r * scalarGL lam⁻¹ * u⁻¹ := by group
  have hle2 : (r' : ℤ) - (r : ℤ) ≤ 0 := by
    have := height_drop_le (P := (1 : F[X])) one_ne_zero 0 r' r γ⁻¹ lam⁻¹ (isGL2OInfty_inv hu)
      (by rw [h1, one_mul]; exact hrev)
    simpa [Polynomial.natDegree_one] using this
  omega

/-- If $g \in \mathrm{GL}_2(K)$ represents a Bruhat–Tits edge and $g v_0$ has height $r'$
(i.e. `g = gl2AToK γ * rayMat r' * scalarGL lam * u` with `IsGL2OInfty u`), then for any
`GL2ACochain c`, the tilted norm of `c(g)` at vertex `g v_0` (with height $r'$) is at most
`doubledW2Norm ν c`! -/
lemma doubledVertexNorm_cochain_le_doubledW2Norm [Fintype F]
    {n : ℕ} {m : ℤ} {L : Type*} [Field L] [Algebra (RatFunc F) L]
    (ν : InftyDegree F L) (c : GL2ACochain F n m L)
    (g : GL (Fin 2) (RatFunc F))
    (γv : GL (Fin 2) F[X]) (r' : ℕ) (lamv : (RatFunc F)ˣ) {uv : GL (Fin 2) (RatFunc F)}
    (huv : IsGL2OInfty uv)
    (hgv : g = gl2AToK γv * rayMat r' * scalarGL lamv * uv) :
    doubledVertexNorm ν m g (c.toFun g) +
        ((((Fintype.card F - 1 : ℕ) : ℝ) * (r' : ℝ) : ℝ) : WithBot ℝ) ≤
      doubledW2Norm ν c := by
  obtain ⟨γe, r2, h, hh, hcase⟩ := serre_edge_reduction g
  rcases hh with ⟨lame, ue, hue, rfl⟩
  rcases hcase with hge | hge
  · -- g = γe * rayMat r2 * scalarGL lame * ue => height r' = r2
    have hrel : rayMat r' = gl2AToK (γv⁻¹ * γe) * rayMat r2 * scalarGL (lame * lamv⁻¹) * (ue * uv⁻¹) := by
      have : gl2AToK γv * rayMat r' * scalarGL lamv * uv = gl2AToK γe * rayMat r2 * (scalarGL lame * ue) :=
        hgv.symm.trans hge
      rw [map_mul, map_inv, scalarGL_mul]
      have h3 : rayMat r' = (gl2AToK γv)⁻¹ * (gl2AToK γe * rayMat r2 * (scalarGL lame * ue)) * uv⁻¹ * scalarGL lamv⁻¹ := by
        rw [← scalarGL_inv, ← this]; group
      rw [h3]
      calc (gl2AToK γv)⁻¹ * (gl2AToK γe * rayMat r2 * (scalarGL lame * ue)) * uv⁻¹ * scalarGL lamv⁻¹
          = (gl2AToK γv)⁻¹ * gl2AToK γe * rayMat r2 * scalarGL lame * (ue * uv⁻¹ * scalarGL lamv⁻¹) := by group
        _ = (gl2AToK γv)⁻¹ * gl2AToK γe * rayMat r2 * scalarGL lame * (scalarGL lamv⁻¹ * (ue * uv⁻¹)) := by
              rw [← scalarGL_mul_comm lamv⁻¹ (ue * uv⁻¹)]
        _ = (gl2AToK γv)⁻¹ * gl2AToK γe * rayMat r2 * (scalarGL lame * scalarGL lamv⁻¹) * (ue * uv⁻¹) := by group
    have hr_eq : r' = r2 := rayMat_height_unique (γv⁻¹ * γe) (lame * lamv⁻¹)
      (isGL2OInfty_mul hue.1 (isGL2OInfty_inv huv)) hrel
    subst hr_eq
    have hc : c.toFun g = symAct n m (gl2AToK γe) (c.toFun (rayMat r')) := by
      rw [hge, c.right_iwahori _ _ ⟨lame, ue, hue, rfl⟩, c.left_gamma]
    have hnorm : doubledVertexNorm ν m g (c.toFun g) =
        doubledVertexNorm ν m (rayMat r') (c.toFun (rayMat r')) := by
      rw [hc, hge, ← mul_assoc, doubledVertexNorm_mul_scalarGL_gl2OInfty ν m _ lame hue.1,
        doubledVertexNorm_gl2A]
    rw [hnorm]
    exact le_trans (le_max_left _ _) (doubledRayEdgeNorm_le_doubledW2Norm ν c r')
  · -- g = γe * rayMat r2 * flipMat * scalarGL lame * ue => g v_0 = γe * rayMat (r2+1) v_0, so r' = r2 + 1!
    have hflip_eq : rayMat (F := F) r2 * flipMat = rayMat (r2 + 1) * (gl2AToK gl2ASwap) := by
      apply Units.ext; apply Matrix.ext; intro i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [rayMat, flipMat, gl2AToK, gl2ASwap, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    have hswap_gl2O : IsGL2OInfty (gl2AToK (gl2ASwap (F := F))) := by
      refine ⟨fun i j => ?_, ?_⟩
      · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [gl2AToK, gl2ASwap, isOInfty_one, isOInfty_zero]
      · rw [degK_of_ne_zero (gl2AToK (gl2ASwap (F := F))).det.ne_zero, gl2AToK_det_intDegree]
    have hrel : rayMat r' =
        gl2AToK (γv⁻¹ * γe) * rayMat (r2 + 1) * scalarGL (lame * lamv⁻¹) * (gl2AToK gl2ASwap * ue * uv⁻¹) := by
      have : gl2AToK γv * rayMat r' * scalarGL lamv * uv =
          gl2AToK γe * rayMat r2 * flipMat * (scalarGL lame * ue) := hgv.symm.trans hge
      rw [mul_assoc (gl2AToK γe), hflip_eq] at this
      rw [map_mul, map_inv, scalarGL_mul]
      have h3 : rayMat r' = (gl2AToK γv)⁻¹ * (gl2AToK γe * (rayMat (r2 + 1) * gl2AToK gl2ASwap) *
          (scalarGL lame * ue)) * uv⁻¹ * scalarGL lamv⁻¹ := by
        rw [← scalarGL_inv, ← this]; group
      rw [h3]
      calc (gl2AToK γv)⁻¹ * (gl2AToK γe * (rayMat (r2 + 1) * gl2AToK gl2ASwap) * (scalarGL lame * ue)) *
              uv⁻¹ * scalarGL lamv⁻¹
          = (gl2AToK γv)⁻¹ * gl2AToK γe * rayMat (r2 + 1) *
              (gl2AToK gl2ASwap * scalarGL lame) * (ue * uv⁻¹ * scalarGL lamv⁻¹) := by group
        _ = (gl2AToK γv)⁻¹ * gl2AToK γe * rayMat (r2 + 1) *
              (scalarGL lame * gl2AToK gl2ASwap) * (scalarGL lamv⁻¹ * (ue * uv⁻¹)) := by
              rw [← scalarGL_mul_comm lame (gl2AToK gl2ASwap), ← scalarGL_mul_comm lamv⁻¹ (ue * uv⁻¹)]
        _ = (gl2AToK γv)⁻¹ * gl2AToK γe * rayMat (r2 + 1) * scalarGL lame *
              (gl2AToK gl2ASwap * scalarGL lamv⁻¹) * (ue * uv⁻¹) := by group
        _ = (gl2AToK γv)⁻¹ * gl2AToK γe * rayMat (r2 + 1) * scalarGL lame *
              (scalarGL lamv⁻¹ * gl2AToK gl2ASwap) * (ue * uv⁻¹) := by
              rw [← scalarGL_mul_comm lamv⁻¹ (gl2AToK gl2ASwap)]
        _ = (gl2AToK γv)⁻¹ * gl2AToK γe * rayMat (r2 + 1) * (scalarGL lame * scalarGL lamv⁻¹) *
              (gl2AToK gl2ASwap * ue * uv⁻¹) := by group
    have hr_eq : r' = r2 + 1 := rayMat_height_unique (γv⁻¹ * γe) (lame * lamv⁻¹)
      (isGL2OInfty_mul (isGL2OInfty_mul hswap_gl2O hue.1) (isGL2OInfty_inv huv)) hrel
    subst hr_eq
    have hc : c.toFun g = -symAct n m (gl2AToK γe) (c.toFun (rayMat r2)) := by
      rw [hge, c.right_iwahori _ _ ⟨lame, ue, hue, rfl⟩, c.antisym, c.left_gamma]
    have hnorm : doubledVertexNorm ν m g (c.toFun g) =
        doubledVertexNorm ν m (rayMat (r2 + 1)) (c.toFun (rayMat r2)) := by
      rw [hc, hge, doubledVertexNorm_neg]
      have hg_rew : gl2AToK γe * rayMat r2 * flipMat * (scalarGL lame * ue) =
          (gl2AToK γe * rayMat (r2 + 1)) * scalarGL lame * (gl2AToK gl2ASwap * ue) := by
        rw [mul_assoc (gl2AToK γe), hflip_eq]
        calc gl2AToK γe * (rayMat (r2 + 1) * gl2AToK gl2ASwap) * (scalarGL lame * ue)
            = gl2AToK γe * rayMat (r2 + 1) * (gl2AToK gl2ASwap * scalarGL lame) * ue := by group
          _ = gl2AToK γe * rayMat (r2 + 1) * (scalarGL lame * gl2AToK gl2ASwap) * ue := by
                rw [← scalarGL_mul_comm lame (gl2AToK gl2ASwap)]
          _ = (gl2AToK γe * rayMat (r2 + 1)) * scalarGL lame * (gl2AToK gl2ASwap * ue) := by group
      rw [hg_rew, doubledVertexNorm_mul_scalarGL_gl2OInfty ν m _ lame (isGL2OInfty_mul hswap_gl2O hue.1),
        doubledVertexNorm_gl2A]
    rw [hnorm]
    exact le_trans (le_max_right _ _) (doubledRayEdgeNorm_le_doubledW2Norm ν c r2)

/-- Variant for the target vertex $g \cdot v_1 = (g \cdot g_1) v_0$ of the edge $g e_0$:
the tilted norm of `c(g)` at vertex `g * rayMat 1` (of height $r'$) is ALSO at most
`doubledW2Norm ν c`! (Immediate from `c(g * flipMat) = -c(g)` and `g * flipMat = g * rayMat 1 * swap`!) -/
lemma doubledVertexNorm_cochain_target_le_doubledW2Norm [Fintype F]
    {n : ℕ} {m : ℤ} {L : Type*} [Field L] [Algebra (RatFunc F) L]
    (ν : InftyDegree F L) (c : GL2ACochain F n m L)
    (g : GL (Fin 2) (RatFunc F))
    (γv : GL (Fin 2) F[X]) (r' : ℕ) (lamv : (RatFunc F)ˣ) {uv : GL (Fin 2) (RatFunc F)}
    (huv : IsGL2OInfty uv)
    (hgv : g * rayMat 1 = gl2AToK γv * rayMat r' * scalarGL lamv * uv) :
    doubledVertexNorm ν m (g * rayMat 1) (c.toFun g) +
        ((((Fintype.card F - 1 : ℕ) : ℝ) * (r' : ℝ) : ℝ) : WithBot ℝ) ≤
      doubledW2Norm ν c := by
  have hflip : g * flipMat = (g * rayMat 1) * gl2AToK gl2ASwap := by
    apply Units.ext; apply Matrix.ext; intro i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [flipMat, rayMat, gl2AToK, gl2ASwap, Matrix.mul_apply, Fin.sum_univ_two]
  have hswap_gl2O : IsGL2OInfty (gl2AToK (gl2ASwap (F := F))) := by
    refine ⟨fun i j => ?_, ?_⟩
    · rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [gl2AToK, gl2ASwap, isOInfty_one, isOInfty_zero]
    · rw [degK_of_ne_zero (gl2AToK (gl2ASwap (F := F))).det.ne_zero, gl2AToK_det_intDegree]
  have hgv' : g * flipMat = gl2AToK γv * rayMat r' * scalarGL lamv * (uv * gl2AToK gl2ASwap) := by
    rw [hflip, hgv]; group
  have hbound := doubledVertexNorm_cochain_le_doubledW2Norm ν c (g * flipMat) γv r' lamv
    (isGL2OInfty_mul huv hswap_gl2O) hgv'
  rw [c.antisym, doubledVertexNorm_neg, hflip] at hbound
  have heq_norm : doubledVertexNorm ν m (g * rayMat 1 * gl2AToK gl2ASwap) (c.toFun g) =
      doubledVertexNorm ν m (g * rayMat 1) (c.toFun g) := by
    have := doubledVertexNorm_mul_scalarGL_gl2OInfty ν m (g * rayMat 1) 1 hswap_gl2O (c.toFun g)
    simpa [scalarGL_one] using this
  rwa [heq_norm] at hbound

end HeightDrop

end BandiniValentinoGeneralPrime
