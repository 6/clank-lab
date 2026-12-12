import BandiniValentinoGeneralPrime.Tree
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Fintype.Card

/-!
# Hermite Normal Form Coset Lemma and Hecke Invariance (`ClaimHeckePreserves`)

For a monic irreducible polynomial $P \in F[t]$ of degree $d \ge 1$, the $q^d + 1$ Hecke matrices
$\gamma_\infty = \begin{pmatrix} P & 0 \\ 0 & 1 \end{pmatrix}$ and
$\gamma_b = \begin{pmatrix} 1 & b \\ 0 & P \end{pmatrix}$ ($\deg b < d$) form a complete set of
left $\mathrm{GL}_2(F[t])$-coset representatives for
$\{M \in M_2(F[t]) : (\det M) = (P)\}$.

Proves:
- `hnf_prime_det`: every $M \in M_2(F[t])$ with $\det M = u P$ ($u \in F[t]^\times$) factors as
  $\gamma' \cdot \mathrm{heckeMat}(j)$ for some $\gamma' \in \mathrm{GL}_2(F[t])$ and
  $j \in \mathrm{Option}(\mathrm{Fin}\, d \to F)$.
- `heckeMat_coset_unique`: distinct $j$ lie in distinct left $\mathrm{GL}_2(F[t])$-cosets.
- `heckeTPFun_left_gamma`: $T_P^{\mathrm{BV}}$ preserves $\mathrm{GL}_2(F[t])$-equivariance.
- `claimHeckePreserves`: complete proof of `ClaimHeckePreserves` (`right_iwahori`, `left_gamma`,
  `antisym`, `finite_support`).
-/

namespace BandiniValentinoGeneralPrime

open scoped Polynomial BigOperators Matrix

section PolyOfVecLemmas

variable {F : Type*} [Field F]

lemma polyOfVec_coeff {d : ℕ} (v : Fin d → F) (k : ℕ) :
    (polyOfVec v).coeff k = if h : k < d then v ⟨k, h⟩ else 0 := by
  unfold polyOfVec
  rw [Polynomial.finsetSum_coeff]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    · intro j _ hne
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with heq
      · exfalso; apply hne; ext; exact heq.symm
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with heq
    · exact absurd (heq ▸ j.2) hk
    · rfl

lemma polyOfVec_injective {d : ℕ} : Function.Injective (polyOfVec (F := F) (d := d)) := by
  intro v₁ v₂ h
  ext j
  have hc := congrArg (fun p => p.coeff j.1) h
  simpa [polyOfVec_coeff, j.2] using hc

lemma polyOfVec_natDegree_lt {d : ℕ} (hd : 0 < d) (v : Fin d → F) :
    (polyOfVec v).natDegree < d := by
  by_cases h0 : polyOfVec v = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hd
  · by_contra hge
    push Not at hge
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
    rw [Polynomial.leadingCoeff, polyOfVec_coeff] at hlc
    simp only [show ¬(polyOfVec v).natDegree < d by omega, ↓reduceDIte] at hlc
    exact hlc rfl

lemma exists_polyOfVec_of_natDegree_lt {d : ℕ} {p : F[X]}
    (hp : p = 0 ∨ p.natDegree < d) : ∃ v : Fin d → F, polyOfVec v = p := by
  refine ⟨fun j => p.coeff j.1, ?_⟩
  ext k
  rw [polyOfVec_coeff]
  split_ifs with hk
  · rfl
  · rcases hp with rfl | hlt
    · simp
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (Nat.le_of_not_lt hk))).symm

lemma irreducible_natDegree_pos {P : F[X]} (hPirr : Irreducible P) : 0 < P.natDegree := by
  by_contra h0
  have hd : P.natDegree = 0 := by omega
  have hP0 : P ≠ 0 := hPirr.ne_zero
  have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : P.coeff 0 ≠ 0 := by
    intro h; apply hP0; rw [hC, h, map_zero]
  have hu : IsUnit P := by
    rw [hC]
    exact (IsUnit.mk0 _ hc0).map Polynomial.C
  exact hPirr.not_isUnit hu

end PolyOfVecLemmas

section HNFCosetLemma

variable {F : Type*} [Field F]

/-- Unified indexing of the $q^d + 1$ Hecke coset representatives by
`Option (Fin P.natDegree → F)`: `none` is $\gamma_\infty$, `some v` is $\gamma_{\mathrm{polyOfVec}\, v}$. -/
noncomputable def heckeMat (P : F[X]) (hP : P ≠ 0) :
    Option (Fin P.natDegree → F) → GL (Fin 2) (RatFunc F)
  | none => heckeUp P hP
  | some v => heckeDown P hP (polyOfVec v)

/-- Polynomial matrix representative of `heckeMat P hP j` in $M_2(F[t])$. -/
noncomputable def heckePolyMat (P : F[X]) :
    Option (Fin P.natDegree → F) → Matrix (Fin 2) (Fin 2) F[X]
  | none => !![P, 0; 0, 1]
  | some v => !![1, polyOfVec v; 0, P]

lemma heckeMat_eq_map_heckePolyMat (P : F[X]) (hP : P ≠ 0) (j : Option (Fin P.natDegree → F)) :
    (heckeMat P hP j).1 = (heckePolyMat P j).map (algebraMap F[X] (RatFunc F)) := by
  cases j with
  | none =>
    ext i j
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp [heckeMat, heckePolyMat, heckeUp]
  | some v =>
    ext i j
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp [heckeMat, heckePolyMat, heckeDown]

lemma heckePolyMat_det (P : F[X]) (j : Option (Fin P.natDegree → F)) :
    (heckePolyMat P j).det = P := by
  cases j <;> simp [heckePolyMat, Matrix.det_fin_two_of]

/-- Diagonal unit matrix in $\mathrm{GL}_2(F[t])$ from two units $u_1, u_2 \in F[t]^\times$. -/
noncomputable def gl2ADiag (u₁ u₂ : F[X]ˣ) : GL (Fin 2) F[X] :=
  ⟨!![u₁.1, 0; 0, u₂.1], !![(u₁⁻¹ : F[X]ˣ).1, 0; 0, (u₂⁻¹ : F[X]ˣ).1],
    by apply Matrix.ext; intro i j; rcases fin2_cases i with rfl | rfl <;>
         rcases fin2_cases j with rfl | rfl <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two],
    by apply Matrix.ext; intro i j; rcases fin2_cases i with rfl | rfl <;>
         rcases fin2_cases j with rfl | rfl <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- **Hermite Normal Form Coset Reduction:** Every $M \in M_2(F[t])$ with $\det M = u P$
($u \in F[t]^\times$, $P$ monic irreducible) factors as $\gamma \cdot \mathrm{heckePolyMat}(j)$
for some $\gamma \in \mathrm{GL}_2(F[t])$ and $j \in \mathrm{Option}(\mathrm{Fin}\, d \to F)$. -/
lemma hnf_prime_det {P : F[X]} (hPmon : P.Monic) (hPirr : Irreducible P)
    (M : Matrix (Fin 2) (Fin 2) F[X]) (u : F[X]ˣ) (hdet : M.det = u.1 * P) :
    ∃ (γ : GL (Fin 2) F[X]) (j : Option (Fin P.natDegree → F)),
      M = γ.1 * heckePolyMat P j := by
  classical
  have hP0 : P ≠ 0 := hPirr.ne_zero
  have hPprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
  set a := M 0 0
  set c := M 1 0
  set g := EuclideanDomain.gcd a c
  have hg_ne : g ≠ 0 := by
    intro hg0
    have ha0 : a = 0 := by
      have h : g ∣ a := EuclideanDomain.gcd_dvd_left a c
      rw [hg0, zero_dvd_iff] at h; exact h
    have hc0 : c = 0 := by
      have h : g ∣ c := EuclideanDomain.gcd_dvd_right a c
      rw [hg0, zero_dvd_iff] at h; exact h
    have hM0 : M.det = 0 := by rw [Matrix.det_fin_two]; simp [a, c, ha0, hc0]
    exact mul_ne_zero u.ne_zero hP0 (hdet.symm.trans hM0)
  obtain ⟨a₁, ha₁⟩ := EuclideanDomain.gcd_dvd_left a c
  obtain ⟨c₁, hc₁⟩ := EuclideanDomain.gcd_dvd_right a c
  set x := EuclideanDomain.gcdA a c
  set y := EuclideanDomain.gcdB a c
  have hbez : g = a * x + c * y := EuclideanDomain.gcd_eq_gcd_ab a c
  have hdet1 : x * a₁ + y * c₁ = 1 := by
    have hmul : g * (x * a₁ + y * c₁) = g * 1 := by
      calc g * (x * a₁ + y * c₁) = (g * a₁) * x + (g * c₁) * y := by ring
        _ = a * x + c * y := by rw [← ha₁, ← hc₁]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  let γ₁ : GL (Fin 2) F[X] :=
    ⟨!![x, y; -c₁, a₁], !![a₁, -y; c₁, x],
      by apply Matrix.ext; intro i j
         rcases fin2_cases i with rfl | rfl <;>
           rcases fin2_cases j with rfl | rfl <;>
           simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
             Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
         · linear_combination hdet1
         · ring
         · ring
         · linear_combination hdet1,
      by apply Matrix.ext; intro i j
         rcases fin2_cases i with rfl | rfl <;>
           rcases fin2_cases j with rfl | rfl <;>
           simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
             Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
         · linear_combination hdet1
         · ring
         · ring
         · linear_combination hdet1⟩
  have hγ₁val : γ₁.1 = !![x, y; -c₁, a₁] := rfl
  set N := γ₁.1 * M
  have hN00 : N 0 0 = g := by
    change (γ₁.1 * M) 0 0 = g
    rw [hγ₁val]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change x * a + y * c = g
    rw [hbez]; ring
  have hN10 : N 1 0 = 0 := by
    change (γ₁.1 * M) 1 0 = 0
    rw [hγ₁val]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change -c₁ * a + a₁ * c = 0
    have hsub : -c₁ * a + a₁ * c = -c₁ * (g * a₁) + a₁ * (g * c₁) :=
      congrArg₂ (· + ·) (congrArg (-c₁ * ·) ha₁) (congrArg (a₁ * ·) hc₁)
    rw [hsub]; ring
  have hγ₁det : γ₁.1.det = 1 := by
    simp only [γ₁, Matrix.det_fin_two_of]
    linear_combination hdet1
  have hNdet : g * N 1 1 = u.1 * P := by
    have h1 : N.det = γ₁.1.det * M.det := Matrix.det_mul γ₁.1 M
    rw [Matrix.det_fin_two, hN00, hN10, mul_zero, sub_zero, hγ₁det, one_mul, hdet] at h1
    exact h1
  have hPdvd : P ∣ g * N 1 1 := ⟨u.1, by rw [hNdet, mul_comm]⟩
  rcases hPprime.dvd_or_dvd hPdvd with ⟨w, hw⟩ | ⟨w, hw⟩
  · -- Case 1: g = P * w => w * N 1 1 = u.1, so w and N 1 1 are units
    have hwu : w * N 1 1 = u.1 := by
      have h1 : P * (w * N 1 1) = P * u.1 := by
        calc P * (w * N 1 1) = (P * w) * N 1 1 := by ring
          _ = g * N 1 1 := by rw [← hw]
          _ = u.1 * P := hNdet
          _ = P * u.1 := mul_comm _ _
      exact mul_left_cancel₀ hP0 h1
    have hw_unit : IsUnit w := isUnit_iff_exists_inv.mpr
      ⟨N 1 1 * (u⁻¹ : F[X]ˣ).1, by rw [← mul_assoc, hwu]; exact u.val_inv⟩
    have hd_unit : IsUnit (N 1 1) := isUnit_iff_exists_inv.mpr
      ⟨w * (u⁻¹ : F[X]ˣ).1, by rw [← mul_assoc, mul_comm (N 1 1) w, hwu]; exact u.val_inv⟩
    let uw : F[X]ˣ := hw_unit.unit
    let ud : F[X]ˣ := hd_unit.unit
    have huw : uw.1 = w := hw_unit.unit_spec
    have hud : ud.1 = N 1 1 := hd_unit.unit_spec
    let b'' : F[X] := (uw⁻¹ : F[X]ˣ).1 * N 0 1
    let γ₂ : GL (Fin 2) F[X] := gl2AUnip (-b'') * gl2ADiag uw⁻¹ ud⁻¹
    have hred : γ₂.1 * N = heckePolyMat P none := by
      apply Matrix.ext; intro i j
      rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        simp only [γ₂, gl2AUnip, gl2ADiag, heckePolyMat, Units.val_mul,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add,
          one_mul, hN00, hN10, hw, ← huw, ← hud, b'']
      · calc (uw⁻¹ : F[X]ˣ).1 * (P * uw.1) = ((uw⁻¹ : F[X]ˣ).1 * uw.1) * P := by ring
          _ = 1 * P := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = P := one_mul P
      · rw [mul_assoc (-((uw⁻¹ : F[X]ˣ).1 * N 0 1)), ← Units.val_mul, inv_mul_cancel, Units.val_one]
        ring
      · rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    refine ⟨γ₁⁻¹ * γ₂⁻¹, none, ?_⟩
    have hmul : (γ₂ * γ₁).1 * M = heckePolyMat P none := by
      change γ₂.1 * γ₁.1 * M = _
      rw [Matrix.mul_assoc]; exact hred
    calc M = ((γ₁⁻¹ * γ₂⁻¹) * (γ₂ * γ₁)).1 * M := by group; simp
      _ = (γ₁⁻¹ * γ₂⁻¹).1 * ((γ₂ * γ₁).1 * M) := by rw [Units.val_mul, Matrix.mul_assoc]
      _ = (γ₁⁻¹ * γ₂⁻¹).1 * heckePolyMat P none := by rw [hmul]
  · -- Case 2: N 1 1 = P * w => g * w = u.1, so g and w are units
    have hgw : g * w = u.1 := by
      have h1 : P * (g * w) = P * u.1 := by
        calc P * (g * w) = g * (P * w) := by ring
          _ = g * N 1 1 := by rw [← hw]
          _ = u.1 * P := hNdet
          _ = P * u.1 := mul_comm _ _
      exact mul_left_cancel₀ hP0 h1
    have hg_unit : IsUnit g := isUnit_iff_exists_inv.mpr
      ⟨w * (u⁻¹ : F[X]ˣ).1, by rw [← mul_assoc, hgw]; exact u.val_inv⟩
    have hw_unit : IsUnit w := isUnit_iff_exists_inv.mpr
      ⟨g * (u⁻¹ : F[X]ˣ).1, by rw [← mul_assoc, mul_comm w g, hgw]; exact u.val_inv⟩
    let ug : F[X]ˣ := hg_unit.unit
    let uw : F[X]ˣ := hw_unit.unit
    have hug : ug.1 = g := hg_unit.unit_spec
    have huw : uw.1 = w := hw_unit.unit_spec
    let b'' : F[X] := (ug⁻¹ : F[X]ˣ).1 * N 0 1
    let q : F[X] := b'' /ₘ P
    let r : F[X] := b'' %ₘ P
    have hdiv : r + P * q = b'' := Polynomial.modByMonic_add_div b'' P
    have hr_lt : r = 0 ∨ r.natDegree < P.natDegree := by
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · right
        have hlt := Polynomial.degree_modByMonic_lt b'' hPmon
        exact Polynomial.natDegree_lt_natDegree hr0 hlt
    obtain ⟨v, hv⟩ := exists_polyOfVec_of_natDegree_lt hr_lt
    let γ₂ : GL (Fin 2) F[X] := gl2AUnip (-q) * gl2ADiag ug⁻¹ uw⁻¹
    have hred : γ₂.1 * N = heckePolyMat P (some v) := by
      apply Matrix.ext; intro i j
      rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl <;>
        simp only [γ₂, gl2AUnip, gl2ADiag, heckePolyMat, Units.val_mul,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add,
          one_mul, hN00, hN10, hw, ← hug, ← huw, hv]
      · rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      · have h1 : (uw⁻¹ : F[X]ˣ).1 * (P * uw.1) = P := by
          calc (uw⁻¹ : F[X]ˣ).1 * (P * uw.1) = ((uw⁻¹ : F[X]ˣ).1 * uw.1) * P := by ring
            _ = 1 * P := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            _ = P := one_mul P
        rw [mul_assoc (-q), h1]
        change b'' + -q * P = r
        linear_combination -hdiv
      · calc (uw⁻¹ : F[X]ˣ).1 * (P * uw.1) = ((uw⁻¹ : F[X]ˣ).1 * uw.1) * P := by ring
          _ = 1 * P := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          _ = P := one_mul P
    refine ⟨γ₁⁻¹ * γ₂⁻¹, some v, ?_⟩
    have hmul : (γ₂ * γ₁).1 * M = heckePolyMat P (some v) := by
      change γ₂.1 * γ₁.1 * M = _
      rw [Matrix.mul_assoc]; exact hred
    calc M = ((γ₁⁻¹ * γ₂⁻¹) * (γ₂ * γ₁)).1 * M := by group; simp
      _ = (γ₁⁻¹ * γ₂⁻¹).1 * ((γ₂ * γ₁).1 * M) := by rw [Units.val_mul, Matrix.mul_assoc]
      _ = (γ₁⁻¹ * γ₂⁻¹).1 * heckePolyMat P (some v) := by rw [hmul]

/-- Distinct Hecke coset representatives lie in distinct left $\mathrm{GL}_2(F[t])$-cosets. -/
lemma heckeMat_coset_unique {P : F[X]} (hPirr : Irreducible P)
    {γ : GL (Fin 2) F[X]} {j₁ j₂ : Option (Fin P.natDegree → F)}
    (heq : gl2AToK γ * heckeMat P hPirr.ne_zero j₁ = heckeMat P hPirr.ne_zero j₂) :
    j₁ = j₂ := by
  have hPpos : 0 < P.natDegree := irreducible_natDegree_pos hPirr
  have hpoly : γ.1 * heckePolyMat P j₁ = heckePolyMat P j₂ := by
    apply Matrix.ext; intro i j
    apply IsFractionRing.injective F[X] (RatFunc F)
    have h1 := congrArg (fun M : GL (Fin 2) (RatFunc F) => M.1 i j) heq
    change (∑ k : Fin 2, algebraMap F[X] (RatFunc F) (γ.1 i k) * (heckeMat P hPirr.ne_zero j₁).1 k j) =
      (heckeMat P hPirr.ne_zero j₂).1 i j at h1
    rw [heckeMat_eq_map_heckePolyMat, heckeMat_eq_map_heckePolyMat] at h1
    simpa [Matrix.mul_apply, map_sum, map_mul] using h1
  cases j₁ with
  | none =>
    cases j₂ with
    | none => rfl
    | some v₂ =>
      -- (γ * !![P, 0; 0, 1]) 0 0 = γ 0 0 * P = 1 => P is a unit, contradiction!
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F[X] => M 0 0) hpoly
      simp only [heckePolyMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h00
      exact absurd (isUnit_iff_exists_inv.mpr ⟨γ.1 0 0, by rw [mul_comm]; exact h00⟩) hPirr.not_isUnit
  | some v₁ =>
    cases j₂ with
    | none =>
      -- (γ * !![1, b₁; 0, P]) 1 1 = γ 1 0 * b₁ + γ 1 1 * P = 1, and (1,0) gives γ 1 0 = 0 => γ 1 1 * P = 1!
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F[X] => M 1 0) hpoly
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F[X] => M 1 1) hpoly
      simp only [heckePolyMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] at h10 h11
      rw [h10, zero_mul, zero_add] at h11
      exact absurd (isUnit_iff_exists_inv.mpr ⟨γ.1 1 1, by rw [mul_comm]; exact h11⟩) hPirr.not_isUnit
    | some v₂ =>
      -- (0,0) => γ 0 0 = 1; (1,0) => γ 1 0 = 0; (1,1) => γ 1 1 = 1; (0,1) => b₁ + γ 0 1 * P = b₂
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F[X] => M 0 0) hpoly
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F[X] => M 0 1) hpoly
      simp only [heckePolyMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero] at h00 h01
      rw [h00, one_mul] at h01
      have hdiff : polyOfVec v₂ - polyOfVec v₁ = γ.1 0 1 * P := by linear_combination h01.symm
      have hsub_zero : polyOfVec v₂ - polyOfVec v₁ = 0 := by
        by_contra hne
        have hlt : (polyOfVec v₂ - polyOfVec v₁).natDegree < P.natDegree := by
          refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
            (max_lt (polyOfVec_natDegree_lt hPpos v₂) (polyOfVec_natDegree_lt hPpos v₁))
        have hγ01 : γ.1 0 1 ≠ 0 := by
          intro h0; apply hne; rw [hdiff, h0, zero_mul]
        have hge : P.natDegree ≤ (polyOfVec v₂ - polyOfVec v₁).natDegree := by
          rw [hdiff, Polynomial.natDegree_mul hγ01 hPirr.ne_zero]
          omega
        omega
      congr 1
      exact polyOfVec_injective (sub_eq_zero.mp hsub_zero).symm

/-- **Hecke Coset Permutation Lemma:** For monic irreducible $P$ and any $\gamma \in \mathrm{GL}_2(F[t])$,
there exist a bijection $\sigma$ of `Option (Fin P.natDegree → F)` and a family
$\gamma' : \mathrm{Option}(\mathrm{Fin}\, d \to F) \to \mathrm{GL}_2(F[t])$ such that
$\mathrm{heckeMat}(i) \cdot \gamma = \gamma'(i) \cdot \mathrm{heckeMat}(\sigma(i))$. -/
lemma heckeMat_right_mul_perm [Fintype F] {P : F[X]} (hPmon : P.Monic) (hPirr : Irreducible P)
    (γ : GL (Fin 2) F[X]) :
    ∃ (σ : Equiv.Perm (Option (Fin P.natDegree → F)))
      (γ' : Option (Fin P.natDegree → F) → GL (Fin 2) F[X]),
      ∀ i, heckeMat P hPirr.ne_zero i * gl2AToK γ =
        gl2AToK (γ' i) * heckeMat P hPirr.ne_zero (σ i) := by
  classical
  have hstep : ∀ i : Option (Fin P.natDegree → F),
      ∃ (j : Option (Fin P.natDegree → F)) (γi : GL (Fin 2) F[X]),
        heckeMat P hPirr.ne_zero i * gl2AToK γ = gl2AToK γi * heckeMat P hPirr.ne_zero j := by
    intro i
    let M : Matrix (Fin 2) (Fin 2) F[X] := heckePolyMat P i * γ.1
    have hMdet : M.det = γ.det.1 * P := by
      dsimp only [M]
      rw [Matrix.det_mul, heckePolyMat_det, mul_comm]
      rfl
    obtain ⟨γi, j, hM⟩ := hnf_prime_det hPmon hPirr M γ.det hMdet
    refine ⟨j, γi, ?_⟩
    apply Units.ext
    ext a b
    have h1 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F[X] => algebraMap F[X] (RatFunc F) (X a b)) hM
    change (∑ k : Fin 2, (heckeMat P hPirr.ne_zero i).1 a k * algebraMap F[X] (RatFunc F) (γ.1 k b)) =
      ∑ k : Fin 2, algebraMap F[X] (RatFunc F) (γi.1 a k) * (heckeMat P hPirr.ne_zero j).1 k b
    rw [heckeMat_eq_map_heckePolyMat, heckeMat_eq_map_heckePolyMat]
    simpa [M, Matrix.mul_apply, map_sum, map_mul] using h1
  let σfun : Option (Fin P.natDegree → F) → Option (Fin P.natDegree → F) :=
    fun i => (hstep i).choose
  let γ' : Option (Fin P.natDegree → F) → GL (Fin 2) F[X] :=
    fun i => (hstep i).choose_spec.choose
  have hrel : ∀ i, heckeMat P hPirr.ne_zero i * gl2AToK γ =
      gl2AToK (γ' i) * heckeMat P hPirr.ne_zero (σfun i) :=
    fun i => (hstep i).choose_spec.choose_spec
  have hinj : Function.Injective σfun := by
    intro i₁ i₂ hσ
    have h1 := hrel i₁
    have h2 := hrel i₂
    rw [hσ] at h1
    have h3 : gl2AToK (γ' i₂ * (γ' i₁)⁻¹) * heckeMat P hPirr.ne_zero i₁ =
        heckeMat P hPirr.ne_zero i₂ := by
      rw [map_mul, map_inv]
      have hmul : heckeMat P hPirr.ne_zero i₁ * gl2AToK γ =
          gl2AToK (γ' i₁) * ((gl2AToK (γ' i₂))⁻¹ * (heckeMat P hPirr.ne_zero i₂ * gl2AToK γ)) := by
        rw [h1, h2]; group
      have hcancel : heckeMat P hPirr.ne_zero i₁ =
          gl2AToK (γ' i₁) * (gl2AToK (γ' i₂))⁻¹ * heckeMat P hPirr.ne_zero i₂ := by
        calc heckeMat P hPirr.ne_zero i₁
            = (heckeMat P hPirr.ne_zero i₁ * gl2AToK γ) * (gl2AToK γ)⁻¹ := by group
          _ = (gl2AToK (γ' i₁) * ((gl2AToK (γ' i₂))⁻¹ * (heckeMat P hPirr.ne_zero i₂ * gl2AToK γ))) *
                (gl2AToK γ)⁻¹ := by rw [hmul]
          _ = gl2AToK (γ' i₁) * (gl2AToK (γ' i₂))⁻¹ * heckeMat P hPirr.ne_zero i₂ := by group
      rw [hcancel]
      group
    exact heckeMat_coset_unique hPirr h3
  have hbij : Function.Bijective σfun := Finite.injective_iff_bijective.mp hinj
  exact ⟨Equiv.ofBijective σfun hbij, γ', hrel⟩

end HNFCosetLemma

section PreservesCochain

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra (RatFunc F) L]

lemma heckeTPFun_eq_option_sum {n : ℕ} (m : ℤ) {P : F[X]} (hP : P ≠ 0)
    (c : GL (Fin 2) (RatFunc F) → (Fin (n + 1) → L)) (g : GL (Fin 2) (RatFunc F)) :
    heckeTPFun m P hP c g =
      algebraMap (RatFunc F) L ((algebraMap F[X] (RatFunc F) P) ^ ((n + 2 : ℤ) - m)) •
        ∑ j : Option (Fin P.natDegree → F),
          symAct n m (heckeMat P hP j)⁻¹ (c (heckeMat P hP j * g)) := by
  unfold heckeTPFun
  rw [Fintype.sum_option]
  rfl

omit [Fintype F] in
/-- `heckeUp P hP * rayMat r = rayMat (r + P.natDegree) * u` with `IsIwahori u` (diagonal unit!). -/
lemma heckeUp_mul_rayMat {P : F[X]} (hP : P ≠ 0) (r : ℕ) :
    ∃ u : GL (Fin 2) (RatFunc F),
      IsIwahori u ∧ heckeUp P hP * rayMat r = rayMat (r + P.natDegree) * u := by
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hPK : algebraMap F[X] (RatFunc F) P ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).2 hP
  let a : RatFunc F := algebraMap F[X] (RatFunc F) P / (RatFunc.X : RatFunc F) ^ P.natDegree
  have ha_ne : a ≠ 0 := div_ne_zero hPK (pow_ne_zero _ hX)
  have ha_deg : degK a = (0 : ℤ) := by
    dsimp only [a]
    rw [div_eq_mul_inv, degK_mul, degK_algebraMap_poly_of_ne_zero hP,
      degK_inv _ (pow_ne_zero _ hX)]
    have hp := degK_pow_of_ne_zero hX P.natDegree
    rw [degK_of_ne_zero (pow_ne_zero _ hX), RatFunc.intDegree_X, mul_one] at hp
    rw [WithBot.coe_injective hp, ← WithBot.coe_add]
    simp
  let u : GL (Fin 2) (RatFunc F) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, 1] (by simp [ha_ne])
  have hu_val : u.1 = !![a, 0; 0, 1] := rfl
  have hU_val : (heckeUp P hP).1 = !![algebraMap F[X] (RatFunc F) P, 0; 0, 1] := rfl
  have hR_val : ∀ k : ℕ, (rayMat (F := F) k).1 = !![(RatFunc.X : RatFunc F) ^ k, 0; 0, 1] := fun _ => rfl
  refine ⟨u, ⟨⟨fun i j => ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hu_val]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · change IsOInfty a; unfold IsOInfty; rw [ha_deg]
    · exact isOInfty_zero
    · exact isOInfty_zero
    · exact isOInfty_one
  · have hdet : u.det.1 = a := by simp [u, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two_of]
    rw [hdet, ha_deg]
  · change degK (0 : RatFunc F) ≤ (-1 : ℤ)
    rw [degK_zero]; exact bot_le
  · apply Units.ext
    apply Matrix.ext; intro i j
    rw [Units.val_mul, Units.val_mul, hU_val, hR_val, hR_val, hu_val]
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero, zero_add, mul_one]
    dsimp only [a]
    rw [pow_add]
    field_simp [hX]

/-- **Main Theorem 1 (`claimHeckePreserves`):** For monic irreducible $P$, $T_P^{\mathrm{BV}}$
preserves `GL2ACochain`. -/
theorem claimHeckePreserves : ClaimHeckePreserves := by
  intro F _ _ L _ _ P hPmon hPirr n m c
  have hP : P ≠ 0 := hPirr.ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- right_iwahori
    intro g h hh
    rw [heckeTPFun_eq_option_sum, heckeTPFun_eq_option_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, c.right_iwahori _ _ hh]
  · -- left_gamma (via Hermite normal form coset permutation!)
    intro γ g
    rw [heckeTPFun_eq_option_sum, heckeTPFun_eq_option_sum]
    obtain ⟨σ, γ', hperm⟩ := heckeMat_right_mul_perm hPmon hPirr γ
    rw [symAct_smul, symAct_sum]
    congr 1
    have hterm : ∀ i : Option (Fin P.natDegree → F),
        symAct n m (heckeMat P hP i)⁻¹ (c.toFun (heckeMat P hP i * (gl2AToK γ * g))) =
          symAct n m (gl2AToK γ)
            (symAct n m (heckeMat P hP (σ i))⁻¹ (c.toFun (heckeMat P hP (σ i) * g))) := by
      intro i
      rw [← mul_assoc, hperm i, mul_assoc, c.left_gamma, ← symAct_mul, ← symAct_mul]
      congr 1
      have hinv : (heckeMat P hP i)⁻¹ * gl2AToK (γ' i) = gl2AToK γ * (heckeMat P hP (σ i))⁻¹ := by
        have hi := hperm i
        calc (heckeMat P hP i)⁻¹ * gl2AToK (γ' i)
            = (heckeMat P hP i)⁻¹ * (gl2AToK (γ' i) * heckeMat P hP (σ i)) * (heckeMat P hP (σ i))⁻¹ := by group
          _ = (heckeMat P hP i)⁻¹ * (heckeMat P hP i * gl2AToK γ) * (heckeMat P hP (σ i))⁻¹ := by rw [← hi]
          _ = gl2AToK γ * (heckeMat P hP (σ i))⁻¹ := by group
      exact hinv
    simp_rw [hterm]
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
  · -- antisym
    intro g
    rw [heckeTPFun_eq_option_sum, heckeTPFun_eq_option_sum, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, c.antisym, symAct_neg]
  · -- finite_support: R' = R + deg P + 1
    obtain ⟨R, hR⟩ := c.finite_support
    refine ⟨R + P.natDegree + 1, fun r hr => ?_⟩
    rw [heckeTPFun_eq_option_sum]
    suffices hzero : (∑ j : Option (Fin P.natDegree → F),
        symAct n m (heckeMat P hP j)⁻¹ (c.toFun (heckeMat P hP j * rayMat r))) = 0 by
      rw [hzero, smul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    cases j with
    | none =>
      dsimp only [heckeMat]
      obtain ⟨u, hu, heq⟩ := heckeUp_mul_rayMat hP r
      rw [heq, c.right_iwahori _ _ (isZTimesIwahori_of_isIwahori hu), hR (r + P.natDegree) (by omega),
        symAct_zero]
    | some v =>
      dsimp only [heckeMat]
      obtain ⟨γe, r2, h, hh, hcase⟩ := serre_edge_reduction (heckeDown P hP (polyOfVec v) * rayMat r)
      rcases hh with ⟨lam, u, hu, rfl⟩
      rcases hcase with hge | hge
      · have hdrop := height_drop_le hP (polyOfVec v) r r2 γe lam hu.1 (by rw [hge]; group)
        rw [hge, c.right_iwahori _ _ ⟨lam, u, hu, rfl⟩, c.left_gamma, hR r2 (by omega),
          symAct_zero, symAct_zero]
      · have hflip_eq : rayMat (F := F) r2 * flipMat = rayMat (r2 + 1) * gl2AToK gl2ASwap := by
          apply Units.ext; apply Matrix.ext; intro i j
          rcases fin2_cases i with rfl | rfl <;>
            rcases fin2_cases j with rfl | rfl <;>
            simp [rayMat, flipMat, gl2AToK, gl2ASwap, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
        have hswap_gl2O : IsGL2OInfty (gl2AToK (gl2ASwap (F := F))) := by
          refine ⟨fun i j => ?_, ?_⟩
          · rcases fin2_cases i with rfl | rfl <;>
              rcases fin2_cases j with rfl | rfl <;>
              simp [gl2AToK, gl2ASwap, isOInfty_one, isOInfty_zero]
          · rw [degK_of_ne_zero (gl2AToK (gl2ASwap (F := F))).det.ne_zero, gl2AToK_det_intDegree]
        have hv_eq : heckeDown P hP (polyOfVec v) * rayMat r =
            gl2AToK γe * rayMat (r2 + 1) * scalarGL lam * (gl2AToK gl2ASwap * u) := by
          rw [hge, mul_assoc (gl2AToK γe), hflip_eq]
          calc gl2AToK γe * (rayMat (r2 + 1) * gl2AToK gl2ASwap) * (scalarGL lam * u)
              = gl2AToK γe * rayMat (r2 + 1) * (gl2AToK gl2ASwap * scalarGL lam) * u := by group
            _ = gl2AToK γe * rayMat (r2 + 1) * (scalarGL lam * gl2AToK gl2ASwap) * u := by
                  rw [← scalarGL_mul_comm lam (gl2AToK gl2ASwap)]
            _ = gl2AToK γe * rayMat (r2 + 1) * scalarGL lam * (gl2AToK gl2ASwap * u) := by group
        have hdrop := height_drop_le hP (polyOfVec v) r (r2 + 1) γe lam
          (isGL2OInfty_mul hswap_gl2O hu.1) hv_eq
        rw [hge, c.right_iwahori _ _ ⟨lam, u, hu, rfl⟩, c.antisym, c.left_gamma, hR r2 (by omega),
          symAct_zero, neg_zero, symAct_zero]

/-- Wrap `heckeTPFun m P hPirr.ne_zero c.toFun` as a `GL2ACochain` using `claimHeckePreserves`. -/
noncomputable def heckeTP {F L : Type} [Field F] [Fintype F] [Field L] [Algebra (RatFunc F) L]
    {n : ℕ} {m : ℤ} {P : F[X]} (hPmon : P.Monic) (hPirr : Irreducible P)
    (c : GL2ACochain F n m L) : GL2ACochain F n m L :=
  let h := claimHeckePreserves F L P hPmon hPirr n m c
  ⟨heckeTPFun m P hPirr.ne_zero c.toFun, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end PreservesCochain

end BandiniValentinoGeneralPrime
