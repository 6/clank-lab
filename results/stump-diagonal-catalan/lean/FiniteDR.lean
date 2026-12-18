import G4Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
Pure invariants of degrees four and six for the two summands, and explicit
identities putting the ninth powers of the generators in the Hilbert ideal.
The quotient is generated as an algebra by four integral elements.
-/

noncomputable section
namespace Stump
open MvPolynomial

/-! The identities below hold in any commutative ring at a root of
ω² + ω + 1. -/

def invx4 {A : Type*} [CommRing A] (w a b : A) : A :=
  a ^ 3 * b * w - a ^ 2 * b ^ 2 * w + a ^ 2 * b ^ 2 - a * b ^ 3

private theorem invx4_s {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    invx4 w (w ^ 2 * (a - b)) b = invx4 w a b := by
  unfold invx4
  linear_combination (a ^ 3 * b * w ^ 5 - a ^ 3 * b * w ^ 4 + a ^ 3 * b * w ^ 2 - a ^ 3 * b * w
    - 3 * a ^ 2 * b ^ 2 * w ^ 5 + 3 * a ^ 2 * b ^ 2 * w ^ 4 - a ^ 2 * b ^ 2 * w ^ 3
    - a ^ 2 * b ^ 2 * w ^ 2 + 2 * a ^ 2 * b ^ 2 * w - a ^ 2 * b ^ 2 + 3 * a * b ^ 3 * w ^ 5
    - 3 * a * b ^ 3 * w ^ 4 + 2 * a * b ^ 3 * w ^ 3 - a * b ^ 3 * w ^ 2 - a * b ^ 3 * w + a * b ^ 3
    - b ^ 4 * w ^ 5 + b ^ 4 * w ^ 4 - b ^ 4 * w ^ 3 + b ^ 4 * w ^ 2) * h

private theorem invx4_t {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    invx4 w a (a + w ^ 2 * b) = invx4 w a b := by
  unfold invx4
  linear_combination (-a ^ 3 * b * w - a ^ 2 * b ^ 2 * w ^ 3 - a ^ 2 * b ^ 2 * w ^ 2
    + 2 * a ^ 2 * b ^ 2 * w - a ^ 2 * b ^ 2 - a * b ^ 3 * w ^ 4 + a * b ^ 3 * w ^ 3 - a * b ^ 3 * w
    + a * b ^ 3) * h

def invx6 {A : Type*} [CommRing A] (w a b : A) : A :=
  a ^ 6 * w + a ^ 6 - 4 * a ^ 5 * b * w - 2 * a ^ 5 * b + 5 * a ^ 4 * b ^ 2 * w + 5 * a ^ 2 * b ^ 4
    - 2 * a * b ^ 5 * w - 4 * a * b ^ 5 + b ^ 6 * w + b ^ 6

private theorem invx6_s {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    invx6 w (w ^ 2 * (a - b)) b = invx6 w a b := by
  unfold invx6
  linear_combination (a ^ 6 * w ^ 11 - a ^ 6 * w ^ 9 + a ^ 6 * w ^ 8 - a ^ 6 * w ^ 6 + a ^ 6 * w ^ 5
    - a ^ 6 * w ^ 3 + a ^ 6 * w ^ 2 - a ^ 6 - 6 * a ^ 5 * b * w ^ 11 + 2 * a ^ 5 * b * w ^ 9
    - 4 * a ^ 5 * b * w ^ 8 + 2 * a ^ 5 * b * w ^ 7 + 2 * a ^ 5 * b * w ^ 6 - 4 * a ^ 5 * b * w ^ 5
    + 2 * a ^ 5 * b * w ^ 4 + 2 * a ^ 5 * b * w ^ 3 - 4 * a ^ 5 * b * w ^ 2 + 2 * a ^ 5 * b * w
    + 2 * a ^ 5 * b + 15 * a ^ 4 * b ^ 2 * w ^ 11 + 5 * a ^ 4 * b ^ 2 * w ^ 9
    + 5 * a ^ 4 * b ^ 2 * w ^ 8 - 5 * a ^ 4 * b ^ 2 * w ^ 7 + 5 * a ^ 4 * b ^ 2 * w ^ 5
    - 5 * a ^ 4 * b ^ 2 * w ^ 4 + 5 * a ^ 4 * b ^ 2 * w ^ 2 - 5 * a ^ 4 * b ^ 2 * w
    - 20 * a ^ 3 * b ^ 3 * w ^ 11 - 20 * a ^ 3 * b ^ 3 * w ^ 9 + 15 * a ^ 2 * b ^ 4 * w ^ 11
    + 25 * a ^ 2 * b ^ 4 * w ^ 9 - 5 * a ^ 2 * b ^ 4 * w ^ 8 + 10 * a ^ 2 * b ^ 4 * w ^ 7
    - 5 * a ^ 2 * b ^ 4 * w ^ 6 - 5 * a ^ 2 * b ^ 4 * w ^ 5 + 10 * a ^ 2 * b ^ 4 * w ^ 4
    - 5 * a ^ 2 * b ^ 4 * w ^ 3 + 5 * a ^ 2 * b ^ 4 * w - 5 * a ^ 2 * b ^ 4 - 6 * a * b ^ 5 * w ^ 11
    - 14 * a * b ^ 5 * w ^ 9 + 4 * a * b ^ 5 * w ^ 8 - 10 * a * b ^ 5 * w ^ 7
    + 6 * a * b ^ 5 * w ^ 6 + 4 * a * b ^ 5 * w ^ 5 - 10 * a * b ^ 5 * w ^ 4 + 6 * a * b ^ 5 * w ^ 3
    - 6 * a * b ^ 5 * w ^ 2 - 2 * a * b ^ 5 * w + 4 * a * b ^ 5 + b ^ 6 * w ^ 11 + 3 * b ^ 6 * w ^ 9
    - b ^ 6 * w ^ 8 + 3 * b ^ 6 * w ^ 7 - 2 * b ^ 6 * w ^ 6 - b ^ 6 * w ^ 5 + 3 * b ^ 6 * w ^ 4
    - 2 * b ^ 6 * w ^ 3 + 4 * b ^ 6 * w ^ 2) * h

private theorem invx6_t {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    invx6 w a (a + w ^ 2 * b) = invx6 w a b := by
  unfold invx6
  linear_combination (2 * a ^ 5 * b * w + 2 * a ^ 5 * b + 5 * a ^ 4 * b ^ 2 * w ^ 2
    - 5 * a ^ 4 * b ^ 2 * w + 5 * a ^ 2 * b ^ 4 * w ^ 7 - 5 * a ^ 2 * b ^ 4 * w ^ 6
    + 5 * a ^ 2 * b ^ 4 * w ^ 4 - 5 * a ^ 2 * b ^ 4 * w ^ 3 + 5 * a ^ 2 * b ^ 4 * w
    - 5 * a ^ 2 * b ^ 4 + 4 * a * b ^ 5 * w ^ 9 - 2 * a * b ^ 5 * w ^ 8 - 2 * a * b ^ 5 * w ^ 7
    + 4 * a * b ^ 5 * w ^ 6 - 2 * a * b ^ 5 * w ^ 5 - 2 * a * b ^ 5 * w ^ 4 + 4 * a * b ^ 5 * w ^ 3
    - 2 * a * b ^ 5 * w ^ 2 - 2 * a * b ^ 5 * w + 4 * a * b ^ 5 + b ^ 6 * w ^ 11 - b ^ 6 * w ^ 9
    + b ^ 6 * w ^ 8 - b ^ 6 * w ^ 6 + b ^ 6 * w ^ 5 - b ^ 6 * w ^ 3 + b ^ 6 * w ^ 2 - b ^ 6) * h

private theorem invx_pow0 {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    a ^ 9 = (-4 * a ^ 5 * w - 2 * a ^ 5 - a ^ 4 * b * w + a ^ 3 * b ^ 2 * w - a ^ 3 * b ^ 2
      + a ^ 2 * b ^ 3) * invx4 w a b +
      (-a ^ 3 * w) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (a ^ 9 + 2 * a ^ 7 * b ^ 2 - 2 * a ^ 6 * b ^ 3 + a ^ 5 * b ^ 4
    - 2 * a ^ 4 * b ^ 5 + a ^ 3 * b ^ 6) * h

private theorem invx_pow1 {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    b ^ 9 = (a ^ 3 * b ^ 2 * w + a ^ 3 * b ^ 2 - 2 * a ^ 2 * b ^ 3 * w - a ^ 2 * b ^ 3
      + a * b ^ 4 * w + 2 * b ^ 5 * w - 2 * b ^ 5) * invx4 w a b +
      (-b ^ 3 * w) * invx6 w a b := by
  unfold invx4 invx6
  linear_combination (-a ^ 5 * b ^ 4 + 2 * a ^ 4 * b ^ 5 - a ^ 3 * b ^ 6 + 2 * a ^ 2 * b ^ 7
    - 2 * a * b ^ 8 + b ^ 9) * h

def invy4 {A : Type*} [CommRing A] (w a b : A) : A :=
  a ^ 4 * w + 2 * a ^ 4 + 4 * a ^ 3 * b - 2 * a ^ 2 * b ^ 2 * w + 2 * a ^ 2 * b ^ 2
    - 4 * a * b ^ 3 * w - 2 * b ^ 4 * w - b ^ 4

private theorem invy4_s {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    invy4 w (w * a) (a + b) = invy4 w a b := by
  unfold invy4
  linear_combination (a ^ 4 * w ^ 3 + a ^ 4 * w ^ 2 - 3 * a ^ 4 - 8 * a ^ 3 * b
    - 2 * a ^ 2 * b ^ 2 * w - 8 * a ^ 2 * b ^ 2 - 4 * a * b ^ 3) * h

private theorem invy4_t {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    invy4 w (a - w * b) (w * b) = invy4 w a b := by
  unfold invy4
  linear_combination (-4 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 * w - 2 * a ^ 2 * b ^ 2
    - 4 * a * b ^ 3 * w ^ 2 + 4 * a * b ^ 3 * w + b ^ 4 * w ^ 3 - 2 * b ^ 4 * w ^ 2 + b ^ 4 * w
    + b ^ 4) * h

def invy6 {A : Type*} [CommRing A] (w a b : A) : A :=
  -a ^ 6 * w - 4 * a ^ 5 * b * w - 2 * a ^ 5 * b - 5 * a ^ 4 * b ^ 2 * w - 5 * a ^ 4 * b ^ 2
    + 5 * a ^ 2 * b ^ 4 - 2 * a * b ^ 5 * w + 2 * a * b ^ 5 - b ^ 6 * w

private theorem invy6_s {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    invy6 w (w * a) (a + b) = invy6 w a b := by
  unfold invy6
  linear_combination (-a ^ 6 * w ^ 5 - 3 * a ^ 6 * w ^ 4 - 3 * a ^ 6 * w ^ 3 + a ^ 6 * w ^ 2
    + 2 * a ^ 6 * w - 4 * a ^ 5 * b * w ^ 4 - 8 * a ^ 5 * b * w ^ 3 + 2 * a ^ 5 * b * w ^ 2
    + 6 * a ^ 5 * b * w + 2 * a ^ 5 * b - 5 * a ^ 4 * b ^ 2 * w ^ 3 + 5 * a ^ 4 * b ^ 2 * w
    + 5 * a ^ 4 * b ^ 2 - 5 * a ^ 2 * b ^ 4 - 2 * a * b ^ 5) * h

private theorem invy6_t {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    invy6 w (a - w * b) (w * b) = invy6 w a b := by
  unfold invy6
  linear_combination (2 * a ^ 5 * b + 5 * a ^ 4 * b ^ 2 - 5 * a ^ 2 * b ^ 4 * w ^ 3
    + 5 * a ^ 2 * b ^ 4 * w - 5 * a ^ 2 * b ^ 4 + 4 * a * b ^ 5 * w ^ 4 - 2 * a * b ^ 5 * w ^ 3
    - 2 * a * b ^ 5 * w ^ 2 + 4 * a * b ^ 5 * w - 2 * a * b ^ 5 - b ^ 6 * w ^ 5 + b ^ 6 * w ^ 4
    - b ^ 6 * w ^ 2 + b ^ 6 * w) * h

private theorem invy_pow0 {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    16 * a ^ 9 = (15 * a ^ 5 * w - 15 * a ^ 5 + 83 * a ^ 4 * b * w + 48 * a ^ 3 * b ^ 2 * w
      + 24 * a ^ 3 * b ^ 2 - 70 * a ^ 2 * b ^ 3 * w - 70 * a ^ 2 * b ^ 3 - 35 * a * b ^ 4 * w
      - 70 * a * b ^ 4 - 21 * b ^ 5) * invy4 w a b +
      (61 * a ^ 3 * w + 61 * a ^ 3 + 21 * a ^ 2 * b * w + 42 * a ^ 2 * b + 63 * a * b ^ 2
        - 21 * b ^ 3 * w + 21 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (46 * a ^ 9 + 182 * a ^ 8 * b + 371 * a ^ 7 * b ^ 2 + 380 * a ^ 6 * b ^ 3
    + 409 * a ^ 5 * b ^ 4 + 235 * a ^ 4 * b ^ 5 - 151 * a ^ 3 * b ^ 6 - 259 * a ^ 2 * b ^ 7
    - 112 * a * b ^ 8 - 21 * b ^ 9) * h

private theorem invy_pow1 {A : Type*} [CommRing A] (w a b : A)
    (h : w ^ 2 + w + 1 = 0) :
    16 * b ^ 9 = (-21 * a ^ 5 * w - 21 * a ^ 5 - 35 * a ^ 4 * b * w - 70 * a ^ 4 * b
      - 70 * a ^ 3 * b ^ 2 - 24 * a ^ 2 * b ^ 3 * w + 24 * a ^ 2 * b ^ 3 - 83 * a * b ^ 4 * w
      - 30 * b ^ 5 * w - 15 * b ^ 5) * invy4 w a b +
      (21 * a ^ 3 * w - 21 * a ^ 3 + 63 * a ^ 2 * b * w + 42 * a * b ^ 2 * w + 21 * a * b ^ 2
        + 61 * b ^ 3 * w + 61 * b ^ 3) * invy6 w a b := by
  unfold invy4 invy6
  linear_combination (42 * a ^ 9 + 182 * a ^ 8 * b + 357 * a ^ 7 * b ^ 2 + 414 * a ^ 6 * b ^ 3
    + 355 * a ^ 5 * b ^ 4 + 259 * a ^ 4 * b ^ 5 - 115 * a ^ 3 * b ^ 6 - 293 * a ^ 2 * b ^ 7
    - 122 * a * b ^ 8 + b ^ 9) * h


/-! Specialization to the four-variable polynomial ring. -/

theorem rootC (z : ℂ) (hz : Root z) : (C z : P) ^ 2 + C z + 1 = 0 := by
  change z ^ 2 + z + 1 = 0 at hz
  simpa only [map_add, map_pow, map_one, map_zero] using
    congrArg (C : ℂ →+* P) hz

private theorem map_invx4 {A B F : Type*} [CommRing A] [CommRing B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (w a b : A) :
    f (invx4 w a b) = invx4 (f w) (f a) (f b) := by
  simp [invx4]

private theorem map_invx6 {A B F : Type*} [CommRing A] [CommRing B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (w a b : A) :
    f (invx6 w a b) = invx6 (f w) (f a) (f b) := by
  simp [invx6, map_ofNat]

private theorem map_invy4 {A B F : Type*} [CommRing A] [CommRing B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (w a b : A) :
    f (invy4 w a b) = invy4 (f w) (f a) (f b) := by
  simp [invy4, map_ofNat]

private theorem map_invy6 {A B F : Type*} [CommRing A] [CommRing B]
    [FunLike F A B] [RingHomClass F A B] (f : F) (w a b : A) :
    f (invy6 w a b) = invy6 (f w) (f a) (f b) := by
  simp [invy6, map_ofNat]

theorem invx4_positive (z : ℂ) (hz : Root z) :
    positive z (invx4 (C z : P) (X 0) (X 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_invx4]
    simpa [sAct, aeval_X, aeval_C, map_pow] using
      invx4_s (C z : P) (X 0) (X 1) (rootC z hz)
  · rw [map_invx4]
    simpa [tAct, aeval_X, aeval_C, map_pow] using
      invx4_t (C z : P) (X 0) (X 1) (rootC z hz)
  · rw [map_invx4]
    simp [invx4]

theorem invx6_positive (z : ℂ) (hz : Root z) :
    positive z (invx6 (C z : P) (X 0) (X 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_invx6]
    simpa [sAct, aeval_X, aeval_C, map_pow] using
      invx6_s (C z : P) (X 0) (X 1) (rootC z hz)
  · rw [map_invx6]
    simpa [tAct, aeval_X, aeval_C, map_pow] using
      invx6_t (C z : P) (X 0) (X 1) (rootC z hz)
  · rw [map_invx6]
    simp [invx6]

theorem invy4_positive (z : ℂ) (hz : Root z) :
    positive z (invy4 (C z : P) (X 2) (X 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_invy4]
    simpa [sAct, aeval_X, aeval_C, map_pow] using
      invy4_s (C z : P) (X 2) (X 3) (rootC z hz)
  · rw [map_invy4]
    simpa [tAct, aeval_X, aeval_C, map_pow] using
      invy4_t (C z : P) (X 2) (X 3) (rootC z hz)
  · rw [map_invy4]
    simp [invy4]

theorem invy6_positive (z : ℂ) (hz : Root z) :
    positive z (invy6 (C z : P) (X 2) (X 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_invy6]
    simpa [sAct, aeval_X, aeval_C, map_pow] using
      invy6_s (C z : P) (X 2) (X 3) (rootC z hz)
  · rw [map_invy6]
    simpa [tAct, aeval_X, aeval_C, map_pow] using
      invy6_t (C z : P) (X 2) (X 3) (rootC z hz)
  · rw [map_invy6]
    simp [invy6]


/-- Each variable has its ninth power in the Hilbert ideal. -/
private theorem pow_mem (z : ℂ) (hz : Root z) (i : Fin 4) :
    (X i : P) ^ 9 ∈ hilbertIdeal z := by
  have hx4 : invx4 (C z : P) (X 0) (X 1) ∈ hilbertIdeal z :=
    Ideal.subset_span (invx4_positive z hz)
  have hx6 : invx6 (C z : P) (X 0) (X 1) ∈ hilbertIdeal z :=
    Ideal.subset_span (invx6_positive z hz)
  have hy4 : invy4 (C z : P) (X 2) (X 3) ∈ hilbertIdeal z :=
    Ideal.subset_span (invy4_positive z hz)
  have hy6 : invy6 (C z : P) (X 2) (X 3) ∈ hilbertIdeal z :=
    Ideal.subset_span (invy6_positive z hz)
  have hu : IsUnit (16 : P) := by
    have h : IsUnit (16 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h.map (C : ℂ →+* P)
  fin_cases i
  · change (X 0 : P) ^ 9 ∈ hilbertIdeal z
    rw [invx_pow0 (C z : P) (X 0) (X 1) (rootC z hz)]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · change (X 1 : P) ^ 9 ∈ hilbertIdeal z
    rw [invx_pow1 (C z : P) (X 0) (X 1) (rootC z hz)]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx4) (Ideal.mul_mem_left _ _ hx6)
  · apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
    change 16 * (X 2 : P) ^ 9 ∈ hilbertIdeal z
    rw [invy_pow0 (C z : P) (X 2) (X 3) (rootC z hz)]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)
  · apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
    change 16 * (X 3 : P) ^ 9 ∈ hilbertIdeal z
    rw [invy_pow1 (C z : P) (X 2) (X 3) (rootC z hz)]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy4) (Ideal.mul_mem_left _ _ hy6)

/-- The diagonal coinvariant algebra is finite over the coefficient field. -/
theorem finiteDR (z : ℂ) (hz : Root z) : Module.Finite ℂ (DR z) := by
  let q : P →ₐ[ℂ] DR z := Ideal.Quotient.mkₐ ℂ (hilbertIdeal z)
  let f : Fin 4 → DR z := fun i => q (X i)
  have hadj : Algebra.adjoin ℂ (Set.range f) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have h : aeval f = q := by
      ext i
      simp [f]
    rw [h, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective ℂ _
  have hi (i : Fin 4) : IsIntegral ℂ (f i) := by
    have hp : (f i) ^ 9 = 0 := by
      rw [show (f i) ^ 9 = q ((X i) ^ 9) by simp [f]]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (pow_mem z hz i)
    apply IsIntegral.of_pow (n := 9) (by decide)
    rw [hp]
    exact isIntegral_zero
  have hfg := fg_adjoin_of_finite (R := ℂ) (Set.finite_range f)
    (by rintro x ⟨i, rfl⟩; exact hi i)
  rw [hadj] at hfg
  change (⊤ : Submodule ℂ (DR z)).FG at hfg
  exact ⟨hfg⟩

end Stump

#print axioms Stump.finiteDR
