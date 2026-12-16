import Weight
import Integral

namespace Marin.Explicit
open LaurentPolynomial Matrix
noncomputable section

-- Projective classes, retaining the class of the zero matrix.
def Rel (x y : Mat K) := ∃ c : K, c ≠ 0 ∧ x = c • y
abbrev V := Quot Rel
def cls := Quot.mk Rel
def actM (a : Mat K) : V → V :=
  Quot.lift (fun x => cls (x * a)) (by
    rintro x y ⟨c,h,rfl⟩
    exact Quot.sound ⟨c,h,Matrix.smul_mul ..⟩)

theorem cls_ne {x : Mat K} (h : x ≠ 0) : cls x ≠ cls 0 := by
  let z : V → Prop := Quot.lift (· = 0) (by
    rintro a b ⟨c,hc,rfl⟩
    simp [smul_eq_zero, hc])
  intro he
  exact h (show z (cls x) by rw [he]; exact rfl)

def adjusted (a : Mat L) (k : ℤ) := readM generic G * ((T k : L) • a * readM generic H)

theorem adj_one (k : ℤ) : adjusted 1 k = (T k : L) • (1 : Mat L) := by
  have h := checked generic gh
  rw [read_prod, read_eye] at h
  rw [adjusted, Matrix.smul_mul, one_mul, Matrix.mul_smul, h]

theorem adj_mul (x y : Mat L) (k l : ℤ) :
    adjusted (x*y) (k+l) = adjusted x k * adjusted y l := by
  have h := checked generic hg
  rw [read_prod, read_eye] at h
  simp only [adjusted, Matrix.mul_smul, Matrix.smul_mul, smul_smul, T_add]
  simp only [mul_assoc]
  rw [← mul_assoc (readM generic H) (readM generic G), h, one_mul, mul_comm (T k) (T l)]

def red (x : Weighted generic) (k : ℤ) (f : V → V) : Prop :=
  ∃ p : Mat (Polynomial K), Polynomial.toLaurent.mapMatrix p = adjusted x.val k ∧
    f = actM (Polynomial.constantCoeff.mapMatrix p)

theorem map_scalar {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : A) :
    f.mapMatrix (c • (1 : Mat A)) = f c • (1 : Mat B) := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.one_apply, apply_ite f]

theorem ccX : Polynomial.constantCoeff (Polynomial.X : Polynomial K) = 0 := Polynomial.coeff_X_zero
theorem ccC (a : K) : Polynomial.constantCoeff (Polynomial.C a) = a := Polynomial.coeff_C_zero

def rep : Representation braid (Weighted generic) V where
  one := unit generic
  mul := times generic
  mat := image generic univ
  unit := image_unit generic univ
  hom := image_mul generic univ
  left x := determined generic univ (one_mul x.val)
  right x := determined generic univ (mul_one x.val)
  wt := Weighted.wt
  wtMul _ _ := rfl
  zero := cls 0
  red := red
  unique := by
    rintro x k _ _ ⟨p,h,rfl⟩ ⟨q,g,rfl⟩ v
    have : p = q := Matrix.map_injective Polynomial.toLaurent_injective (h.trans g.symm)
    rw [this]
  identity := by
    refine ⟨1, ?_, ?_⟩
    · change _ = adjusted 1 0
      rw [map_one, adj_one, T_zero, one_smul]
    · rw [map_one]
      funext v
      exact Quot.inductionOn v fun x => congrArg cls (mul_one x).symm
  vanish k hk := by
    refine ⟨(Polynomial.X : Polynomial K) ^ k.toNat • 1, ?_, ?_⟩
    · change _ = adjusted 1 k
      rw [map_scalar, Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg hk.le, adj_one]
    · rw [map_scalar, map_pow, ccX, zero_pow (by omega : k.toNat ≠ 0), zero_smul]
      funext v
      exact Quot.inductionOn v fun x => congrArg cls (mul_zero x).symm
  compose := by
    rintro x y k l _ _ ⟨p,h,rfl⟩ ⟨q,g,rfl⟩
    refine ⟨p*q, ?_, ?_⟩
    · rw [map_mul, h, g, ← adj_mul]; rfl
    · rw [map_mul]
      funext v
      exact Quot.inductionOn v fun a => congrArg cls (mul_assoc a _ _)

theorem reduce (x : Code) (hx : integral x = true) :
    ∃ p : Mat (Polynomial K), Polynomial.toLaurent.mapMatrix p = readM generic x ∧
      Polynomial.constantCoeff.mapMatrix p = readM base (atZero x) := by
  induction x with
  | nil => exact ⟨0, map_zero _, map_zero _⟩
  | cons t ts ih =>
    simp [integral] at hx
    obtain ⟨p,h,g⟩ := ih (by simpa [integral] using hx.2)
    refine ⟨stdBasisMatrix t.i t.j
      (Polynomial.C ((t.c : K) * q ^ t.a) * Polynomial.X ^ t.b.toNat) + p, ?_, ?_⟩
    · rw [map_add, h, RingHom.mapMatrix_apply, map_stdBasisMatrix, map_mul,
        Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg hx.1, Polynomial.toLaurent_C,
        map_mul, map_intCast]
      rfl
    · rw [map_add, g, RingHom.mapMatrix_apply, map_stdBasisMatrix, map_mul,
        map_pow, ccX, ccC]
      by_cases hb : t.b = 0
      · simp [atZero, hb, readM, single, base]
      · simp [atZero, hb, zero_pow (by omega : t.b.toNat ≠ 0)]


theorem read_adjusted (x : Code) (k : ℤ) :
    readM generic (changeBasis k x) = adjusted (readM generic x) k := by
  simp [changeBasis, read_norm, read_prod, read_scale, generic.q0, adjusted]

def act (x : Factor) := actM (readM base (D x))
theorem reduce_simple (x : Factor) :
    rep.red (rep.mat (braid.simple x)) (4 - degree x) (act x) := by
  obtain ⟨p,h,g⟩ := reduce _ (good_all x).1
  refine ⟨p, ?_, ?_⟩
  · change _ = adjusted (image generic univ _).val _
    rw [h, scaled, read_adjusted, image_val, on_simple]
  · rw [g, checked base (good_all x).2]; rfl

theorem inverse_delta :
    (T (-1) : L) • onBraid generic (braid.delta (-1)) = (T 1 : L) • eval generic deltaWord := by
  have h : eval generic deltaWord * onBraid generic (braid.delta (-1)) = 1 := by
    rw [← on_delta, ← on_mul, ← braid.power_add, show (1 + -1 : ℤ) = 0 by decide, braid.power_zero]
    exact nil generic
  have g := congrArg (fun a => a * onBraid generic (braid.delta (-1))) (delta_sq generic)
  dsimp only at g
  rw [mul_assoc, h, mul_one, Matrix.smul_mul, one_mul] at g
  rw [g, smul_smul]
  change _ = ((T 1 : L) * T (-2)) • _
  rw [← T_add, show (1 + -2 : ℤ) = -1 by decide]

theorem reduce_delta (i : ℤ) (hi : i = 1 ∨ i = -1) :
    ∃ f, rep.red (rep.mat (braid.delta i)) i f := by
  obtain ⟨p,h,_⟩ := reduce _ j_ok
  refine ⟨_,p,?_,rfl⟩
  change _ = adjusted (image generic univ _).val _
  rw [h, J, read_adjusted, image_val]
  rcases hi with rfl | rfl
  · rw [on_delta]; rfl
  · unfold adjusted
    rw [inverse_delta]; rfl
end
end Marin.Explicit
