import G4Defs
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 250000
namespace Stump
open MvPolynomial
private abbrev x : R := X 0
private abbrev y : R := X 1
/- The quartic is the product of the four linear factors in its vanishing
   locus. The sextic is normalized to restrict to x^6 on y = 0. -/
private def quartic (z : ℂ) : R := y*x*(y-x)*(y+C z*x)
private def sextic (z : ℂ) : R :=
  y^6 + C (2*z-2)* (x*y^5) + C (-5*z)*(x^2*y^4) +
    C (5*z+5)*(x^4*y^2) + C (-2*z-4)*(x^5*y) + x^6
private def Inv (z : ℂ) (p : R) := sx z p = p ∧ tx z p = p
private lemma root_cube {z : ℂ} (h : Root z) : z^3 = 1 := by
  unfold Root at h
  linear_combination (z-1)*h
private lemma root_ne_zero {z : ℂ} (h : Root z) : z ≠ 0 := by
  intro he
  simp [Root, he] at h
private lemma root_ne_one {z : ℂ} (h : Root z) : z ≠ 1 := by
  intro he
  norm_num [Root, he] at h
private lemma root_ne_neg_one {z : ℂ} (h : Root z) : z ≠ -1 := by
  intro he
  norm_num [Root, he] at h
private lemma C_root {z : ℂ} (h : Root z) : (C z : R)^2 + C z + 1 = 0 := by
  simpa only [map_add, map_pow, map_one, map_zero] using congrArg (C : ℂ →+* R) h
private lemma quartic_hom (z : ℂ) : (quartic z).IsHomogeneous 4 := by
  exact (((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 0)).mul
    ((isHomogeneous_X ℂ 1).sub (isHomogeneous_X ℂ 0))).mul
    ((isHomogeneous_X ℂ 1).add (isHomogeneous_C_mul_X z 0))
private lemma sextic_hom (z : ℂ) : (sextic z).IsHomogeneous 6 := by
  exact (((((isHomogeneous_X_pow (R := ℂ) 1 6).add
    (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X_pow (R := ℂ) 1 5)).C_mul _)).add
    (((isHomogeneous_X_pow (R := ℂ) 0 2).mul (isHomogeneous_X_pow (R := ℂ) 1 4)).C_mul _)).add
    (((isHomogeneous_X_pow (R := ℂ) 0 4).mul (isHomogeneous_X_pow (R := ℂ) 1 2)).C_mul _)).add
    (((isHomogeneous_X_pow (R := ℂ) 0 5).mul (isHomogeneous_X ℂ 1)).C_mul _)).add
    (isHomogeneous_X_pow (R := ℂ) 0 6)
/- Polynomial identities checked by ring normalization modulo z² + z + 1. -/
private lemma quartic_inv {z : ℂ} (hz : Root z) : Inv z (quartic z) := by
  have h := C_root hz
  constructor
  · simp only [quartic, sx, x, y, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, algebraMap_eq, map_neg, map_ofNat]
    let w : R := C z
    linear_combination (-y*(x - y)*(w^2*x - w^2*y - x)*(w^3*x - w^3*y - w^2*x + w^2*y + w*x - w*y + y)) * h
  · simp only [quartic, tx, x, y, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, algebraMap_eq, map_neg, map_ofNat]
    let w : R := C z
    linear_combination (x*y*(w^2*y + x - y)*(w^2*y + w*x - w*y + y)) * h
private lemma sextic_inv {z : ℂ} (hz : Root z) : Inv z (sextic z) := by
  have h := C_root hz
  constructor
  · simp only [sextic, sx, x, y, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, algebraMap_eq, map_neg, map_ofNat]
    let w : R := C z
    linear_combination ((x - y)*(w^2*x - w^2*y - x)*(w^8*x^4 - 4*w^8*x^3*y + 6*w^8*x^2*y^2 - 4*w^8*x*y^3 + w^8*y^4 - w^7*x^4 + 2*w^7*x^3*y - 2*w^7*x*y^3 + w^7*y^4 + w^6*x^4 - 5*w^6*x^3*y + 9*w^6*x^2*y^2 - 7*w^6*x*y^3 + 2*w^6*y^4 + w^5*x^3*y - 3*w^5*x*y^3 + 2*w^5*y^4 - 2*w^4*x^3*y + 5*w^4*x^2*y^2 - 4*w^4*x*y^3 + w^4*y^4 - w^3*x^3*y + 2*w^3*x^2*y^2 + 2*w^3*x*y^3 - 3*w^3*y^4 + w^2*x^4 - 2*w^2*x^3*y + 2*w^2*x^2*y^2 - 3*w^2*x*y^3 + 2*w^2*y^4 - w*x^4 + w*x^3*y + w*x^2*y^2 + w*x*y^3 - 4*w*y^4 + x^4 - 3*x^3*y + 2*x^2*y^2 + 2*x*y^3 + 2*y^4)) * h
  · simp only [sextic, tx, x, y, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, algebraMap_eq, map_neg, map_ofNat]
    let w : R := C z
    linear_combination (-y*(w^2*y + x - y)*(-w^8*y^4 - 2*w^7*x*y^3 + w^7*y^4 - w^6*x*y^3 - w^6*y^4 - 3*w^5*x^2*y^2 + w^5*x*y^3 + w^4*x^2*y^2 - 2*w^4*x*y^3 + 3*w^3*x^3*y + w^3*x^2*y^2 - w^3*x*y^3 - w^2*x^3*y - 2*w^2*x^2*y^2 + 2*w^2*x*y^3 - w^2*y^4 + 2*w*x^4 + 2*w*x^3*y + 2*w*x^2*y^2 - 3*w*x*y^3 + w*y^4 - 4*x^4 + x^3*y + x^2*y^2 + x*y^3 - y^4)) * h

/- Restrict to the parametrized line (a*x,b*x), using the same polynomial
   ring for the codomain. -/
private def res (a b : ℂ) : R →ₐ[ℂ] R := aeval ![C a*x, C b*x]
@[simp] private lemma res_x (a b : ℂ) : res a b x = C a*x := by simp [res,x]
@[simp] private lemma res_y (a b : ℂ) : res a b y = C b*x := by simp [res,y]
private lemma res_s (z a b : ℂ) (p : R) :
    res a b (sx z p) = res (z^2*(a-b)) b p := by
  have hh : (res a b).comp (sx z) = res (z^2*(a-b)) b := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [sx, res, x, y] <;> ring
  exact DFunLike.congr_fun hh p
private lemma res_t (z a b : ℂ) (p : R) :
    res a b (tx z p) = res a (a+z^2*b) p := by
  have hh : (res a b).comp (tx z) = res a (a+z^2*b) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [tx, res, x, y] <;> ring
  exact DFunLike.congr_fun hh p
private lemma line_s {z : ℂ} {p : R} (hp : Inv z p) (a b : ℂ) :
    res a b p = res (z^2*(a-b)) b p := by rw [← res_s, hp.1]
private lemma line_t {z : ℂ} {p : R} (hp : Inv z p) (a b : ℂ) :
    res a b p = res a (a+z^2*b) p := by rw [← res_t, hp.2]

/- The two substitutions reach all four lines from (1,0). The final
   loop returns to the first line with parameter multiplied by -z. -/
private lemma lines {z : ℂ} (hz : Root z) {p : R} (hp : Inv z p) :
    res 1 0 p = res 1 1 p ∧ res 1 0 p = res 0 1 p ∧
      res 1 0 p = res 1 (-z) p ∧ res 1 0 p = res (-z) 0 p := by
  have h : z^2+z+1 = 0 := hz
  have h3 := root_cube hz
  have h11 : res 1 0 p = res 1 1 p := by simpa using line_t hp 1 0
  have h01 : res 1 1 p = res 0 1 p := by simpa using line_s hp 1 1
  have e1 : 1 + z^2 = -z := by linear_combination h
  have e2 : z^2*(1-(-z)) = -z := by linear_combination h3 + h
  have e3 : -z+z^2*(-z) = z^2 := by linear_combination -h3-h
  have e4 : -z+z^2*z^2 = 0 := by linear_combination z*h3
  have h1z : res 1 1 p = res 1 (-z) p := by
    simpa only [mul_one,e1] using line_t hp 1 1
  have hzz : res 1 (-z) p = res (-z) (-z) p := by
    simpa only [e2] using line_s hp 1 (-z)
  have hz0 : res (-z) (-z) p = res (-z) (z^2) p := by
    simpa only [e3] using line_t hp (-z) (-z)
  have hz0' : res (-z) (z^2) p = res (-z) 0 p := by
    exact (line_t hp (-z) (z^2)).trans (congrArg (fun b : ℂ => res (-z) b p) e4)
  exact ⟨h11, h11.trans h01, h11.trans h1z, h11.trans (h1z.trans (hzz.trans (hz0.trans hz0')))⟩

private lemma dvd_sub_aeval (l u v : R) (h0 : l ∣ x-u) (h1 : l ∣ y-v) (p : R) :
    l ∣ p - aeval ![u,v] p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [algebraMap_eq]
  | add p q hp hq =>
    rw [map_add]
    convert dvd_add hp hq using 1; ring
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    have hi : l ∣ X i - (![u,v] : Fin 2 → R) i := by
      fin_cases i
      · simpa [x] using h0
      · simpa [y] using h1
    convert dvd_add (dvd_mul_of_dvd_left hp (X i)) (dvd_mul_of_dvd_right hi (aeval ![u,v] p)) using 1; ring

private lemma line_div (t : ℂ) (p : R) (hp : res 1 t p = 0) : y-C t*x ∣ p := by
  have hd := dvd_sub_aeval (y-C t*x) x (C t*x) (by simp) (dvd_refl _) p
  have he : res 1 t = aeval ![x,C t*x] := by simp [res]
  rw [he] at hp
  rw [hp,sub_zero] at hd
  exact hd

private lemma vertical_div (p : R) (hp : res 0 1 p = 0) : x ∣ p := by
  have he : (aeval ![y,y] : R →ₐ[ℂ] R).comp (res 0 1) = aeval ![0,y] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [res,x,y]
  have hz := DFunLike.congr_fun he p
  change (aeval ![y,y] : R →ₐ[ℂ] R) (res 0 1 p) = _ at hz
  rw [hp,map_zero] at hz
  have hd := dvd_sub_aeval x 0 y (by simp) (by simp) p
  rw [← hz,sub_zero] at hd
  exact hd

/- Factor the four linear forms successively. On each new line the
   previously extracted factors have nonzero restrictions. -/
private lemma quartic_div {z : ℂ} (hz : Root z) {p : R} (hp : Inv z p) (hr : res 1 0 p = 0) :
    quartic z ∣ p := by
  obtain ⟨h11,h01,h1z,_⟩ := lines hz hp
  replace h11 := h11.symm.trans hr
  replace h01 := h01.symm.trans hr
  replace h1z := h1z.symm.trans hr
  obtain ⟨q,hq⟩ := line_div 0 p hr
  simp only [map_zero, zero_mul, sub_zero] at hq
  have hq01 : res 0 1 q = 0 := by
    rw [hq,map_mul,res_y,map_one,one_mul] at h01
    exact (mul_eq_zero.mp h01).resolve_left (X_ne_zero 0)
  obtain ⟨r,hr'⟩ := vertical_div q hq01
  have hpr : p = y*x*r := by rw [hq,hr',mul_assoc]
  have hr11 : res 1 1 r = 0 := by
    rw [hpr,map_mul,map_mul,res_x,res_y,map_one,one_mul] at h11
    exact (mul_eq_zero.mp h11).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 0))
  obtain ⟨s,hs⟩ := line_div 1 r hr11
  simp only [map_one,one_mul] at hs
  have hps : p = y*x*(y-x)*s := by rw [hpr,hs]; simp only [mul_assoc]
  have hs1z : res 1 (-z) s = 0 := by
    rw [hps,map_mul,map_mul,map_mul,map_sub,res_x,res_y,map_one,one_mul] at h1z
    have hn : C (-z)*x - x ≠ 0 := by
      have he : C (-z)*x - x = C (-z-1)*x := by simp; ring
      rw [he]
      exact mul_ne_zero (C_ne_zero.mpr (by intro hh; apply root_ne_neg_one hz; linear_combination -hh)) (X_ne_zero 0)
    exact (mul_eq_zero.mp h1z).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (root_ne_zero hz))) (X_ne_zero 0)) (X_ne_zero 0)) hn)
  obtain ⟨t,ht⟩ := line_div (-z) s hs1z
  refine ⟨t,?_⟩
  rw [hps,ht,map_neg,neg_mul,sub_neg_eq_add,quartic]
  simp only [mul_assoc]

private lemma res_quartic (z : ℂ) : res 1 0 (quartic z) = 0 := by
  simp [quartic,res,x,y]
private lemma res_sextic (z : ℂ) : res 1 0 (sextic z) = x^6 := by
  simp [sextic,res,x,y]
private lemma quartic_ne (z : ℂ) : quartic z ≠ 0 := by
  have hyx : y-x ≠ 0 := by
    intro hh
    have he := congrArg (res 0 1) hh
    simp at he
  have hyzx : y+C z*x ≠ 0 := by
    intro hh
    have he := congrArg (res 0 1) hh
    simp [algebraMap_eq] at he
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 1) (X_ne_zero 0)) hyx) hyzx

private lemma res_hom {p : R} {n : ℕ} (hp : p.IsHomogeneous n) (a b : ℂ) :
    res a b p = C (eval ![a,b] p) * x^n := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => simp [ihp,ihq,add_mul]
  | monomial d r hd =>
    have hdn : d 0 + d 1 = n := by
      change Finsupp.weight (fun _ : Fin 2 => (1 : ℕ)) d = n at hd
      rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
      exact hd
    rw [res,aeval_monomial,eval_monomial]
    simp only [algebraMap_eq,Finsupp.prod_pow,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,map_mul,map_pow]
    rw [← hdn,pow_add]
    ring

private lemma res_scale (a : ℂ) : (res a 0) = (aeval ![C a*x,y] : R →ₐ[ℂ] R).comp (res 1 0) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [res,x,y,algebraMap_eq]

private lemma res_scale_hom {p : R} {n : ℕ} (hp : p.IsHomogeneous n) (a : ℂ) :
    res a 0 p = C (a^n) * res 1 0 p := by
  rw [res_scale a, AlgHom.comp_apply, res_hom hp 1 0]
  simp [x,algebraMap_eq,mul_pow,map_pow]
  ring

private lemma comp_component (A : R →ₐ[ℂ] R)
    (hA : ∀ i : Fin 2, (A (X i)).IsHomogeneous 1) (n : ℕ) (p : R) :
    homogeneousComponent n (A p) = A (homogeneousComponent n p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial d r =>
    have h := isHomogeneous_monomial (σ := Fin 2) r (n := d.degree) rfl
    have h' : (A (monomial d r)).IsHomogeneous d.degree := by
      rw [aeval_unique A]
      simpa only [one_mul,Function.comp_def] using h.aeval _ hA
    rw [homogeneousComponent_of_mem h',homogeneousComponent_of_mem h]
    split <;> simp_all

private lemma sx_hom (z : ℂ) (i : Fin 2) : (sx z (X i)).IsHomogeneous 1 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simp only [sx,aeval_X,Matrix.cons_val_zero]
    exact ((isHomogeneous_X ℂ (0 : Fin 2)).sub (isHomogeneous_X ℂ 1)).C_mul (z^2)
  · simp only [sx,aeval_X,Matrix.cons_val_one]
    exact isHomogeneous_X ℂ (1 : Fin 2)
private lemma tx_hom (z : ℂ) (i : Fin 2) : (tx z (X i)).IsHomogeneous 1 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simp only [tx,aeval_X,Matrix.cons_val_zero]
    exact isHomogeneous_X ℂ (0 : Fin 2)
  · simp only [tx,aeval_X,Matrix.cons_val_one]
    exact (isHomogeneous_X ℂ (0 : Fin 2)).add (isHomogeneous_C_mul_X (z^2) 1)
private lemma inv_component {z : ℂ} {p : R} (hp : Inv z p) (n : ℕ) :
    Inv z (homogeneousComponent n p) := by
  constructor
  · rw [← comp_component (sx z) (sx_hom z),hp.1]
  · rw [← comp_component (tx z) (tx_hom z),hp.2]

private lemma component_mul (f : R) {m : ℕ} (hf : f.IsHomogeneous m) (n : ℕ) (p : R) :
    homogeneousComponent (m+n) (f*p) = f*homogeneousComponent n p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [mul_add,hp,hq]
  | monomial d r =>
    have h := isHomogeneous_monomial (σ := Fin 2) r (n := d.degree) rfl
    rw [homogeneousComponent_of_mem (hf.mul h),homogeneousComponent_of_mem h]
    by_cases he : n = d.degree <;> simp [he]

/- The parameter multiplier -z is a primitive sixth root. -/
private lemma six_dvd {z : ℂ} (hz : Root z) {n : ℕ} (hn : (-z)^n = 1) : 6 ∣ n := by
  have h : z^2 + z + 1 = 0 := hz
  have h3 := root_cube hz
  have h6 : (-z)^6 = 1 := by
    calc
      (-z)^6 = (z^3)^2 := by ring
      _ = 1 := by rw [h3]; norm_num
  have hm : (-z)^(n%6) = 1 := (pow_eq_pow_mod n h6).symm.trans hn
  have hb : n%6 < 6 := Nat.mod_lt _ (by decide)
  apply Nat.dvd_of_mod_eq_zero
  interval_cases he : n%6
  · rfl
  · apply False.elim
    apply root_ne_neg_one hz
    linear_combination -hm
  · have hh : z = -2 := by linear_combination h-hm
    rw [hh] at h
    norm_num at h
  · have hh : (1 : ℂ) = -1 := by linear_combination -hm-h3
    norm_num at hh
  · exfalso
    apply root_ne_one hz
    linear_combination hm-z*h3
  · exfalso
    apply root_ne_zero hz
    linear_combination h+hm+z^2*h3

private lemma nonzero_res_dvd {z : ℂ} (hz : Root z) {p : R} {n : ℕ}
    (hp : p.IsHomogeneous n) (hi : Inv z p) (hr : res 1 0 p ≠ 0) : 6 ∣ n := by
  have he := (lines hz hi).2.2.2
  rw [res_scale_hom hp (-z)] at he
  have hh : (1 : R) * res 1 0 p = C ((-z)^n) * res 1 0 p := by simpa using he
  have hc : (1 : R) = C ((-z)^n) := mul_right_cancel₀ hr hh
  apply six_dvd hz
  apply C_injective (Fin 2) ℂ
  simpa only [map_one] using hc.symm

private def gen (z : ℂ) : R →ₐ[ℂ] R := aeval ![quartic z,sextic z]
private lemma gen_x (z : ℂ) : gen z x = quartic z := by simp [gen,x]
private lemma gen_y (z : ℂ) : gen z y = sextic z := by simp [gen,y]
private lemma gen_inv {z : ℂ} (hz : Root z) (q : R) : Inv z (gen z q) := by
  have hs : (sx z).comp (gen z) = gen z := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · change sx z (gen z x) = gen z x
      rw [gen_x]
      exact (quartic_inv hz).1
    · change sx z (gen z y) = gen z y
      rw [gen_y]
      exact (sextic_inv hz).1
  have ht : (tx z).comp (gen z) = gen z := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · change tx z (gen z x) = gen z x
      rw [gen_x]
      exact (quartic_inv hz).2
    · change tx z (gen z y) = gen z y
      rw [gen_y]
      exact (sextic_inv hz).2
  exact ⟨DFunLike.congr_fun hs q, DFunLike.congr_fun ht q⟩

/- Restriction kills the quartic and sends the sextic to x^6. A relation
   must be divisible by its first variable, and cancellation gives a
   relation of strictly smaller total degree. -/
private lemma gen_kernel {z : ℂ} (q : R) (hq : gen z q = 0) : q = 0 := by
  have he : (res 1 0).comp (gen z) = (expand 6 : R →ₐ[ℂ] R).comp (res 0 1) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · change res 1 0 (gen z x) = expand 6 (res 0 1 x)
      rw [gen_x,res_quartic,res_x,map_zero,zero_mul,map_zero]
    · change res 1 0 (gen z y) = expand 6 (res 0 1 y)
      rw [gen_y,res_sextic,res_y,map_one,one_mul]
      simp [x]
  generalize hn : q.totalDegree = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_contra hne
    have hh := DFunLike.congr_fun he q
    change res 1 0 (gen z q) = expand 6 (res 0 1 q) at hh
    rw [hq,map_zero] at hh
    have hr : res 0 1 q = 0 := by
      apply expand_injective (by decide : 0 < 6)
      simpa using hh.symm
    obtain ⟨r,hr'⟩ := vertical_div q hr
    have hrne : r ≠ 0 := by intro hz; simp [hr',hz] at hne
    have hdeg : r.totalDegree < n := by
      rw [← hn,hr',totalDegree_mul_of_isDomain (X_ne_zero 0) hrne]
      simp [x]
    have hrgen : gen z r = 0 := by
      rw [hr',map_mul,gen_x] at hq
      exact (mul_eq_zero.mp hq).resolve_left (quartic_ne z)
    exact hrne (ih _ hdeg r hrgen rfl)

private lemma gen_injective (z : ℂ) : Function.Injective (gen z) := by
  intro p q h
  apply sub_eq_zero.mp
  apply gen_kernel (z := z)
  rw [map_sub,h,sub_self]

private lemma inv_div {z : ℂ} (hz : Root z) {p r : R} (hp : Inv z p)
    (he : p = quartic z*r) : Inv z r := by
  constructor
  · apply mul_left_cancel₀ (quartic_ne z)
    simpa only [he,map_mul,(quartic_inv hz).1] using hp.1
  · apply mul_left_cancel₀ (quartic_ne z)
    simpa only [he,map_mul,(quartic_inv hz).2] using hp.2

/- A homogeneous invariant either restricts to zero on the first line,
   or has degree divisible by six. In the latter case subtract the matching
   scalar multiple of a sextic power. The remaining invariant is divisible
   by the quartic, with an invariant homogeneous quotient of smaller degree. -/
private lemma gen_hom_range {z : ℂ} (hz : Root z) (n : ℕ) (p : R)
    (hp : p.IsHomogeneous n) (hi : Inv z p) : ∃ q : R, gen z q = p := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have step (r : R) (hr : r.IsHomogeneous n) (hri : Inv z r)
        (hr0 : res 1 0 r = 0) : ∃ q : R, gen z q = r := by
      by_cases hzero : r = 0
      · exact ⟨0, by simp [hzero]⟩
      obtain ⟨v,hv⟩ := quartic_div hz hri hr0
      have hvne : v ≠ 0 := by intro h; simp [hv,h] at hzero
      have hdeg : n = 4 + v.totalDegree := by
        rw [← hr.totalDegree hzero,hv,totalDegree_mul_of_isDomain (quartic_ne z) hvne,
          (quartic_hom z).totalDegree (quartic_ne z)]
      let w := homogeneousComponent v.totalDegree v
      have hw : r = quartic z*w := by
        calc
          r = homogeneousComponent n r := (homogeneousComponent_eq_self hr).symm
          _ = quartic z*w := by rw [hdeg,hv,component_mul _ (quartic_hom z)]
      have hwi := inv_div hz hri hw
      obtain ⟨q,hq⟩ := ih v.totalDegree (by omega) w (homogeneousComponent_isHomogeneous _ _) hwi
      exact ⟨x*q, by rw [map_mul,gen_x,hq,← hw]⟩
    by_cases hr : res 1 0 p = 0
    · exact step p hp hi hr
    · obtain ⟨k,hk⟩ := nonzero_res_dvd hz hp hi hr
      let c := eval ![1,0] p
      let r := p - C c * sextic z ^ k
      have hrh : r.IsHomogeneous n := by
        apply hp.sub
        rw [hk]
        exact ((sextic_hom z).pow k).C_mul c
      have hri : Inv z r := by
        constructor
        · simp [r,map_sub,map_mul,map_pow,algebraMap_eq,hi.1,(sextic_inv hz).1]
        · simp [r,map_sub,map_mul,map_pow,algebraMap_eq,hi.2,(sextic_inv hz).2]
      have hr0 : res 1 0 r = 0 := by
        dsimp only [r]
        rw [map_sub,map_mul,map_pow,res_sextic,res_hom hp 1 0,hk,pow_mul]
        simp [algebraMap_eq,c]
      obtain ⟨q,hq⟩ := step r hrh hri hr0
      exact ⟨q+C c*y^k, by rw [map_add,map_mul,map_pow,gen_y,hq]; simp [algebraMap_eq,r]⟩

theorem basicDegrees (z : ℂ) (hz : Root z) : BasicDegrees z := by
  refine ⟨quartic z,sextic z,quartic_hom z,sextic_hom z,gen_injective z,?_⟩
  intro p
  change Inv z p ↔ ∃ q : R, gen z q = p
  constructor
  · intro hp
    have hh : ∀ n : ℕ, ∃ q : R, gen z q = homogeneousComponent n p := fun n =>
      gen_hom_range hz n _ (homogeneousComponent_isHomogeneous n p) (inv_component hp n)
    classical
    choose q hq using hh
    refine ⟨∑ n ∈ Finset.range (p.totalDegree+1), q n, ?_⟩
    simp only [map_sum,hq,sum_homogeneousComponent]
  · rintro ⟨q,rfl⟩
    exact gen_inv hz q

#print axioms basicDegrees
end Stump
