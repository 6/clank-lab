import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! One-coordinate tests. We choose the poles directly in the q-plane, and use the
infinite subpool hypothesis for both polynomial identities. -/

open Polynomial
open scoped ComplexConjugate
noncomputable section
namespace Interp
noncomputable abbrev k := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
noncomputable def W (f : ℕ → ℕ → ℂ) (s : Set ℕ) : Submodule k ℂ :=
  Submodule.span k {z | ∃ a ∈ s, ∃ b ∈ s, a < b ∧ f a b = z}

private def j : k := ⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
private def t (n : ℕ) : k := (n : k) + 1 + 1
private def p (n : ℕ) : k := t n + j * t n ^ 2
private def d (n : ℕ) : k := t n - j * t n ^ 2
private def w (q : ℂ) (n : ℕ) : ℂ :=
  (1 - (d n : ℂ) * q) / (q - (p n : ℂ))

private lemma pre (n : ℕ) : (p n : ℂ).re = (n : ℝ) + 2 := by
  simp [p, j, t, pow_two, Complex.mul_re, Complex.mul_im]
  ring

private lemma dre (n : ℕ) : (d n : ℂ).re = (n : ℝ) + 2 := by
  simp [d, j, t, pow_two, Complex.mul_re, Complex.mul_im]
  ring

private lemma pinj : Function.Injective p := by
  intro a b e
  have H := congrArg (fun z : k => (z : ℂ).re) e
  simpa [pre] using H

private lemma dinj : Function.Injective d := by
  intro a b e
  have H := congrArg (fun z : k => (z : ℂ).re) e
  simpa [dre] using H

private lemma pbig (n : ℕ) : 1 < ‖(p n : ℂ)‖ := by
  have H := (le_abs_self _).trans (Complex.abs_re_le_norm (p n))
  rw [pre] at H
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma denom {q : ℂ} (hu : ‖q‖ = 1) (n : ℕ) : q - (p n : ℂ) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  rw [e] at hu
  exact (pbig n).ne hu.symm

private lemma conjugate (n : ℕ) : conj (p n : ℂ) = (d n : ℂ) := by
  simp [p, j, d, t, sub_eq_add_neg]

private lemma wunit {q : ℂ} (hu : ‖q‖ = 1) (n : ℕ) : ‖w q n‖ = 1 := by
  have eq : q * conj q = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  have num : 1 - (d n : ℂ) * q = q * conj (q - (p n : ℂ)) := by
    rw [map_sub, conjugate, mul_sub, eq, mul_comm q]
  rw [w, num, norm_div, norm_mul, Complex.norm_conj, hu, one_mul,
    div_self (norm_ne_zero_iff.mpr (denom hu n))]

private lemma wmem (E : Subfield ℂ) (hI : Complex.I ∈ E) {q : ℂ} (hq : q ∈ E)
    (n : ℕ) : w q n ∈ E := by
  have ht : (t n : ℂ) ∈ E := by
    simp only [t, IntermediateField.coe_add, IntermediateField.coe_one]
    apply E.add_mem _ E.one_mem
    apply E.add_mem _ E.one_mem
    induction n with
    | zero => simp
    | succ n ih => simpa [Nat.cast_succ] using E.add_mem ih E.one_mem
  have hj : (j : ℂ) ∈ E := hI
  have hp : (p n : ℂ) ∈ E := E.add_mem ht (E.mul_mem hj (E.pow_mem ht _))
  have hd : (d n : ℂ) ∈ E := E.sub_mem ht (E.mul_mem hj (E.pow_mem ht _))
  exact E.div_mem (E.sub_mem E.one_mem (E.mul_mem hd hq)) (E.sub_mem hq hp)

/-- Subtract two pair equations. -/
private lemma affine {s : Set ℕ} (hs : s.Infinite) (F G : ℕ → k)
    (h : ∀ a ∈ s, ∀ b ∈ s, F a - F b = G a * d b - G b * d a) :
    ∃ A B D : k, ∀ a ∈ s, G a = A + B * d a ∧ F a = D - A * d a := by
  obtain ⟨b, hb⟩ := hs.nonempty
  obtain ⟨c, hc, hcb⟩ := hs.exists_gt b
  have hne := sub_ne_zero.mpr (dinj.ne hcb.ne)
  let A := (F c - F b) / (d b - d c)
  let B := (G b - G c) / (d b - d c)
  have hg (a : ℕ) (ha : a ∈ s) : G a = A + B * d a := by
    dsimp only [A, B]
    field_simp
    linear_combination h a ha c hc - h a ha b hb
  refine ⟨A, B, F b + A * d b, fun a ha => ⟨hg a ha, ?_⟩⟩
  have e := h a ha b hb
  rw [hg a ha, hg b hb] at e
  linear_combination e

private lemma vanish {s : Set ℕ} (hs : s.Infinite) {g : ℕ → k}
    (hi : Function.Injective g) (P : k[X]) (he : ∀ a ∈ s, P.eval (g a) = 0) :
    P = 0 := by
  apply eq_zero_of_infinite_isRoot
  apply (hs.image hi.injOn).mono
  rintro _ ⟨a, ha, rfl⟩
  exact he a ha

/-- With infinitely many parameters
the polynomial vanishes identically, so we can read off its coefficients. -/
private lemma independent {s : Set ℕ} (hs : s.Infinite) (A B D u : k)
    (e : ∀ a ∈ s, A + B * d a = p a * (D - A * d a - d a * u)) :
    u = 0 ∧ A = 0 ∧ D = 0 := by
  have hi : Function.Injective t := by
    intro a b h
    simpa [t] using h
  let P : k[X] := C A * X^0 + C (B - D) * X^1 +
    C (A + u - j * (B + D)) * X^2 - C ((A + u) * j^2) * X^4
  have hp : P = 0 := by
    apply vanish hs hi
    intro a ha
    simp only [P, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have h := e a ha
    unfold p d at h
    linear_combination h
  have co (m : ℕ) := congrArg (fun Q : k[X] => Q.coeff m) hp
  have h0 := co 0
  have h1 := co 1
  have h2 := co 2
  have h4 := co 4
  simp only [P, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_zero] at h0 h1 h2 h4
  norm_num at h0 h1 h2 h4
  have hj : j ≠ 0 := fun e => Complex.I_ne_zero (congrArg (fun z : k => (z : ℂ)) e)
  subst A
  simp [hj] at h4
  subst u
  simp [hj] at h2
  refine ⟨rfl, rfl, ?_⟩
  linear_combination (h2 - h1) / 2

private lemma wrel {q : ℂ} (hu : ‖q‖ = 1) (n : ℕ) :
    w q n * (q - (p n : ℂ)) = 1 - (d n : ℂ) * q :=
  div_mul_cancel₀ _ (denom hu n)

private lemma sm (c : k) (z : ℂ) : c • z = (c : ℂ) * z := rfl

/-- Written for q-plane poles. -/
private lemma pair {q : ℂ} (hu : ‖q‖ = 1) (a b : ℕ) :
    (p a - p b) • (w q a * w q b) =
      (w q a + d a • (1 : ℂ)) - (w q b + d b • (1 : ℂ)) -
      (d b • (p a • w q a) - d a • (p b • w q b)) := by
  simp only [sub_smul, sm]
  linear_combination (w q a + (d a : ℂ)) * wrel hu b -
    (w q b + (d b : ℂ)) * wrel hu a

private def pairs (q : ℂ) (a b : ℕ) : ℂ := w q a * w q b

/-- Applied to a linear functional. -/
private lemma annihilate {q : ℂ} (hu : ‖q‖ = 1) {s : Set ℕ} (hs : s.Infinite)
    (f : ℂ →ₗ[k] k) (hf : ∀ a ∈ s, ∀ b ∈ s, a < b → f (pairs q a b) = 0) :
    f 1 = 0 ∧ ∀ a ∈ s, f (w q a) = 0 := by
  let F := fun a => f (w q a) + d a * f 1
  let G := fun a => p a * f (w q a)
  have eq (a : ℕ) (ha : a ∈ s) (b : ℕ) (hb : b ∈ s) :
      F a - F b = G a * d b - G b * d a := by
    have e := congrArg f (pair hu a b)
    simp only [map_smul, map_add, map_sub, smul_eq_mul] at e
    have h : (p a - p b) * f (w q a * w q b) = 0 := by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact mul_eq_zero_of_right _ (hf a ha b hb hab)
      · simp
      · rw [mul_comm (w q a)]
        exact mul_eq_zero_of_right _ (hf b hb a ha hba)
    dsimp only [F, G]
    linear_combination h - e
  obtain ⟨A, B, D, H⟩ := affine hs F G eq
  have iden (a : ℕ) (ha : a ∈ s) :
      A + B * d a = p a * (D - A * d a - d a * f 1) := by
    rw [← (H a ha).1, ← (H a ha).2]
    simp [F, G]
  obtain ⟨u, rfl, rfl⟩ := independent hs A B D (f 1) iden
  exact ⟨u, fun a ha => by simpa [F, u] using (H a ha).2⟩

/-- Recover one and every single
factor of the infinite subpool from its unordered pairs. -/
private lemma recover {q : ℂ} (hu : ‖q‖ = 1) {s : Set ℕ} (hs : s.Infinite) :
    (1 : ℂ) ∈ W (pairs q) s ∧ ∀ a ∈ s, w q a ∈ W (pairs q) s := by
  have H (f : ℂ →ₗ[k] k) (hf : W (pairs q) s ≤ LinearMap.ker f) :=
    annihilate hu hs f (fun a ha b hb hab =>
      hf (Submodule.subset_span ⟨a, ha, b, hb, hab, rfl⟩))
  constructor
  · by_contra hn
    obtain ⟨f, ne, hf⟩ := Submodule.exists_le_ker_of_notMem hn
    exact ne (H f hf).1
  · intro a ha
    by_contra hn
    obtain ⟨f, ne, hf⟩ := Submodule.exists_le_ker_of_notMem hn
    exact ne ((H f hf).2 a ha)

private lemma residue (a : ℕ) : 1 - p a * d a ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have e : (1 : ℂ) = (p a : ℂ) * (d a : ℂ) :=
    congrArg (fun z : k => (z : ℂ)) h
  rw [← conjugate] at e
  have en := congrArg norm e
  rw [norm_one, norm_mul, Complex.norm_conj] at en
  exact (one_lt_mul_of_lt_of_le (pbig a) (pbig a).le).ne en

/-- The polynomial of divided
differences with scalar sequence u in place of the powers x q^h. -/
private def dd (u : ℕ → k) : ℕ → k[X]
  | 0 => 0
  | n + 1 => X * dd u n + C (u n)

/-- Read the constant coefficient
and strip the factor X, recovering each previous divided difference. -/
private lemma strip (u : ℕ → k) (L : ℕ) (e : dd u L = 0) :
    ∀ h ≤ L, dd u h = 0 ∧ (h < L → u h = 0) := by
  induction L with
  | zero =>
    intro h hh
    obtain rfl := Nat.eq_zero_of_le_zero hh
    exact ⟨e, by simp⟩
  | succ L ih =>
    have c := congrArg (eval (0 : k)) e
    simp [dd] at c
    have prev : dd u L = 0 := by
      rw [dd, c, map_zero, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left X_ne_zero
    intro h hh
    rcases Nat.eq_or_lt_of_le hh with rfl | lt
    · exact ⟨e, by simp⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | lt'
    · exact ⟨prev, fun _ => c⟩
    exact ⟨(ih prev h lt'.le).1, fun _ => (ih prev h lt'.le).2 lt'⟩

/-- The function
w + d is the resolvent times its nonzero residue 1 - p*d. Recursing on
the power avoids dividing the functional values by that residue. -/
private lemma evaluate {q : ℂ} (hu : ‖q‖ = 1) (x : ℂ) (a : ℕ) (f : ℂ →ₗ[k] k)
    (hx : f x = 0) (hw : f (x * w q a) = 0) (n : ℕ) :
    f ((x * q^n) * w q a) + d a * f (x * q^n) =
      (1 - p a * d a) * (dd (fun m => f (x * q^m)) n).eval (p a) := by
  induction n with
  | zero => simp [hx, hw, dd]
  | succ n ih =>
    have step (z : ℂ) :
        z * q * w q a + d a • (z * q) = p a • (z * w q a) + z := by
      simp only [sm]
      linear_combination z * wrel hu a
    have e := congrArg f (step (x * q^n))
    simp only [map_add, map_smul, smul_eq_mul] at e
    rw [pow_succ, ← mul_assoc x, dd, eval_add, eval_mul, eval_X, eval_C]
    linear_combination e + p a * ih

/-- Separate a putative point
outside V, then interpolate the resulting scalar divided differences. -/
private lemma propagate {q : ℂ} (hu : ‖q‖ = 1) {s : Set ℕ} (hs : s.Infinite)
    (x : ℂ) (V : Submodule k ℂ) (L h : ℕ) (hle : h ≤ L)
    (H₀ : ∀ z ∈ W (pairs q) s, x * z ∈ V)
    (H₁ : ∀ z ∈ W (pairs q) s, x * q^L * z ∈ V) :
    ∀ z ∈ W (pairs q) s, x * q^h * z ∈ V := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact H₁
  intro z hz
  by_contra hn
  obtain ⟨f, ne, hf⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨one, single⟩ := recover hu hs
  have hx : f x = 0 := hf (by simpa using H₀ 1 one)
  have hxL : f (x * q^L) = 0 := hf (by simpa using H₁ 1 one)
  let u := fun m : ℕ => f (x * q^m)
  have ev (a : ℕ) (ha : a ∈ s) := evaluate hu x a f hx (hf (H₀ _ (single a ha)))
  have ddL : dd u L = 0 := by
    apply vanish hs pinj
    intro a ha
    have e := ev a ha L
    have hL : f (x * q^L * w q a) = 0 := hf (H₁ _ (single a ha))
    rw [hL, hxL, mul_zero, add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (residue a)
  obtain ⟨ddh, uh⟩ := strip u L ddL h hle
  have hxH : f (x * q^h) = 0 := uh hlt
  have hsingle (a : ℕ) (ha : a ∈ s) : f (x * q^h * w q a) = 0 := by
    have e := ev a ha h
    change _ = (1 - p a * d a) * (dd u h).eval (p a) at e
    simpa [hxH, ddh] using e
  apply ne
  let g : ℂ →ₗ[k] k := f.comp (LinearMap.mulLeft k (x * q^h))
  change g z = 0
  suffices W (pairs q) s ≤ LinearMap.ker g from this hz
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, b, hb, hab, rfl⟩
  have e := congrArg g (pair hu a b)
  have g0 : g 1 = 0 := by simpa [g] using hxH
  have ga : g (w q a) = 0 := hsingle a ha
  have gb : g (w q b) = 0 := hsingle b hb
  simp only [map_smul, map_add, map_sub, smul_eq_mul, g0, ga, gb, mul_zero,
    add_zero, sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (pinj.ne hab.ne))

/-- Infinite subpool
version. The q-plane formula also works when q = 1. Each test lies in E
using only I ∈ E and q ∈ E, so no closure assumption on E is needed. -/
theorem tests (E : Subfield ℂ) (hI : Complex.I ∈ E)
    (q : ℂ) (hq : q ∈ E) (hu : ‖q‖ = 1) :
    ∃ f : ℕ → ℕ → ℂ, (∀ a b, f a b ∈ E ∧ ‖f a b‖ = 1) ∧
      ∀ s : Set ℕ, s.Infinite →
        (1 : ℂ) ∈ W f s ∧
        ∀ (x : ℂ) (V : Submodule k ℂ) (L h : ℕ), h ≤ L →
          (∀ w ∈ W f s, x * w ∈ V) →
          (∀ w ∈ W f s, (x * q ^ L) * w ∈ V) →
          ∀ w ∈ W f s, (x * q ^ h) * w ∈ V := by
  refine ⟨pairs q, ?_, fun s hs => ⟨(recover hu hs).1, propagate hu hs⟩⟩
  intro a b
  exact ⟨E.mul_mem (wmem E hI hq a) (wmem E hI hq b),
    by rw [pairs, norm_mul, wunit hu, wunit hu, one_mul]⟩

#print axioms recover
#print axioms propagate
#print axioms tests

end Interp
end
