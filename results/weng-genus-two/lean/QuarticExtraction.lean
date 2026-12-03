module

public import GeometricStatement
import Mathlib.Tactic

/-!
# Extracting the first two Weng–Zagier coefficients

The regularized finite sum determines the low coefficients at zero.
The published functional equation and pole value recover the rest.
The shape and pole evaluation are from Weng and Zagier,
doi:10.1073/pnas.1912501117, especially §7.
-/

@[expose] public noncomputable section

namespace WengGenusTwo.Geometry

open Polynomial
open scoped BigOperators

private abbrev liftPoly : Polynomial ℚ →+* RatFunc ℚ := algebraMap _ _

/-- The constant and linear coefficients at zero, computed with a
polynomial denominator whose constant coefficient is nonzero. -/
private def HasJet (f : RatFunc ℚ) (a b : ℚ) : Prop :=
  ∃ p d : Polynomial ℚ, d.coeff 0 ≠ 0 ∧ f = liftPoly p / liftPoly d ∧
    p.coeff 0 = a * d.coeff 0 ∧ p.coeff 1 = a * d.coeff 1 + b * d.coeff 0

private theorem jet_poly (p : Polynomial ℚ) : HasJet (liftPoly p) (p.coeff 0) (p.coeff 1) := by
  exact ⟨p, 1, by simp, by simp, by simp, by rw [Polynomial.coeff_one]; norm_num⟩

private theorem jet_const (a : ℚ) : HasJet (RatFunc.C a) a 0 := by
  simpa using jet_poly (Polynomial.C a)

private theorem jet_var : HasJet (RatFunc.X : RatFunc ℚ) 0 1 := by
  simpa using jet_poly (Polynomial.X : Polynomial ℚ)

private theorem jet_poly_coeff {p : Polynomial ℚ} {a b : ℚ} (h : HasJet (liftPoly p) a b) :
    p.coeff 0 = a ∧ p.coeff 1 = b := by
  obtain ⟨r, d, hd, hp, h0, h1⟩ := h
  have hd' : liftPoly d ≠ 0 := RatFunc.algebraMap_ne_zero (fun he => hd (by simp [he]))
  have he : p * d = r := RatFunc.algebraMap_injective ℚ (by
    simpa only [map_mul] using (eq_div_iff hd').mp hp)
  rw [← he, Polynomial.mul_coeff_zero] at h0
  have hpa : p.coeff 0 = a := mul_right_cancel₀ hd h0
  rw [← he, Polynomial.mul_coeff_one, hpa] at h1
  exact ⟨hpa, mul_right_cancel₀ hd (add_left_cancel h1)⟩

private theorem jet_ne_zero {f : RatFunc ℚ} {a b : ℚ} (h : HasJet f a b) (ha : a ≠ 0) :
    f ≠ 0 := by
  intro hf
  apply ha
  apply Eq.symm
  have hh : HasJet (liftPoly (0 : Polynomial ℚ)) a b := by simpa [hf] using h
  simpa using (jet_poly_coeff hh).1

private theorem jet_add {f g : RatFunc ℚ} {a b c e : ℚ} (hf : HasJet f a b)
    (hg : HasJet g c e) : HasJet (f + g) (a + c) (b + e) := by
  obtain ⟨p, q, hq, rfl, hp0, hp1⟩ := hf
  obtain ⟨r, s, hs, rfl, hr0, hr1⟩ := hg
  have hq' : liftPoly q ≠ 0 := RatFunc.algebraMap_ne_zero (fun he => hq (by simp [he]))
  have hs' : liftPoly s ≠ 0 := RatFunc.algebraMap_ne_zero (fun he => hs (by simp [he]))
  refine ⟨p * s + r * q, q * s, ?_, ?_, ?_, ?_⟩
  · simpa [Polynomial.mul_coeff_zero] using mul_ne_zero hq hs
  · simp only [map_add, map_mul, div_add_div _ _ hq' hs', mul_comm (liftPoly q) (liftPoly r)]
  · simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, hp0, hr0]
    ring
  · simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one,
      hp0, hp1, hr0, hr1]
    ring

private theorem jet_neg {f : RatFunc ℚ} {a b : ℚ} (hf : HasJet f a b) : HasJet (-f) (-a) (-b) := by
  obtain ⟨p, q, hq, rfl, hp0, hp1⟩ := hf
  refine ⟨-p, q, hq, by simp [neg_div], ?_, ?_⟩
  · simp [hp0]
  · simp [hp1]; ring

private theorem jet_sub {f g : RatFunc ℚ} {a b c e : ℚ} (hf : HasJet f a b)
    (hg : HasJet g c e) : HasJet (f - g) (a - c) (b - e) := by
  simpa [sub_eq_add_neg] using jet_add hf (jet_neg hg)

private theorem jet_mul {f g : RatFunc ℚ} {a b c e : ℚ} (hf : HasJet f a b)
    (hg : HasJet g c e) : HasJet (f * g) (a * c) (a * e + b * c) := by
  obtain ⟨p, q, hq, rfl, hp0, hp1⟩ := hf
  obtain ⟨r, s, hs, rfl, hr0, hr1⟩ := hg
  refine ⟨p * r, q * s, ?_, ?_, ?_, ?_⟩
  · simpa [Polynomial.mul_coeff_zero] using mul_ne_zero hq hs
  · simp only [map_mul, div_mul_div_comm]
  · simp only [Polynomial.mul_coeff_zero, hp0, hr0]
    ring
  · simp only [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one, hp0, hp1, hr0, hr1]
    ring

private theorem jet_inv {f : RatFunc ℚ} {a b : ℚ} (hf : HasJet f a b) (ha : a ≠ 0) :
    HasJet f⁻¹ a⁻¹ (-b / a ^ 2) := by
  obtain ⟨p, q, hq, rfl, hp0, hp1⟩ := hf
  refine ⟨q, p, hp0 ▸ mul_ne_zero ha hq, by rw [inv_div], ?_, ?_⟩
  · simp [hp0, ha]
  · rw [hp0, hp1]
    field_simp
    ring

private theorem jet_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ) (a b : ι → ℚ)
    (h : ∀ i ∈ s, HasJet (f i) (a i) (b i)) :
    HasJet (∑ i ∈ s, f i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jet_const 0
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact jet_add (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem jet_one : HasJet (1 : RatFunc ℚ) 1 0 := by
  simpa using jet_const 1

private theorem jet_const_mul {f : RatFunc ℚ} {a b : ℚ} (c : ℚ) (h : HasJet f a b) :
    HasJet (RatFunc.C c * f) (c * a) (c * b) := by
  simpa using jet_mul (jet_const c) h

private theorem jet_scale_var (c : ℚ) : HasJet (RatFunc.C c * RatFunc.X) 0 c := by
  simpa using jet_const_mul c jet_var

private theorem jet_one_sub_scaled (c d : ℚ) :
    HasJet (1 - RatFunc.C d * (RatFunc.C c * RatFunc.X)) 1 (-d * c) := by
  simpa [sub_eq_add_neg] using jet_sub jet_one (jet_const_mul d (jet_scale_var c))

private theorem jet_artin (q a b c : ℚ) :
    HasJet (artinZeta q a b (RatFunc.C c * RatFunc.X)) 1 (c * (q + 1 + a)) := by
  let t : RatFunc ℚ := RatFunc.C c * RatFunc.X
  have ht : HasJet t 0 c := jet_scale_var c
  have hp2 : HasJet (t ^ 2) 0 0 := by simpa [pow_succ] using jet_mul ht ht
  have hp3 : HasJet (t ^ 3) 0 0 := by simpa [pow_succ] using jet_mul hp2 ht
  have hp4 : HasJet (t ^ 4) 0 0 := by simpa [pow_succ] using jet_mul hp3 ht
  have h3 : HasJet (RatFunc.C a * RatFunc.C q * t ^ 3) 0 0 := by
    simpa [map_mul] using jet_const_mul (a * q) hp3
  have h4 : HasJet (RatFunc.C q ^ 2 * t ^ 4) 0 0 := by
    rw [← map_pow RatFunc.C]
    simpa only [mul_zero] using jet_const_mul (q ^ 2) hp4
  have hNum : HasJet (numerator (RatFunc.C q) (RatFunc.C a) (RatFunc.C b) t) 1 (a * c) := by
    simpa [numerator] using
      jet_add (jet_add (jet_add (jet_add jet_one (jet_const_mul a ht))
        (jet_const_mul b hp2)) h3) h4
  have hDen : HasJet ((1 - t) * (1 - RatFunc.C q * t)) 1 (-q * c - c) := by
    simpa [t, sub_eq_add_neg, add_comm] using
      jet_mul (jet_sub jet_one ht) (jet_one_sub_scaled c q)
  convert jet_mul hNum (jet_inv hDen one_ne_zero) using 1
  · rw [artinZeta, div_eq_mul_inv]
  · simp
  · simp; ring

private theorem adjacent_append_pair (q : ℚ) :
    ∀ (l : List ℕ) (x y : ℕ),
      adjacentDenominator q (l ++ [x,y]) =
        adjacentDenominator q (l ++ [x]) * (1 - q ^ (x + y))
  | [], x, y => by simp [adjacentDenominator]
  | [w], x, y => by simp [adjacentDenominator]
  | u::v::l, x, y => by
      simp only [List.cons_append, adjacentDenominator]
      simpa only [List.cons_append, mul_assoc, adjacent_append_pair q (v::l) x y] using
        congrArg ((1 - q ^ (u + v)) * ·) (adjacent_append_pair q (v::l) x y)

private theorem adjacent_reverse (q : ℚ) :
    ∀ l : List ℕ, adjacentDenominator q l.reverse = adjacentDenominator q l
  | [] => rfl
  | [_] => rfl
  | x::y::l => by
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      change adjacentDenominator q (l.reverse ++ [y,x]) =
        (1 - q ^ (x + y)) * adjacentDenominator q (y::l)
      rw [adjacent_append_pair, ← List.reverse_cons, adjacent_reverse q (y::l),
        Nat.add_comm y x, mul_comm]

private theorem weight_reverse (q a b : ℚ) (l : List ℕ) :
    weight q a b l.reverse = weight q a b l := by
  simp [weight, List.map_reverse, List.prod_reverse, adjacent_reverse]

private theorem last_reverse (l : List ℕ) : l.reverse.getLastD 0 = l.headD 0 := by
  cases l with
  | nil => rfl
  | cons x l => simp [List.reverse_cons]

private theorem firstWeighted_from_last (q a b : ℚ) (j : ℕ) :
    (∑ K : Composition j, (q ^ K.blocks.getLastD 0 * q) * weight q a b K.blocks) =
      firstWeighted q a b j := by
  let e : Composition j ≃ Composition j :=
    Function.Involutive.toPerm Composition.reverse Composition.reverse_involutive
  unfold firstWeighted
  symm
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro K
  change q ^ (1 + K.blocks.headD 0) * weight q a b K.blocks =
    (q ^ (K.reverse.blocks.getLastD 0) * q) * weight q a b K.reverse.blocks
  rw [Composition.reverse_blocks, last_reverse, weight_reverse, Nat.add_comm 1, pow_succ]

private theorem jet_wz_right (q a b c : ℚ) (j : ℕ) (hj : j ≠ 0) :
    HasJet (wzB q a b j (RatFunc.C c * RatFunc.X)) (mass q a b j)
      (∑ K : Composition j, (q ^ K.blocks.getLastD 0 * c) * weight q a b K.blocks) := by
  rw [wzB, ite_eq_right hj, mass]
  apply jet_sum
  intro K _
  have hj := jet_inv (jet_one_sub_scaled c (q ^ K.blocks.getLastD 0)) one_ne_zero
  simpa [div_eq_mul_inv, mul_comm] using jet_const_mul (weight q a b K.blocks) hj

private theorem jet_wz_left (q a b c : ℚ) (hq : q ≠ 0) (hc : c ≠ 0)
    (j : ℕ) (hj : j ≠ 0) :
    HasJet (wzB q a b j (RatFunc.C c * RatFunc.X)⁻¹) 0 (-c * lastWeighted q a b j) := by
  let t : RatFunc ℚ := RatFunc.C c * RatFunc.X
  have ht : HasJet t 0 c := jet_scale_var c
  have ht' : t ≠ 0 := mul_ne_zero (jet_ne_zero (jet_const c) hc) RatFunc.X_ne_zero
  rw [wzB, ite_eq_right hj, lastWeighted, Finset.mul_sum]
  suffices h : ∀ K : Composition j, HasJet
      (RatFunc.C (weight q a b K.blocks) /
        (1 - RatFunc.C (q ^ K.blocks.getLastD 0) * t⁻¹)) 0
      (-c * ((q ^ K.blocks.getLastD 0)⁻¹ * weight q a b K.blocks)) by
    simpa [t] using jet_sum Finset.univ _ _ _ (fun K _ => h K)
  intro K
  let d := q ^ K.blocks.getLastD 0
  let w := weight q a b K.blocks
  change HasJet (RatFunc.C w / (1 - RatFunc.C d * t⁻¹)) 0 (-c * (d⁻¹ * w))
  have hd : d ≠ 0 := pow_ne_zero _ hq
  have htd : HasJet (t - RatFunc.C d) (-d) c := by
    simpa using jet_sub ht (jet_const d)
  have he : 1 - RatFunc.C d * t⁻¹ = (t - RatFunc.C d) / t := by
    rw [sub_div, div_self ht', div_eq_mul_inv]
  rw [he, div_div_eq_mul_div, div_eq_mul_inv]
  convert jet_mul (jet_const_mul w ht) (jet_inv htd (neg_ne_zero.mpr hd)) using 1
  · simp
  · simp; ring

/-- The regularized Weng–Zagier summand after cancelling its factor of T. -/
private def wzTerm (q a b : ℚ) (m k : ℕ) : RatFunc ℚ :=
  let t := RatFunc.C (q ^ k) * RatFunc.X
  RatFunc.C ((q ^ k)⁻¹) *
    (wzB q a b k t⁻¹ * artinZeta q a b t *
      wzB q a b (m - k) (RatFunc.C (q ^ (k + 1)) * RatFunc.X))

private theorem wengZeta_regular {F : FieldOrder} (X : Curve F) (n : ℕ) (hn : n ≠ 1)
    (hq : (F.q : ℚ) ≠ 0) :
    wengZeta X n =
      RatFunc.C ((F.q : ℚ) ^ (n * (n - 1) / 2)) *
        ∑ k ∈ Finset.Icc 0 (n - 1), wzTerm (F.q : ℚ) X.artinA X.artinB (n - 1) k := by
  rw [wengZeta, ite_eq_right hn, mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hqk : RatFunc.C ((F.q : ℚ) ^ k) ≠ 0 := jet_ne_zero (jet_const _) (pow_ne_zero _ hq)
  have ht : RatFunc.C ((F.q : ℚ) ^ k) * RatFunc.X ≠ 0 :=
    mul_ne_zero hqk RatFunc.X_ne_zero
  simp only [wzTerm, map_inv₀]
  field_simp [RatFunc.X_ne_zero]

private theorem jet_wzTerm_zero (q a b : ℚ) (m : ℕ) (hm : 0 < m) :
    HasJet (wzTerm q a b m 0) (mass q a b m)
      ((q + 1 + a) * mass q a b m + firstWeighted q a b m) := by
  have hzl := jet_artin q a b 1
  have hzr := jet_wz_right q a b q m hm.ne'
  rw [firstWeighted_from_last] at hzr
  convert jet_mul hzl hzr using 1
  · simp [wzTerm, wzB]
  · simp
  · ring

private theorem jet_wzTerm_middle (q a b : ℚ) (hq : q ≠ 0) (m k : ℕ)
    (hk : 0 < k) (hkm : k < m) :
    HasJet (wzTerm q a b m k) 0 (-(lastWeighted q a b k * mass q a b (m - k))) := by
  have hl := jet_wz_left q a b (q ^ k) hq (pow_ne_zero _ hq) k hk.ne'
  have hz := jet_artin q a b (q ^ k)
  have hr := jet_wz_right q a b (q ^ (k + 1)) (m - k) (by omega)
  convert jet_const_mul ((q ^ k)⁻¹) (jet_mul (jet_mul hl hz) hr) using 1
  · rfl
  · simp
  · simp only [zero_mul, zero_add, mul_one]
    field_simp

private theorem jet_wzTerm_end (q a b : ℚ) (hq : q ≠ 0) (m : ℕ) (hm : 0 < m) :
    HasJet (wzTerm q a b m m) 0 (-lastWeighted q a b m) := by
  have hl := jet_wz_left q a b (q ^ m) hq (pow_ne_zero _ hq) m hm.ne'
  have hz := jet_artin q a b (q ^ m)
  have hzero (t : RatFunc ℚ) : wzB q a b 0 t = 1 := by simp [wzB]
  simp only [wzTerm, Nat.sub_self, hzero, mul_one]
  convert jet_const_mul ((q ^ m)⁻¹) (jet_mul hl hz) using 1
  · simp
  · simp only [zero_mul, zero_add, mul_one]
    field_simp

private theorem jet_wzSum (q a b : ℚ) (hq : q ≠ 0) (m : ℕ) (hm : 0 < m) :
    HasJet (∑ k ∈ Finset.Icc 0 m, wzTerm q a b m k) (mass q a b m)
      ((q + 1 + a) * mass q a b m + firstWeighted q a b m - lastWeighted q a b m -
        ∑ k ∈ Finset.Ico 1 m, lastWeighted q a b k * mass q a b (m - k)) := by
  have hset : Finset.Icc 0 m = insert 0 (insert m (Finset.Ico 1 m)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0 : 0 ∉ insert m (Finset.Ico 1 m) := by
    simp [hm.ne, Finset.mem_Ico]
  have hm' : m ∉ Finset.Ico 1 m := by simp [Finset.mem_Ico]
  have hmid := jet_sum (Finset.Ico 1 m) (wzTerm q a b m) (fun _ => 0)
    (fun k => -(lastWeighted q a b k * mass q a b (m - k))) (by
      intro k hk
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
      exact jet_wzTerm_middle q a b hq m k h₁ h₂)
  rw [hset, Finset.sum_insert h0, Finset.sum_insert hm']
  convert jet_add (jet_wzTerm_zero q a b m hm) (jet_add (jet_wzTerm_end q a b hq m hm) hmid) using 1
  · simp
  · simp [Finset.sum_neg_distrib]
    ring

private theorem jet_clearedWeng {F : FieldOrder} (X : Curve F) (n : ℕ)
    (hn : 2 ≤ n) (hq : (F.q : ℚ) ≠ 0) :
    let q : ℚ := F.q
    let a := X.artinA
    let b := X.artinB
    let m := n - 1
    let s := q ^ (n * (n - 1) / 2)
    let Q := q ^ n
    HasJet (clearedWeng X n) (s * mass q a b m)
      (s * ((q + 1 + a) * mass q a b m + firstWeighted q a b m - lastWeighted q a b m -
          ∑ k ∈ Finset.Ico 1 m, lastWeighted q a b k * mass q a b (m - k)) -
        (1 + Q) * (s * mass q a b m)) := by
  dsimp only
  rw [clearedWeng, wengZeta_regular X n (by omega) hq]
  have hL : HasJet (1 - RatFunc.X : RatFunc ℚ) 1 (-1) := by
    simpa using jet_sub jet_one jet_var
  have hR : HasJet (1 - RatFunc.C ((F.q : ℚ) ^ n) * RatFunc.X) 1 (-(F.q : ℚ) ^ n) := by
    simpa using jet_sub jet_one (jet_scale_var ((F.q : ℚ) ^ n))
  convert jet_mul (jet_mul hL hR) (jet_const_mul ((F.q : ℚ) ^ (n * (n - 1) / 2))
    (jet_wzSum (F.q : ℚ) X.artinA X.artinB hq (n - 1) (by omega))) using 1
  · simp
  · ring

/-- Published geometric rationality, functional equation and pole value,
specialized to the Weng–Zagier rational function. -/
def PublishedWengShape : Prop :=
  ∀ (F : FieldOrder) (X : Curve F), GenusTwo X → ∀ n : ℕ, 2 ≤ n →
    let q : ℚ := F.q
    let Q := q ^ n
    let s := q ^ (n * (n - 1) / 2)
    ∃ p : Polynomial ℚ, algebraMap (Polynomial ℚ) (RatFunc ℚ) p = clearedWeng X n ∧ p.natDegree ≤ 4 ∧
      0 < p.coeff 0 ∧ p.coeff 3 = Q * p.coeff 1 ∧
      p.coeff 4 = Q ^ 2 * p.coeff 0 ∧
      p.eval Q⁻¹ = (1 - Q⁻¹) * Q⁻¹ * s * mass q X.artinA X.artinB n

private theorem lift_quartic (Q a b : ℚ) :
    liftPoly (quartic Q a b) = numerator (RatFunc.C Q) (RatFunc.C a) (RatFunc.C b) RatFunc.X := by
  simp only [quartic, ← Polynomial.C_mul_X_pow_eq_monomial, map_add, map_mul, map_pow, map_one,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, numerator, pow_one]
  ring

private theorem rank_one_extraction {F : FieldOrder} (X : Curve F) :
    let q : ℚ := F.q
    let c := rankCoefficients q X.artinA X.artinB 1
    let alpha := alphaZero q X.artinA X.artinB 1
    0 < alpha ∧ clearedWeng X 1 = liftPoly (Polynomial.C alpha * quartic (q ^ 1) c.1 c.2) := by
  dsimp [rankCoefficients, alphaZero]
  constructor
  · norm_num
  · simp only [clearedWeng, wengZeta, pow_one, Polynomial.C_1, one_mul, lift_quartic]
    unfold artinZeta
    have hL : HasJet (1 - RatFunc.X : RatFunc ℚ) 1 (-1) := by
      simpa using jet_sub jet_one jet_var
    have hR : HasJet (1 - RatFunc.C (F.q : ℚ) * RatFunc.X) 1 (-(F.q : ℚ)) := by
      simpa using jet_sub jet_one (jet_scale_var (F.q : ℚ))
    exact mul_div_cancel₀ _ (mul_ne_zero (jet_ne_zero hL one_ne_zero) (jet_ne_zero hR one_ne_zero))

private theorem quartic_eval_formula (p : Polynomial ℚ) (hp : p.natDegree ≤ 4) (x : ℚ) :
    p.eval x =
      p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 + p.coeff 4 * x ^ 4 := by
  rw [Polynomial.eval_eq_sum_range' (n := 5) (by omega)]
  norm_num [Finset.sum_range_succ]

private theorem quartic_recover (p : Polynomial ℚ) {Q a b alpha : ℚ}
    (hp : p.natDegree ≤ 4) (h0 : p.coeff 0 = alpha) (h1 : p.coeff 1 = alpha * a)
    (h2 : p.coeff 2 = alpha * b) (h3 : p.coeff 3 = Q * p.coeff 1)
    (h4 : p.coeff 4 = Q ^ 2 * p.coeff 0) :
    p = Polynomial.C alpha * quartic Q a b := by
  ext i
  simp only [Polynomial.coeff_C_mul]
  by_cases hi : i ≤ 4
  · interval_cases i <;>
      norm_num [quartic, Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_one,
        h0, h1, h2, h3, h4] <;> ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hne (j : ℕ) (hj : j ≤ 4) : j ≠ i := by omega
    have hi0 : i ≠ 0 := by omega
    simp [quartic, Polynomial.coeff_one, Polynomial.coeff_monomial, hi0,
      hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide)]

/-- The published quartic shape and pole value plus the Weng–Zagier
finite sum determine the entire normalized polynomial. -/
theorem quarticExtraction_of_published_shape (hshape : PublishedWengShape) :
    QuarticExtraction := by
  intro F X hX n hn
  by_cases hn1 : n = 1
  · subst n
    exact rank_one_extraction X
  have hn2 : 2 ≤ n := by omega
  let q : ℚ := F.q
  let a := X.artinA
  let b := X.artinB
  let m := n - 1
  let Q := q ^ n
  let s := q ^ (n * (n - 1) / 2)
  let M := mass q a b m
  let N := mass q a b n
  let E := firstWeighted q a b m - lastWeighted q a b m -
    ∑ k ∈ Finset.Ico 1 m, lastWeighted q a b k * mass q a b (m - k)
  let A := q + 1 + a + E / M
  let B := N / M
  change 0 < alphaZero q a b n ∧ clearedWeng X n =
    liftPoly (Polynomial.C (alphaZero q a b n) *
      quartic Q (rankCoefficients q a b n).1 (rankCoefficients q a b n).2)
  simp only [alphaZero, rankCoefficients, ite_eq_right hn1]
  change 0 < s * M ∧ clearedWeng X n =
    liftPoly (Polynomial.C (s * M) * quartic Q (A - Q - 1) ((Q - 1) * B + 2 * Q - (Q + 1) * A))
  obtain ⟨p, hmap, hdeg, hpos, h3, h4, hval⟩ := hshape F X hX n hn2
  change p.coeff 3 = Q * p.coeff 1 at h3
  change p.coeff 4 = Q ^ 2 * p.coeff 0 at h4
  change p.eval Q⁻¹ = (1 - Q⁻¹) * Q⁻¹ * s * N at hval
  have hq : q ≠ 0 := by
    change (↑(F.p ^ F.exponent : ℕ) : ℚ) ≠ 0
    exact_mod_cast pow_ne_zero F.exponent F.prime.ne_zero
  have hQ : Q ≠ 0 := pow_ne_zero _ hq
  have hj := jet_clearedWeng X n hn2 hq
  rw [← hmap] at hj
  obtain ⟨h0, h1⟩ := jet_poly_coeff hj
  change p.coeff 0 = s * M at h0
  rw [h0] at hpos
  have hM : M ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hlin : p.coeff 1 = s * M * (A - Q - 1) := by
    change p.coeff 1 = s * ((q + 1 + a) * M + firstWeighted q a b m -
      lastWeighted q a b m - ∑ k ∈ Finset.Ico 1 m, lastWeighted q a b k * mass q a b (m - k)) -
      (1 + Q) * (s * M) at h1
    rw [h1]
    dsimp [A, E]
    field_simp
    ring
  have heval : p.eval 1 = Q ^ 2 * p.eval Q⁻¹ := by
    rw [quartic_eval_formula p hdeg 1, quartic_eval_formula p hdeg Q⁻¹, h3, h4]
    field_simp
    ring
  have hval1 : p.eval 1 = (Q - 1) * s * N := by
    rw [heval, hval]
    field_simp
  have hmid : p.coeff 2 = s * M * ((Q - 1) * B + 2 * Q - (Q + 1) * A) := by
    rw [quartic_eval_formula p hdeg 1, h3, h4, h0, hlin] at hval1
    have hB : M * B = N := by dsimp [B]; field_simp
    calc
      p.coeff 2 = (Q - 1) * s * N - (1 + Q ^ 2) * (s * M) - (1 + Q) * (s * M * (A - Q - 1)) := by
        linear_combination hval1
      _ = s * M * ((Q - 1) * B + 2 * Q - (Q + 1) * A) := by rw [← hB]; ring
  exact ⟨hpos, hmap.symm.trans (congrArg liftPoly (quartic_recover p hdeg h0 hlin hmid h3 h4))⟩

/-- The geometric Riemann hypothesis from the published geometric inputs
and the arithmetic modules. The finite check remains an explicit input. -/
theorem genusTwoRH_of_published_inputs (hWeil : HasseWeilForGenusTwo)
    (hPencil : CanonicalPencilForGenusTwo) (hshape : PublishedWengShape)
    (accepted : FiniteArithmetic.checks = true) : WengRiemannHypothesis :=
  genusTwoRH_of_finite_check hWeil hPencil (quarticExtraction_of_published_shape hshape) accepted

#print axioms quarticExtraction_of_published_shape
#print axioms genusTwoRH_of_published_inputs

end WengGenusTwo.Geometry
