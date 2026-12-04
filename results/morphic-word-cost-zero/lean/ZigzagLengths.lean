import QuadraticCore
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.Localization.Integral

namespace MorphicWordCost

open Polynomial

/-- A rational polynomial whose value at `n` sums `p` at the indices below `n`. -/
noncomputable def cumulativePolynomial (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ k ∈ p.support, C (p.coeff k / ((k : ℚ) + 1)) *
    (Polynomial.bernoulli (k + 1) - C (_root_.bernoulli (k + 1)))

theorem cumulativePolynomial_eval (p : Polynomial ℚ) (n : ℕ) :
    (cumulativePolynomial p).eval (n : ℚ) = ∑ j ∈ Finset.range n, p.eval (j : ℚ) := by
  classical
  unfold cumulativePolynomial
  simp only [eval_finsetSum, eval_mul, eval_sub, eval_C]
  calc
    _ = ∑ k ∈ p.support, p.coeff k * ∑ j ∈ Finset.range n, (j : ℚ) ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Polynomial.sum_range_pow_eq_bernoulli_sub n k]
      have hk : (k : ℚ) + 1 ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, mul_comm ((k : ℚ) + 1), ← mul_assoc,
        mul_div_cancel_right₀ _ hk]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => (Polynomial.eval_eq_sum (p := p) (x := (j : ℚ))).symm)

/-- A fixed zigzag expression, indexed from zero. Each repeat uses its child at all
indices from zero through the current index, in the indicated order. -/
inductive ZigzagTerm (A : Type*) where
  | word : A → List A → ZigzagTerm A
  | concat : ZigzagTerm A → ZigzagTerm A → ZigzagTerm A
  | forward : ZigzagTerm A → ZigzagTerm A
  | backward : ZigzagTerm A → ZigzagTerm A

namespace ZigzagTerm

variable {A : Type*}

def eval : ZigzagTerm A → ℕ → List A
  | .word a s, _ => a :: s
  | .concat l r, n => l.eval n ++ r.eval n
  | .forward t, n => (List.range (n + 1)).flatMap t.eval
  | .backward t, n => (List.range (n + 1)).reverse.flatMap t.eval

theorem length_range_flatMap (f : ℕ → List A) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ j ∈ Finset.range n, (f j).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      Finset.sum_range_succ, List.flatMap_singleton]

theorem length_reverse_flatMap {B : Type*} (f : B → List A) (l : List B) :
    (l.reverse.flatMap f).length = (l.flatMap f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [List.reverse_cons, List.flatMap_append, ih, Nat.add_comm]

noncomputable def lengthPolynomial : ZigzagTerm A → Polynomial ℚ
  | .word _ s => C ((s.length + 1 : ℕ) : ℚ)
  | .concat l r => l.lengthPolynomial + r.lengthPolynomial
  | .forward t => (cumulativePolynomial t.lengthPolynomial).taylor 1
  | .backward t => (cumulativePolynomial t.lengthPolynomial).taylor 1

theorem lengthPolynomial_eval (t : ZigzagTerm A) (n : ℕ) :
    t.lengthPolynomial.eval (n : ℚ) = ((t.eval n).length : ℚ) := by
  induction t generalizing n with
  | word a s => simp [lengthPolynomial, eval]
  | concat l r hl hr => simp [lengthPolynomial, eval, hl, hr]
  | forward t ih =>
    have hcast : (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) := by simp
    simp only [lengthPolynomial, eval, Polynomial.taylor_eval, hcast,
      cumulativePolynomial_eval, length_range_flatMap, Nat.cast_sum, ih]
  | backward t ih =>
    have hcast : (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) := by simp
    simp only [lengthPolynomial, eval, Polynomial.taylor_eval, hcast,
      cumulativePolynomial_eval, length_reverse_flatMap, length_range_flatMap,
      Nat.cast_sum, ih]

end ZigzagTerm
/-- Clearing denominators preserves degree. Squaring the clearing factor makes
it positive, as needed for a divisor bound on positive lengths. -/
theorem exists_integralLengthPolynomial (p : Polynomial ℚ) :
    ∃ (scale : ℕ) (Q : Polynomial ℤ), 0 < scale ∧ Q.natDegree = p.natDegree ∧
      ∀ n : ℕ, ((Q.eval (n : ℤ) : ℤ) : ℚ) = (scale : ℚ) * p.eval (n : ℚ) := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  have hbne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hsquare : 0 < b * b := mul_self_pos.mpr hbne
  let scale := (b * b).toNat
  have hscale : (scale : ℤ) = b * b := Int.toNat_of_nonneg hsquare.le
  have hpos : 0 < scale := by omega
  let Q := C b * IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
  have hmap : Q.map (algebraMap ℤ ℚ) = C (scale : ℚ) * p := by
    have hbscale : (scale : ℚ) = (b : ℚ) * (b : ℚ) := by exact_mod_cast hscale
    rw [show Q = C b * _ from rfl, Polynomial.map_mul, Polynomial.map_C, h,
      Algebra.smul_def, Polynomial.algebraMap_apply, ← mul_assoc, ← C_mul]
    simpa using congrArg (fun c : ℚ => C c * p) hbscale.symm
  refine ⟨scale, Q, hpos, ?_, fun n => ?_⟩
  · have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
    rw [← natDegree_map_eq_of_injective hinj Q,
      hmap, natDegree_C_mul (by positivity : (scale : ℚ) ≠ 0)]
  · have he := congrArg (fun f : Polynomial ℚ => f.eval (n : ℚ)) hmap
    simpa using he

/-- Consecutive sibling indices in the evaluation order of a repetition. -/
def siblingIndices (backward : Bool) (i j : ℕ) : List ℕ :=
  let indices := (List.range (j - i)).map (i + ·)
  if backward then indices.reverse else indices

def siblingInterval {A : Type*} (backward : Bool) (sibling : ℕ → List A) (i j : ℕ) :
    List A :=
  (siblingIndices backward i j).flatMap sibling

theorem siblingInterval_length {A : Type*} (backward : Bool) (sibling : ℕ → List A)
    (i j : ℕ) : (siblingInterval backward sibling i j).length =
      ∑ k ∈ Finset.range (j - i), (sibling (i + k)).length := by
  have hf : (((List.range (j - i)).map (i + ·)).flatMap sibling).length =
      ∑ k ∈ Finset.range (j - i), (sibling (i + k)).length := by
    rw [List.flatMap_map, ZigzagTerm.length_range_flatMap]
  cases backward <;> simpa [siblingInterval, siblingIndices, ZigzagTerm.length_reverse_flatMap] using hf

/-- The complete interval count for an evaluated zigzag term whose cumulative
length has degree at least two. -/
theorem ZigzagTerm.hasGrowth_intervals {A : Type*} (t : ZigzagTerm A) [Finite A]
    (hdegree : 2 ≤ (cumulativePolynomial t.lengthPolynomial).natDegree)
    (backward : Bool) (ε : ℝ) (hε : 0 < ε) :
    HasGrowth {w | ∃ i j, i < j ∧ siblingInterval backward t.eval i j = w} ε := by
  obtain ⟨scale, Q, hscale, hdeg, hQ⟩ :=
    exists_integralLengthPolynomial (cumulativePolynomial t.lengthPolynomial)
  refine hasGrowth_siblingIntervals (siblingInterval backward t.eval) Q (hdeg ▸ hdegree) scale hscale ?_ ε hε
  intro i j hij
  have hadd : i + (j - i) = j := by omega
  have hint : ∑ k ∈ Finset.range j, (t.eval k).length =
      (∑ k ∈ Finset.range i, (t.eval k).length) + (siblingInterval backward t.eval i j).length := by
    conv_lhs => rw [← hadd, Finset.sum_range_add]
    rw [siblingInterval_length]
  apply (Int.cast_injective (α := ℚ))
  push_cast
  rw [hQ, hQ, cumulativePolynomial_eval, cumulativePolynomial_eval]
  simp only [lengthPolynomial_eval, ← Nat.cast_sum, hint, Nat.cast_add]
  ring

namespace ZigzagTerm

variable {A : Type*}

theorem length_pos (t : ZigzagTerm A) (n : ℕ) : 0 < (t.eval n).length := by
  induction t generalizing n with
  | word a s => simp [eval]
  | concat l r hl hr => simpa [eval] using Nat.add_pos_left (hl n) (r.eval n).length
  | forward t ih =>
    simp only [eval, length_range_flatMap, Finset.sum_range_succ]
    exact Nat.add_pos_right _ (ih n)
  | backward t ih =>
    simp only [eval, length_reverse_flatMap, length_range_flatMap, Finset.sum_range_succ]
    exact Nat.add_pos_right _ (ih n)

/-- Either a repetition at the top makes the lengths at least the parameter,
or the expression is a fixed word. Nested repetitions have nonempty children. -/
theorem length_ge_or_constant (t : ZigzagTerm A) :
    (∀ n : ℕ, n + 1 ≤ (t.eval n).length) ∨ ∃ w, ∀ n, t.eval n = w := by
  induction t with
  | word a s => exact Or.inr ⟨a :: s, fun _ => rfl⟩
  | concat l r hl hr =>
    rcases hl with hl | ⟨v, hv⟩
    · exact Or.inl fun n => (hl n).trans (by simp [eval])
    rcases hr with hr | ⟨w, hw⟩
    · exact Or.inl fun n => (hr n).trans (by simp [eval])
    · exact Or.inr ⟨v ++ w, fun n => by simp [eval, hv, hw]⟩
  | forward t _ =>
    left
    intro n
    simp only [eval, length_range_flatMap]
    calc
      n + 1 = ∑ _j ∈ Finset.range (n + 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => length_pos t j
  | backward t _ =>
    left
    intro n
    simp only [eval, length_reverse_flatMap, length_range_flatMap]
    calc
      n + 1 = ∑ _j ∈ Finset.range (n + 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => length_pos t j

theorem cumulativeDegree_ge_two_or_constant (t : ZigzagTerm A) :
    2 ≤ (cumulativePolynomial t.lengthPolynomial).natDegree ∨ ∃ w, ∀ n, t.eval n = w := by
  rcases length_ge_or_constant t with hlong | hconst
  · left
    by_contra! hdegree
    set p := cumulativePolynomial t.lengthPolynomial with hp
    have hle : p.natDegree ≤ 1 := by omega
    obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hle
    have hnext (n : ℕ) :
        p.eval ((n + 1 : ℕ) : ℚ) = p.eval (n : ℚ) + ((t.eval n).length : ℚ) := by
      rw [hp, cumulativePolynomial_eval, cumulativePolynomial_eval, Finset.sum_range_succ,
        lengthPolynomial_eval]
    have hcoeff (n : ℕ) : a = ((t.eval n).length : ℚ) := by
      have he := hnext n
      simp only [hab, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_one] at he
      linarith
    have heq : (t.eval (t.eval 0).length).length = (t.eval 0).length := by
      exact_mod_cast (hcoeff (t.eval 0).length).symm.trans (hcoeff 0)
    have hn := hlong (t.eval 0).length
    omega
  · exact Or.inr hconst

private theorem hasGrowth_intervals_of_constant (t : ZigzagTerm A) [Finite A]
    {v : List A} (hv : ∀ n, t.eval n = v) (backward : Bool) (ε : ℝ) (hε : 0 < ε) :
    HasGrowth {w | ∃ i j, i < j ∧ siblingInterval backward t.eval i j = w} ε := by
  classical
  have hfun : t.eval = fun _ => v := funext hv
  have hpos : 0 < v.length := hv 0 ▸ length_pos t 0
  refine ⟨1, by norm_num, fun n hn => ?_⟩
  let Words := {w : Fin n → A //
    List.ofFn w ∈ {w | ∃ i j, i < j ∧ siblingInterval backward t.eval i j = w}}
  let _ : Fintype Words := Fintype.ofFinite _
  have interval_eq (i j : ℕ) :
      siblingInterval backward t.eval i j = (List.replicate (j - i) v).flatten := by
    have hrep (l : List ℕ) : l.flatMap (fun _ => v) = (List.replicate l.length v).flatten := by
      induction l with
      | nil => rfl
      | cons k l ih => simp [ih, List.replicate_succ]
    rw [siblingInterval, hfun, hrep]
    cases backward <;> simp [siblingIndices]
  have hlen (d : ℕ) : (List.replicate d v).flatten.length = d * v.length := by
    induction d with
    | zero => simp
    | succ d ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
  have hcard : Nat.card Words ≤ 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
    intro x y
    obtain ⟨i, j, _, hx⟩ := x.property
    obtain ⟨k, l, _, hy⟩ := y.property
    simp only [interval_eq] at hx hy
    have hxl := congrArg List.length hx
    have hyl := congrArg List.length hy
    simp only [hlen, List.length_ofFn] at hxl hyl
    have hd : j - i = l - k := Nat.eq_of_mul_eq_mul_right hpos (hxl.trans hyl.symm)
    apply Subtype.ext
    apply List.ofFn_injective
    rw [← hx, ← hy, hd]
  change (Nat.card Words : ℝ) ≤ 1 * (n : ℝ) ^ ε
  have hc : (Nat.card Words : ℝ) ≤ 1 := by exact_mod_cast hcard
  rw [one_mul]
  calc
    _ ≤ (1 : ℝ) := hc
    _ ≤ _ := Real.one_le_rpow (by exact_mod_cast hn) hε.le

/-- The interval count in either evaluation order, including static terms. -/
theorem hasGrowth_allIntervals (t : ZigzagTerm A) [Finite A] (backward : Bool) (ε : ℝ) (hε : 0 < ε) :
    HasGrowth {w | ∃ i j, i < j ∧ siblingInterval backward t.eval i j = w} ε :=
  (cumulativeDegree_ge_two_or_constant t).elim
    (fun hd => t.hasGrowth_intervals hd backward ε hε)
    (fun ⟨_, hw⟩ => t.hasGrowth_intervals_of_constant hw backward ε hε)

end ZigzagTerm
end MorphicWordCost
