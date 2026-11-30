import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite certificate for extracting every parity pattern from character-sum bounds.
The analytic inputs are bounds on raw sums and, for the application, a lower bound
on the admissible cardinality. The number of signs is an arbitrary natural number.
-/

open scoped BigOperators ArithmeticFunction.Moebius

namespace FiniteWalsh

/-- Interpret a parity bit as its sign. -/
def paritySign (x : Bool) : ℝ :=
  if x then -1 else 1

@[simp] theorem abs_paritySign (x : Bool) : |paritySign x| = 1 := by
  cases x <;> norm_num [paritySign]

variable {ι β : Type*} {k : ℕ}

/-- The character indexed by a subset of the parity coordinates. -/
def character (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, paritySign (x i)

@[simp] theorem abs_character (S : Finset ι) (x : ι → Bool) :
    |character S x| = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [character]
  | @insert i S hi ih => simpa [character, Finset.prod_insert hi, abs_mul] using ih

/-- Expand one factor at a time, partitioning subsets by the new coordinate. -/
private theorem expand_factors (I : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ I, (1 + f i)) = ∑ S ∈ I.powerset, ∏ i ∈ S, f i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_powerset_insert hi, ih, add_mul, one_mul,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S hS =>
      (Finset.prod_insert (Finset.notMem_of_mem_powerset_of_notMem hS hi)).symm

/-- Pointwise Walsh expansion, in the form with denominators cleared. -/
theorem walsh_indicator (I : Finset ι) (x p : ι → Bool) :
    (2 : ℝ) ^ I.card * (if ∀ i ∈ I, x i = p i then 1 else 0) =
      ∑ S ∈ I.powerset, character S p * character S x := by
  classical
  have factor (i : ι) :
      1 + paritySign (p i) * paritySign (x i) = if x i = p i then 2 else 0 := by
    cases hx : x i <;> cases hp : p i <;> norm_num [paritySign, hx, hp]
  calc
    _ = ∏ i ∈ I, (1 + paritySign (p i) * paritySign (x i)) := by
      by_cases h : ∀ i ∈ I, x i = p i
      · rw [ite_eq_left h, mul_one]
        calc
          (2 : ℝ) ^ I.card = ∏ _i ∈ I, (2 : ℝ) := by simp
          _ = _ := Finset.prod_congr rfl fun i hi => by rw [factor, ite_eq_left (h i hi)]
      · rw [ite_eq_right h, mul_zero]
        push Not at h
        obtain ⟨i, hi, hne⟩ := h
        exact (Finset.prod_eq_zero hi (by rw [factor, ite_eq_right hne])).symm
    _ = ∑ S ∈ I.powerset, ∏ i ∈ S, paritySign (p i) * paritySign (x i) :=
      expand_factors I (fun i => paritySign (p i) * paritySign (x i))
    _ = _ := Finset.sum_congr rfl fun S _ => Finset.prod_mul_distrib

/-- The signed sum over the given finite universe. -/
def signedSum (B : Finset β) (bit : Fin k → β → Bool) (S : Finset (Fin k)) : ℝ :=
  ∑ b ∈ B, character S (fun i => bit i b)

/-- Count the points matching all coordinates of a given pattern. -/
def matchCount (B : Finset β) (bit : Fin k → β → Bool) (p : Fin k → Bool) : ℕ :=
  (B.filter fun b => ∀ i, bit i b = p i).card

/-- All nonempty subsets of the k coordinates. -/
def nonemptySubsets (k : ℕ) : Finset (Finset (Fin k)) :=
  (Finset.univ : Finset (Fin k)).powerset.erase ∅

@[simp] theorem mem_nonemptySubsets (S : Finset (Fin k)) :
    S ∈ nonemptySubsets k ↔ S ≠ ∅ := by
  simp [nonemptySubsets]

theorem card_nonemptySubsets (k : ℕ) :
    ((nonemptySubsets k).card : ℝ) = (2 : ℝ) ^ k - 1 := by
  have h : (nonemptySubsets k).card + 1 = 2 ^ k := by
    unfold nonemptySubsets
    rw [Finset.card_erase_add_one (Finset.empty_mem_powerset _), Finset.card_powerset,
      Finset.card_univ, Fintype.card_fin]
  have hr : ((nonemptySubsets k).card : ℝ) + 1 = (2 : ℝ) ^ k := by exact_mod_cast h
  linarith

/-- Sum the pointwise expansion and separate the empty character. -/
theorem walsh_count (B : Finset β) (bit : Fin k → β → Bool) (p : Fin k → Bool) :
    (2 : ℝ) ^ k * matchCount B bit p =
      (B.card : ℝ) + ∑ S ∈ nonemptySubsets k, character S p * signedSum B bit S := by
  classical
  have count_eq_sum :
      (matchCount B bit p : ℝ) = ∑ b ∈ B, if ∀ i, bit i b = p i then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [matchCount]
  calc
    _ = ∑ b ∈ B, (2 : ℝ) ^ k * (if ∀ i, bit i b = p i then 1 else 0) := by
      rw [count_eq_sum, Finset.mul_sum]
    _ = ∑ b ∈ B, ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          character S p * character S (fun i => bit i b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simpa using walsh_indicator (Finset.univ : Finset (Fin k)) (fun i => bit i b) p
    _ = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, character S p * signedSum B bit S := by
      rw [Finset.sum_comm]
      simp only [signedSum, Finset.mul_sum]
    _ = _ := by
      unfold nonemptySubsets
      rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)]
      simp [character, signedSum, add_comm]

/-- The scaled discrepancy bound directly from the nonempty character estimates. -/
theorem scaled_discrepancy (B : Finset β) (bit : Fin k → β → Bool) (p : Fin k → Bool)
    (Δ : ℝ) (h : ∀ S ≠ ∅, |signedSum B bit S| ≤ Δ) :
    |(2 : ℝ) ^ k * matchCount B bit p - B.card| ≤ ((2 : ℝ) ^ k - 1) * Δ := by
  rw [walsh_count, add_sub_cancel_left]
  calc
    _ ≤ ∑ S ∈ nonemptySubsets k, |character S p * signedSum B bit S| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ nonemptySubsets k, Δ := by
      apply Finset.sum_le_sum
      intro S hS
      simpa only [abs_mul, abs_character, one_mul] using h S (mem_nonemptySubsets S |>.mp hS)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_nonemptySubsets]

/-- The discrepancy of a pattern count from its uniform mean, multiplied by 2^k. -/
theorem discrepancy (B : Finset β) (bit : Fin k → β → Bool) (p : Fin k → Bool)
    (Δ : ℝ) (h : ∀ S ≠ ∅, |signedSum B bit S| ≤ Δ) :
    (2 : ℝ) ^ k * |(matchCount B bit p : ℝ) - B.card / (2 : ℝ) ^ k| ≤
      ((2 : ℝ) ^ k - 1) * Δ := by
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  calc
    _ = |(2 : ℝ) ^ k * ((matchCount B bit p : ℝ) - B.card / (2 : ℝ) ^ k)| := by
      rw [abs_mul, abs_of_pos hp]
    _ = |(2 : ℝ) ^ k * matchCount B bit p - B.card| := by
      rw [mul_sub, mul_div_cancel₀ _ hp.ne']
    _ ≤ _ := scaled_discrepancy B bit p Δ h

/-- Every pattern is attained under the strict Fourier bound. -/
theorem exists_pattern (B : Finset β) (bit : Fin k → β → Bool)
    (Δ : ℝ) (h : ∀ S ≠ ∅, |signedSum B bit S| ≤ Δ)
    (hB : ((2 : ℝ) ^ k - 1) * Δ < B.card) (p : Fin k → Bool) :
    ∃ b ∈ B, ∀ i, bit i b = p i := by
  have hd := scaled_discrepancy B bit p Δ h
  have hpos : matchCount B bit p ≠ 0 := by
    intro hzero
    have hcard : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    simp [hzero, abs_of_nonneg hcard] at hd
    exact (not_lt_of_ge hd) hB
  have hne : (B.filter fun b => ∀ i, bit i b = p i).Nonempty := Finset.card_ne_zero.mp hpos
  obtain ⟨b, hb⟩ := hne
  exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩

/-- The points of a finite integer universe that are prime to the modulus. -/
def admissible (A : Finset ℕ) (q : ℕ) : Finset ℕ :=
  A.filter fun b => b.Coprime q

/-- The raw signed sum on multiples of a divisor, before imposing coprimality. -/
def rawSum (A : Finset ℕ) (bit : Fin k → ℕ → Bool) (S : Finset (Fin k)) (a : ℕ) : ℝ :=
  signedSum (A.filter fun b => a ∣ b) bit S

/-- A truncated divisor majorant, with the trivial bound retained on the tail. -/
noncomputable def divisorBudget (q cutoff : ℕ) (δ X : ℝ) : ℝ :=
  ∑ a ∈ q.divisors, if a ≤ cutoff then δ / a else X / a

/-- The coprimality indicator is the sum of Möbius weights of the common divisors. -/
theorem coprime_indicator {q : ℕ} (hq : q ≠ 0) (b : ℕ) :
    (if b.Coprime q then 1 else 0 : ℝ) =
      ∑ a ∈ q.divisors.filter (fun a => a ∣ b), (μ a : ℝ) := by
  have hgcd : b.gcd q ≠ 0 := fun hz => hq (Nat.gcd_eq_zero_iff.mp hz).2
  have hfilter : q.divisors.filter (fun a => a ∣ b) = (b.gcd q).divisors := by
    ext a
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hq, hgcd, and_comm]
  rw [hfilter]
  have hsum := congrArg (fun f : ArithmeticFunction ℝ => f (b.gcd q))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply, Nat.Coprime] using hsum.symm

/-- Exact Möbius reconstruction on an arbitrary finite set of natural numbers. -/
theorem signedSum_moebius {q : ℕ} (hq : q ≠ 0) (A : Finset ℕ)
    (bit : Fin k → ℕ → Bool) (S : Finset (Fin k)) :
    signedSum (admissible A q) bit S = ∑ a ∈ q.divisors, (μ a : ℝ) * rawSum A bit S a := by
  unfold admissible rawSum signedSum
  rw [Finset.sum_filter]
  calc
    _ = ∑ b ∈ A, (if b.Coprime q then (1 : ℝ) else 0) * character S (fun i => bit i b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    _ = ∑ b ∈ A, ∑ a ∈ q.divisors,
          if a ∣ b then (μ a : ℝ) * character S (fun i => bit i b) else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [coprime_indicator hq b, Finset.sum_mul, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp

/-- Raw estimates on the two divisor ranges give a uniform bound for the sieved sum. -/
theorem signedSum_le_divisorBudget {q : ℕ} (hq : q ≠ 0) (A : Finset ℕ)
    (bit : Fin k → ℕ → Bool) (S : Finset (Fin k)) (cutoff : ℕ) (δ X : ℝ)
    (hsmall : ∀ a ∈ q.divisors, a ≤ cutoff → |rawSum A bit S a| ≤ δ / a)
    (htail : ∀ a ∈ q.divisors, cutoff < a → |rawSum A bit S a| ≤ X / a) :
    |signedSum (admissible A q) bit S| ≤ divisorBudget q cutoff δ X := by
  rw [signedSum_moebius hq]
  calc
    _ ≤ ∑ a ∈ q.divisors, |(μ a : ℝ) * rawSum A bit S a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      have hμ : |(μ a : ℝ)| ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or a with h | h | h <;> norm_num [h]
      calc
        _ ≤ |rawSum A bit S a| := by
          rw [abs_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ (abs_nonneg (rawSum A bit S a))
        _ ≤ _ := by
          by_cases h : a ≤ cutoff
          · simpa only [ite_eq_left h] using hsmall a ha h
          · simpa only [ite_eq_right h] using htail a ha (lt_of_not_ge h)

/-- For a positive interval, the divisor tail follows by counting multiples. -/
theorem rawSum_interval_le {X a : ℕ} (ha : 0 < a)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 X)
    (bit : Fin k → ℕ → Bool) (S : Finset (Fin k)) :
    |rawSum A bit S a| ≤ (X : ℝ) / a := by
  have hcount : (A.filter fun b => a ∣ b).card ≤ X / a := by
    calc
      _ ≤ (Finset.Icc 1 (X / a)).card := by
        refine Finset.card_le_card_of_injOn (fun b => b / a) ?_ ?_
        · intro b hb
          have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          have hb' := Finset.mem_Icc.mp (hA hmem.1)
          apply Finset.mem_coe.mpr
          refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hb'.2⟩
          exact (Nat.le_div_iff_mul_le ha).mpr (by
            simpa only [one_mul] using Nat.le_of_dvd (Nat.succ_le_iff.mp hb'.1) hmem.2)
        · intro b hb c hc heq
          have hab := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          have hac := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
          calc
            b = b / a * a := (Nat.div_mul_cancel hab).symm
            _ = c / a * a := congrArg (· * a) heq
            _ = c := Nat.div_mul_cancel hac
      _ = _ := by simp
  calc
    _ ≤ ∑ b ∈ A.filter (fun b => a ∣ b), |character S (fun i => bit i b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ((A.filter fun b => a ∣ b).card : ℝ) := by simp
    _ ≤ ((X / a : ℕ) : ℝ) := by exact_mod_cast hcount
    _ ≤ _ := by
      have har : (0 : ℝ) < a := by exact_mod_cast ha
      apply (le_div_iff₀ har).mpr
      exact_mod_cast Nat.div_mul_le_self X a

/-- The interval bridge takes estimates only for the small divisors and nonempty subsets. -/
theorem exists_pattern_interval {q X : ℕ} (hq : q ≠ 0) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 X) (bit : Fin k → ℕ → Bool) (cutoff : ℕ) (δ : ℝ)
    (hsmall : ∀ S ≠ ∅, ∀ a ∈ q.divisors, a ≤ cutoff → |rawSum A bit S a| ≤ δ / a)
    (hB : ((2 : ℝ) ^ k - 1) * divisorBudget q cutoff δ X < (admissible A q).card)
    (p : Fin k → Bool) :
    ∃ b ∈ A, b.Coprime q ∧ ∀ i, bit i b = p i := by
  obtain ⟨b, hb, hp⟩ := exists_pattern (admissible A q) bit
    (divisorBudget q cutoff δ X) (fun S hS =>
      signedSum_le_divisorBudget hq A bit S cutoff δ X (hsmall S hS)
        (fun a ha _ => rawSum_interval_le (Nat.pos_of_mem_divisors ha) A hA bit S)) hB p
  have hb' := Finset.mem_filter.mp hb
  exact ⟨b, hb'.1, hb'.2, hp⟩

/--
A saving of W² in each raw majorant, with at most W divisors, leaves a saving
of W after summation. For the tail, the first possible divisor is cutoff + 1.
-/
theorem divisorBudget_le_powerSaving (q cutoff : ℕ) {δ X W : ℝ}
    (hδ : 0 ≤ δ) (hX : 0 ≤ X) (hW : 0 < W)
    (hsmall : δ ≤ X / W ^ 2) (htail : W ^ 2 ≤ (cutoff : ℝ) + 1)
    (hdivisors : (q.divisors.card : ℝ) ≤ W) :
    divisorBudget q cutoff δ X ≤ X / W := by
  unfold divisorBudget
  calc
    _ ≤ ∑ _a ∈ q.divisors, X / W ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases h : a ≤ cutoff
      · rw [ite_eq_left h]
        have h1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.pos_of_mem_divisors ha
        exact (div_le_self hδ h1).trans hsmall
      · rw [ite_eq_right h]
        have ha' : (cutoff : ℝ) + 1 ≤ a := by exact_mod_cast Nat.lt_of_not_ge h
        exact div_le_div_of_nonneg_left hX (by positivity) (htail.trans ha')
    _ = (q.divisors.card : ℝ) * (X / W ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ W * (X / W ^ 2) := mul_le_mul_of_nonneg_right hdivisors (by positivity)
    _ = X / W := by rw [pow_two, ← div_div, mul_div_cancel₀ _ hW.ne']

/-- The modulus grows at least as c^k if it is divisible by a product of k factors ≥ c. -/
theorem modulus_growth_of_factors (I : Finset ι) (factor : ι → ℕ) {q : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hfactor : ∀ i ∈ I, c ≤ (factor i : ℝ))
    (hq : (∏ i ∈ I, factor i) ∣ q) (hqpos : 0 < q) :
    c ^ I.card ≤ (q : ℝ) := by
  calc
    _ = ∏ _i ∈ I, c := by simp
    _ ≤ ∏ i ∈ I, (factor i : ℝ) := Finset.prod_le_prod₀ (fun _ _ => hc) hfactor
    _ ≤ _ := by exact_mod_cast Nat.le_of_dvd hqpos hq

/--
If q ≥ c^k and c^η > 2L, a q^η saving eventually absorbs the 2^k pattern
cost, an L^k loss in the admissible mass, and any fixed constant C.
-/
theorem eventual_powerSaving_dominance {c η L C : ℝ}
    (hc : 0 < c) (hη : 0 ≤ η) (hL : 0 < L) (hC : 0 ≤ C)
    (hbase : 2 * L < c ^ η) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ {q X E M : ℝ},
      c ^ k ≤ q → 0 < X → E ≤ C * X / q ^ η → X / L ^ k ≤ M →
        ((2 : ℝ) ^ k - 1) * E < M := by
  have hd : 0 < 2 * L := by positivity
  have hr : 1 < c ^ η / (2 * L) := (one_lt_div hd).mpr hbase
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt C hr
  refine ⟨K, fun k hk q X E M hq hX hE hM => ?_⟩
  have hrk : C < (c ^ η / (2 * L)) ^ k :=
    hK.trans_le (pow_le_pow_right₀ hr.le hk)
  rw [div_pow, lt_div_iff₀ (pow_pos hd k)] at hrk
  have hqpos : 0 < q := (pow_pos hc k).trans_le hq
  have hpow : (c ^ η) ^ k ≤ q ^ η := by
    rw [← Real.rpow_mul_natCast hc.le, mul_comm, Real.rpow_natCast_mul hc.le]
    exact Real.rpow_le_rpow (by positivity) hq hη
  have hgrowth : C * (2 * L) ^ k < q ^ η := hrk.trans_le hpow
  have hscale : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hbound : (2 : ℝ) ^ k * (C * X / q ^ η) < X / L ^ k := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (Real.rpow_pos_of_pos hqpos _) (pow_pos hL k)]
    rw [mul_pow] at hgrowth
    calc
      _ = (C * (2 : ℝ) ^ k * L ^ k) * X := by ring
      _ < q ^ η * X := mul_lt_mul_of_pos_right (by simpa only [mul_assoc] using hgrowth) hX
      _ = _ := mul_comm _ _
  calc
    _ ≤ ((2 : ℝ) ^ k - 1) * (C * X / q ^ η) := mul_le_mul_of_nonneg_left hE hscale
    _ ≤ (2 : ℝ) ^ k * (C * X / q ^ η) := by
      apply mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
      positivity
    _ < _ := hbound.trans_le hM

/--
Combined finite application once the modulus, cutoff, divisor count and
admissible mass meet the indicated power-saving hypotheses.
-/
theorem eventual_interval_patterns {c η L : ℝ}
    (hc : 0 < c) (hη : 0 ≤ η) (hL : 0 < L) (hbase : 2 * L < c ^ η) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ {q X : ℕ}, q ≠ 0 → 0 < X →
      ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 X →
      ∀ (bit : Fin k → ℕ → Bool) (cutoff : ℕ) (δ : ℝ),
        c ^ k ≤ (q : ℝ) →
        0 ≤ δ →
        δ ≤ (X : ℝ) / ((q : ℝ) ^ η) ^ (2 : ℕ) →
        ((q : ℝ) ^ η) ^ (2 : ℕ) ≤ (cutoff : ℝ) + 1 →
        (q.divisors.card : ℝ) ≤ (q : ℝ) ^ η →
        (X : ℝ) / L ^ k ≤ (admissible A q).card →
        (∀ S ≠ ∅, ∀ a ∈ q.divisors, a ≤ cutoff → |rawSum A bit S a| ≤ δ / a) →
        ∀ p : Fin k → Bool, ∃ b ∈ A, b.Coprime q ∧ ∀ i, bit i b = p i := by
  obtain ⟨K, hK⟩ := eventual_powerSaving_dominance hc hη hL (C := 1) zero_le_one hbase
  refine ⟨K, fun k hk q X hq hX A hA bit cutoff δ hqgrowth hδ hraw hcut hdiv hsize hsmall p => ?_⟩
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hE := divisorBudget_le_powerSaving q cutoff hδ hXpos.le
    (Real.rpow_pos_of_pos hqpos η) hraw hcut hdiv
  have hmargin := hK k hk hqgrowth hXpos (by simpa only [one_mul] using hE) hsize
  exact exists_pattern_interval hq A hA bit cutoff δ hsmall hmargin p

/-- Concrete test input for the corruption control. -/
def controlBit : Fin 1 → ℕ → Bool := fun _ _ => false

theorem control_sieved :
    signedSum (admissible {2} 2) controlBit {0} = 0 := by
  have hn : ¬Nat.Coprime 2 2 := by decide
  simp only [admissible, signedSum, Finset.filter_singleton, ite_eq_right hn, Finset.sum_empty]

theorem control_raw_one : rawSum {2} controlBit {0} 1 = 1 := by
  norm_num [rawSum, signedSum, character, paritySign, controlBit]

theorem control_raw_two : rawSum {2} controlBit {0} 2 = 1 := by
  rw [rawSum, Finset.filter_singleton, ite_eq_left (dvd_rfl : 2 ∣ (2 : ℕ))]
  norm_num [signedSum, character, paritySign, controlBit]

/-- Dropping the divisor 2 of the modulus 2 gives a wrong reconstruction. -/
theorem omitted_divisor_counterexample :
    signedSum (admissible {2} 2) controlBit {0} ≠ (μ 1 : ℝ) * rawSum {2} controlBit {0} 1 := by
  rw [control_sieved, control_raw_one, ArithmeticFunction.moebius_apply_one]
  norm_num

end FiniteWalsh
