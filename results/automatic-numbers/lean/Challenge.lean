import Bridge

/-!
# Statements

Every definition used in the statements is written out in this file or belongs to Mathlib.
`Real.ofDigits d` is Mathlib's `∑ t, d t / b ^ (t + 1)` for `d : ℕ → Fin b`, and `Nat.digits k n`
is the list of base-`k` digits of `n`, least significant first.
-/

namespace Challenge

/-- The `k`-kernel of `u`: all sequences `m ↦ u (k ^ e * m + r)` with `r < k ^ e`. -/
def kernel (k : ℕ) {α : Type} (u : ℕ → α) : Set (ℕ → α) :=
  {v | ∃ e r, r < k ^ e ∧ v = fun m => u (k ^ e * m + r)}

/-- A sequence over a finite alphabet is `k`-automatic when its `k`-kernel is finite. -/
def IsAutomatic (k : ℕ) {α : Type} (u : ℕ → α) : Prop := (kernel k u).Finite

/-- `a` is a coding of a tuple of automatic sequences in distinct prime bases:
`a n = φ (u₁ n, …, u_r n)` with `u i` an `ℓ i`-automatic sequence over a finite alphabet. -/
def IsPrimeCoding {α : Type} (a : ℕ → α) : Prop :=
  ∃ (r : ℕ) (ℓ : Fin r → ℕ) (Δ : Fin r → Type) (u : ∀ i, ℕ → Δ i) (φ : (∀ i, Δ i) → α),
    (∀ i, (ℓ i).Prime) ∧ Function.Injective ℓ ∧ (∀ i, Finite (Δ i)) ∧
      (∀ i, IsAutomatic (ℓ i) (u i)) ∧ ∀ n, a n = φ fun i => u i n

/-- Reals with a `k`-automatic sequence of base-`b` digits. -/
def automaticReals (k b : ℕ) : Set ℝ := {x | ∃ d : ℕ → Fin b, IsAutomatic k d ∧ x = Real.ofDigits d}

/-- The class of Problem 9.12: reals with a sequence of base-`b` digits that is a coding of a
tuple of automatic sequences in distinct prime bases. -/
def primeCodedReals (b : ℕ) : Set ℝ := {x | ∃ d : ℕ → Fin b, IsPrimeCoding d ∧ x = Real.ofDigits d}

/-- The digit `1` when the last nonzero base-`k` digit of `n` is `1`, and the digit `0`
otherwise (in particular for `n = 0`). -/
def lastDigitOne (k : ℕ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : Fin b :=
  if (Nat.digits k n).find? (· ≠ 0) = some 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-! ### Conversion to the definitions used in the proof -/

theorem isAuto_iff {k : ℕ} {α : Type} [Finite α] {u : ℕ → α} :
    CDM26.IsAuto k u ↔ IsAutomatic k u := by
  constructor
  · rintro ⟨F, _, _, hF⟩
    refine (List.finite_toSet F).subset ?_
    rintro _ ⟨e, r, hr, rfl⟩
    exact hF e r hr
  · intro h
    refine ⟨h.toFinset.toList, (Set.finite_univ (α := α)).toFinset.toList, by simp, ?_⟩
    intro e r hr
    exact Finset.mem_toList.2 ((Set.Finite.mem_toFinset (s := kernel k u) h).2 ⟨e, r, hr, rfl⟩)

theorem inG_iff {α : Type} {a : ℕ → α} : CDM26.InG a ↔ IsPrimeCoding a := by
  constructor
  · rintro ⟨r, ℓ, Δ, u, φ, h1, h2, h3, h4⟩
    exact ⟨r, ℓ, fun i => Fin (Δ i), u, φ, fun i => CDM26.isPrime_iff.1 (h1 i), h2,
      fun _ => inferInstance, fun i => isAuto_iff.1 (h3 i), h4⟩
  · rintro ⟨r, ℓ, Δ, u, φ, h1, h2, h3, h4, h5⟩
    exact CDM26.InG.of_auto ℓ Δ u φ (fun i => CDM26.isPrime_iff.2 (h1 i)) h2
      (fun i => isAuto_iff.2 (h4 i)) h5

theorem lastDigitOne_val {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) (n : ℕ) :
    (lastDigitOne k hb n).val = (CDM26.f_k k n).val := by
  rw [CDM26.f_k_eq_digits hk]
  unfold lastDigitOne
  split <;> rfl

/-! ### The lemma and the theorem -/

/-- Lemma 3 of the paper. Its proof does not need the primes `ℓ i` to be distinct. -/
theorem suffix_lemma {r : ℕ} (ℓ : Fin r → ℕ) (Δ : Fin r → Type) (u : ∀ i, ℕ → Δ i)
    (hℓ : ∀ i, (ℓ i).Prime) (hΔ : ∀ i, Finite (Δ i)) (hu : ∀ i, IsAutomatic (ℓ i) (u i))
    {p a q : ℕ} (hp : p.Prime) (hq : 1 ≤ q) (hpq : p.Coprime q) :
    ∃ M : ℕ, ∀ (L : ℕ) (x : ℕ → ℕ), (∀ i < M, x i < p ^ (a * L)) →
      ∃ i j m n : ℕ, i < j ∧ j < M ∧
        m % p ^ (a * L) = x i ∧ n % p ^ (a * L) = x j ∧ q ^ L ∣ m ∧ q ^ L ∣ n ∧
        ∀ h < (p ^ a * q) ^ L, p ^ (a * L) ∣ h → ∀ t, u t (m + h) = u t (n + h) := by
  have hrec := fun i => (isAuto_iff.2 (hu i)).recode
  choose N c g hc hg using hrec
  obtain ⟨M, hM⟩ := CDM26.master_suffix_indistinguishability ℓ N c
    (fun i => CDM26.isPrime_iff.2 (hℓ i)) hc (a := a) (CDM26.isPrime_iff.2 hp) hq hpq
  refine ⟨M, fun L x hx => ?_⟩
  obtain ⟨i, j, m, n, hij, hj, _, _, h1, h2, h3, h4, h5⟩ := hM L x hx
  refine ⟨i, j, m, n, hij, hj, h1, h2, Nat.dvd_of_mod_eq_zero h3, Nat.dvd_of_mod_eq_zero h4,
    fun h hh hd t => ?_⟩
  rw [hg, hg, h5 h hh hd t]

/-- Theorem 1(i): the sequence is `k`-automatic. -/
theorem lastDigitOne_automatic {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) :
    IsAutomatic k (lastDigitOne k hb) := by
  have h := (CDM26.f_k_isAuto hk).map (fun y => if y = 1 then (⟨1, by omega⟩ : Fin b) else ⟨0, by omega⟩)
  refine isAuto_iff.1 ?_
  convert h using 2 with n
  apply Fin.ext
  rw [lastDigitOne_val hk hb]
  generalize CDM26.f_k k n = y
  by_cases hy : y = 1
  · simp [hy]
  · simp only [hy, ite_false]
    omega

/-- Theorem 1(ii): if `k` is not a prime power, the real number with these digits is not in the
class of Problem 9.12. -/
theorem lastDigitOne_not_primeCoded {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) (hpp : ¬ IsPrimePow k) :
    Real.ofDigits (lastDigitOne k hb) ∉ primeCodedReals b := by
  rintro ⟨d, hd, he⟩
  refine CDM26.theorem1_not_in_RbG hk (fun h => hpp (CDM26.isPrimePower_iff.1 h)) hb
    (fun t => (d t).val) ((inG_iff.2 hd).map Fin.val) (fun t => (d t).2) ?_
  have h := CDM26.sameBaseReal_of_ofDigits_eq hb he
  simpa only [lastDigitOne_val hk hb] using h

/-- Theorem 1(iii): the class contains every real with a `k`-automatic sequence of base-`b`
digits if and only if `k` is a prime power. -/
theorem automaticReals_subset_iff {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) :
    automaticReals k b ⊆ primeCodedReals b ↔ IsPrimePow k := by
  constructor
  · intro h
    by_contra hpp
    exact lastDigitOne_not_primeCoded hk hb hpp (h ⟨_, lastDigitOne_automatic hk hb, rfl⟩)
  · intro hpp
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨p, e, hp, he, rfl⟩ := CDM26.isPrimePower_iff.2 hpp
    exact ⟨d, inG_iff.1 ((CDM26.isAuto_of_pow hp.1 he (isAuto_iff.2 hd)).inG hp), rfl⟩

/-! ### Small tests of the definitions -/

example : (List.range 14).map (fun n => (lastDigitOne 6 (b := 2) (by decide) n).val) =
    [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] := by decide +kernel
example : ¬ IsPrimePow 6 := by
  rw [isPrimePow_nat_iff]
  rintro ⟨p, e, hp, _, h⟩
  have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
    (Nat.prime_two.dvd_of_dvd_pow (h ▸ (by decide : 2 ∣ 6)))
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
    (Nat.prime_three.dvd_of_dvd_pow (h ▸ (by decide : 3 ∣ 6)))
  omega

/-- info: 'Challenge.suffix_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms suffix_lemma

/-- info: 'Challenge.lastDigitOne_automatic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lastDigitOne_automatic

/-- info: 'Challenge.lastDigitOne_not_primeCoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lastDigitOne_not_primeCoded

/-- info: 'Challenge.automaticReals_subset_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms automaticReals_subset_iff

end Challenge
