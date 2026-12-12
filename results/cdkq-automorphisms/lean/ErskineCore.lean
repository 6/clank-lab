/-
  ErskineCore.lean — Pure Lean 4.34.0 kernel-checked arithmetic, divisibility,
  base-p monomial rigidity, and W_2(q) incidence lemmas for the proof of
  Erskine's (2017) conjecture on |Aut(CD(k, q))|.

  Zero external dependencies, zero sorry, zero custom axioms, zero native_decide.
-/

namespace ErskineCore

/-! ### 1. Elementary primality and prime-power divisibility -/

/-- Elementary definition of a prime natural number. -/
def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euclid's lemma derived from `NatPrime`. -/
theorem euclid_lemma {p a b : Nat} (hp : NatPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hd with h1 | h2
      · exact h1
      · exfalso
        have : p ∣ a := by
          rw [← h2]
          exact Nat.gcd_dvd_right p a
        exact ha this
    exact hcop.dvd_of_dvd_mul_left h

/-- A prime dividing `a ^ k` divides `a`. -/
theorem prime_dvd_of_dvd_pow {p a k : Nat} (hp : NatPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases euclid_lemma hp h with h1 | h2
    · exact ih h1
    · exact h2

/-- Every divisor of a prime power `p ^ a` is itself a prime power `p ^ b` with `b ≤ a`. -/
theorem dvd_prime_pow {p a d : Nat} (hp : NatPrime p) (h : d ∣ p ^ a) :
    ∃ b : Nat, b ≤ a ∧ d = p ^ b := by
  induction a generalizing d with
  | zero =>
    simp at h
    exact ⟨0, Nat.le_refl 0, h⟩
  | succ a ih =>
    by_cases h1 : d = 1
    · exact ⟨0, Nat.zero_le _, by simp [h1]⟩
    · have hp_dvd_d : p ∣ d := by
        have hd_dvd : Nat.gcd p d ∣ p := Nat.gcd_dvd_left p d
        rcases hp.2 _ hd_dvd with hg1 | hgp
        · exfalso
          have hcop : Nat.Coprime d p := by
            rw [Nat.Coprime, Nat.gcd_comm]
            exact hg1
          have hcop_pow : Nat.Coprime d (p ^ (a + 1)) := hcop.pow_right (a + 1)
          have hd1 : d ∣ 1 :=
            hcop_pow.dvd_of_dvd_mul_right (by simpa [Nat.mul_one] using h)
          have hle : d ≤ 1 := Nat.le_of_dvd (by omega) hd1
          rcases h with ⟨c, hc⟩
          have hpow : 0 < p ^ (a + 1) := Nat.pow_pos (by have := hp.1; omega)
          by_cases hd0 : d = 0
          · subst hd0; simp at hc; omega
          · omega
        · rw [← hgp]
          exact Nat.gcd_dvd_right p d
      rcases hp_dvd_d with ⟨d', rfl⟩
      have h' : d' ∣ p ^ a := by
        rw [Nat.pow_succ, Nat.mul_comm (p ^ a) p] at h
        exact Nat.dvd_of_mul_dvd_mul_left (by have := hp.1; omega) h
      rcases ih h' with ⟨b, hba, rfl⟩
      exact ⟨b + 1, Nat.succ_le_succ hba, by rw [Nat.pow_succ, Nat.mul_comm]⟩

/-- Factor out the highest power of `p` dividing a positive natural number `k`. -/
theorem factor_prime_pow {p : Nat} (hp : 2 ≤ p) :
    ∀ k : Nat, 0 < k → ∃ r m : Nat, k = p ^ r * m ∧ ¬ (p ∣ m) := by
  intro k hk
  exact Nat.strongRecOn (motive := fun k => 0 < k → ∃ r m : Nat, k = p ^ r * m ∧ ¬ (p ∣ m)) k
    (fun k ih hk => by
      by_cases hdiv : p ∣ k
      · rcases hdiv with ⟨k', rfl⟩
        have hk'pos : 0 < k' := by
          cases k' with
          | zero => simp at hk
          | succ _ => exact Nat.succ_pos _
        have hk'lt : k' < p * k' := by
          calc k' = 1 * k' := (Nat.one_mul k').symm
            _ < p * k' := Nat.mul_lt_mul_of_pos_right (by omega) hk'pos
        rcases ih k' hk'lt hk'pos with ⟨r, m, heq, hndiv⟩
        refine ⟨r + 1, m, ?_, hndiv⟩
        rw [heq, Nat.pow_succ, Nat.mul_comm (p ^ r) p, Nat.mul_assoc]
      · exact ⟨0, k, by simp, hdiv⟩)
    hk

/-! ### 2. Burnside orbit-counting divisibility (Lemma 5) -/

/-- Consecutive naturals `n + 1` and `n` are coprime. -/
theorem coprime_succ_self (n : Nat) : Nat.Coprime (n + 1) n := by
  unfold Nat.Coprime
  have h1 : Nat.gcd (n + 1) n ∣ (n + 1) := Nat.gcd_dvd_left (n + 1) n
  have h2 : Nat.gcd (n + 1) n ∣ n := Nat.gcd_dvd_right (n + 1) n
  have hsub : Nat.gcd (n + 1) n ∣ 1 := by
    have hd : Nat.gcd (n + 1) n ∣ (n + 1) - n := Nat.dvd_sub h1 h2
    have h1eq : (n + 1) - n = 1 := by omega
    rw [h1eq] at hd
    exact hd
  exact Nat.eq_one_of_dvd_one hsub

/--
  Lemma 5 (core arithmetic step):
  If `Σ` is a homomorphic image of `(𝔽_q, +)` of order `q ≥ 2` acting on a set of size `q - 1`
  such that all `q - 1` non-identity elements have the same number `f ≤ q - 1` of fixed points,
  then Burnside's lemma yields `q ∣ (q - 1) * (f + 1)`, which forces `f = q - 1`.
-/
theorem burnside_fixed_point_divisibility {q f : Nat}
    (hq : 2 ≤ q) (hf : f ≤ q - 1) (hdvd : q ∣ (q - 1) * (f + 1)) : f = q - 1 := by
  have hcop : Nat.Coprime q (q - 1) := by
    have hqeq : q = (q - 1) + 1 := by omega
    rw [hqeq]
    exact coprime_succ_self (q - 1)
  have hq_dvd : q ∣ f + 1 := hcop.dvd_of_dvd_mul_left hdvd
  have hpos : 0 < f + 1 := Nat.succ_pos f
  have hge : q ≤ f + 1 := Nat.le_of_dvd hpos hq_dvd
  omega

/-! ### 3. Non-existence of polarity congruence for k ≡ 3 (mod 4) (Theorem B) -/

/--
  Theorem B (core arithmetic obstruction):
  For odd `p ≥ 3`, `q = p ^ e > 3`, and `0 ≤ d < e`, the congruence `p ^ d + 1 ≡ 0 (mod q - 1)`
  has no solution.
  (Notice this fails precisely at `q = 3, e = 1, d = 0`, where `2 ∣ 2`.)
-/
theorem no_polarity_congruence {p e d : Nat}
    (hp : 3 ≤ p) (hq : 3 < p ^ e) (hd : d < e) : ¬ ((p ^ e - 1) ∣ (p ^ d + 1)) := by
  intro hdvd
  have hpos : 0 < p ^ d + 1 := Nat.succ_pos _
  have hle : p ^ e - 1 ≤ p ^ d + 1 := Nat.le_of_dvd hpos hdvd
  have hpe_ge : p ^ (d + 1) ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have hpd_pos : 1 ≤ p ^ d := Nat.one_le_pow d p (by omega)
  rw [Nat.pow_succ] at hpe_ge
  cases d with
  | zero =>
    simp at hpe_ge hle
    have hp3 : p = 3 := by omega
    subst hp3
    omega
  | succ d' =>
    have hpd_ge : 3 ≤ p ^ (d' + 1) := by
      have : p ^ 1 ≤ p ^ (d' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp at this
      omega
    have hmul : 3 * p ^ (d' + 1) ≤ p ^ (d' + 1) * p := by
      rw [Nat.mul_comm (p ^ (d' + 1)) p]
      exact Nat.mul_le_mul_right _ hp
    omega

/-! ### 4. Hamming dimension contradiction in AS/PA case (Lemma 7) -/

/--
  Lemma 7 (final dimension contradiction):
  For every `q > 3`, `q ^ 3 < q ^ q`, so a Hamming quotient of size `q ^ q` cannot
  be an abelian quotient of `Q` (whose abelianization has size at most `q ^ 3`).
-/
theorem hamming_dimension_contradiction {q : Nat} (hq : 3 < q) : q ^ 3 < q ^ q :=
  Nat.pow_lt_pow_right (by omega) hq

/-! ### 5. Binomial coefficients mod p for Guralnick case (a) (Lemma 7) -/

/-- Pascal's triangle binomial coefficient. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_one_right : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_zero_right, choose_one_right n]
    omega

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp [choose, choose_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h),
          choose_eq_zero_of_lt (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k))]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [choose, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

/-- Absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose_succ : ∀ n k : Nat,
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have hdef : choose (n + 2) 1 = n + 2 := choose_one_right (n + 2)
    rw [hdef, choose_zero_right]
    omega
  | n + 1, k + 1 => by
    have ih1 := succ_mul_choose_succ n k
    have ih2 := succ_mul_choose_succ n (k + 1)
    have hdef : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
    have hdef2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [hdef]
    have h_step :
        (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2))
        = (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1)
          + (k + 2) * choose (n + 1) (k + 2) := by
      rw [Nat.mul_add, Nat.add_mul (k + 1) 1, Nat.one_mul]
    rw [h_step, ih1, ih2, hdef2]
    rw [Nat.mul_add (n + 2), Nat.add_mul (n + 1) 1, Nat.add_mul (n + 1) 1, Nat.one_mul, Nat.one_mul]
    omega

/-- For every prime `p`, `a ≥ 1`, and `1 ≤ k < p ^ a`, `p ∣ choose (p ^ a) k`. -/
theorem prime_dvd_choose_pow {p a k : Nat}
    (hp : NatPrime p) (_ha : 1 ≤ a) (hk1 : 1 ≤ k) (hklt : k < p ^ a) :
    p ∣ choose (p ^ a) k := by
  have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p (by have := hp.1; omega)
  have habs : k * choose (p ^ a) k = p ^ a * choose (p ^ a - 1) (k - 1) := by
    have h := succ_mul_choose_succ (p ^ a - 1) (k - 1)
    have h1 : p ^ a - 1 + 1 = p ^ a := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at h
    exact h
  rcases factor_prime_pow hp.1 k (by omega) with ⟨r, m, hk_eq, hndiv⟩
  have hr_lt : r < a := by
    by_cases hlt : r < a
    · exact hlt
    · exfalso
      have hle : a ≤ r := by omega
      have hpow : p ^ a ≤ p ^ r := Nat.pow_le_pow_right (by have := hp.1; omega) hle
      have hm_pos : 1 ≤ m := by
        cases m with
        | zero => simp at hk_eq; omega
        | succ _ => exact Nat.succ_pos _
      have : p ^ a ≤ p ^ r * m := by
        calc p ^ a ≤ p ^ r := hpow
          _ = p ^ r * 1 := (Nat.mul_one _).symm
          _ ≤ p ^ r * m := Nat.mul_le_mul_left _ hm_pos
      omega
  have hpa_split : p ^ a = p ^ r * (p * p ^ (a - r - 1)) := by
    have hexp : a = r + (1 + (a - r - 1)) := by omega
    conv => lhs; rw [hexp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hdvd_prod : p ^ r * (p * p ^ (a - r - 1)) ∣ p ^ r * (m * choose (p ^ a) k) := by
    rw [← Nat.mul_assoc (p ^ r) m, ← hk_eq, ← hpa_split]
    exact ⟨choose (p ^ a - 1) (k - 1), habs⟩
  have hpr_pos : 0 < p ^ r := Nat.pow_pos (by have := hp.1; omega)
  have hdvd_rem : p * p ^ (a - r - 1) ∣ m * choose (p ^ a) k :=
    Nat.dvd_of_mul_dvd_mul_left hpr_pos hdvd_prod
  have hp_dvd_prod : p ∣ m * choose (p ^ a) k :=
    Nat.dvd_trans ⟨p ^ (a - r - 1), rfl⟩ hdvd_rem
  rcases euclid_lemma hp hp_dvd_prod with hm | hc
  · exact absurd hm hndiv
  · exact hc

/-- Exact residue of `choose (p ^ a - 1) k` mod `p`: `1` for even `k`, `p - 1` for odd `k`. -/
theorem choose_pred_pow_mod {p a : Nat} (hp : NatPrime p) (ha : 1 ≤ a) :
    ∀ k : Nat, k ≤ p ^ a - 1 →
      choose (p ^ a - 1) k % p = if k % 2 = 0 then 1 else p - 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [choose_zero_right]
    have hp2 := hp.1
    simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  | succ k ih =>
    intro hk
    have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p (by have := hp.1; omega)
    have hpascal : choose (p ^ a) (k + 1) = choose (p ^ a - 1) k + choose (p ^ a - 1) (k + 1) := by
      have h1 : p ^ a = (p ^ a - 1) + 1 := by omega
      conv => lhs; rw [h1]
      rfl
    have hklt : k + 1 < p ^ a := by omega
    have hdvd : p ∣ choose (p ^ a) (k + 1) :=
      prime_dvd_choose_pow hp ha (by omega) hklt
    rw [hpascal] at hdvd
    have hih := ih (by omega)
    have hsum_mod : (choose (p ^ a - 1) k % p + choose (p ^ a - 1) (k + 1) % p) % p = 0 := by
      rw [← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hdvd
    let r := choose (p ^ a - 1) (k + 1) % p
    have hr_lt : r < p := Nat.mod_lt _ (by have := hp.1; omega)
    have hsum_r : (choose (p ^ a - 1) k % p + r) % p = 0 := hsum_mod
    have hp2 := hp.1
    by_cases heven : k % 2 = 0
    · have hnext : (k + 1) % 2 ≠ 0 := by omega
      simp only [heven, ↓reduceIte] at hih
      simp only [hnext, ↓reduceIte]
      rw [hih] at hsum_r
      have hdiv : p ∣ 1 + r := Nat.dvd_of_mod_eq_zero hsum_r
      have hge : p ≤ 1 + r := Nat.le_of_dvd (by omega) hdiv
      change r = p - 1
      omega
    · have hnext : (k + 1) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte] at hih
      simp only [hnext, ↓reduceIte]
      rw [hih] at hsum_r
      change r = 1
      by_cases hr0 : r = 0
      · rw [hr0, Nat.add_zero, Nat.mod_eq_of_lt (by omega : p - 1 < p)] at hsum_r
        omega
      · have hsub : ((p - 1) + r) % p = ((p - 1) + r) - p := by
          have : (p - 1) + r = ((p - 1) + r - p) + p := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hsum_r
        omega

/--
  Lemma 7 (Guralnick case (a) intransitive-subgroup obstruction):
  For every prime `p`, `a ≥ 1`, and `1 ≤ k ≤ p ^ a - 1`, `p` never divides `choose (p ^ a - 1) k`.
-/
theorem not_dvd_choose_pred_pow {p a k : Nat}
    (hp : NatPrime p) (ha : 1 ≤ a) (_hk1 : 1 ≤ k) (hkle : k ≤ p ^ a - 1) :
    ¬ (p ∣ choose (p ^ a - 1) k) := by
  intro hdvd
  have h0 : choose (p ^ a - 1) k % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmod := choose_pred_pow_mod hp ha k hkle
  rw [h0] at hmod
  have hp2 := hp.1
  by_cases h : k % 2 = 0
  · simp [h] at hmod
  · simp [h] at hmod
    omega

/-! ### 6. Lifting-the-Exponent (LTE) obstruction for Guralnick case (b) (Lemma 7) -/

/-- Geometric sum `∑_{j=0}^{n-1} r ^ j`. -/
def geomSum (r : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geomSum r n + r ^ n

theorem geomSum_mul_sub_one (r : Nat) (hr : 1 ≤ r) :
    ∀ n : Nat, (r - 1) * geomSum r n = r ^ n - 1
  | 0 => by simp [geomSum]
  | n + 1 => by
    have ih := geomSum_mul_sub_one r hr n
    simp only [geomSum, Nat.mul_add, ih]
    have hpow : 1 ≤ r ^ n := Nat.one_le_pow n r (by omega)
    have h1 : (r - 1) * r ^ n = r ^ (n + 1) - r ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (r ^ n) r]
      rw [Nat.sub_mul, Nat.one_mul]
    rw [h1]
    have h2 : r ^ n ≤ r ^ (n + 1) := by
      rw [Nat.pow_succ]
      calc r ^ n = r ^ n * 1 := (Nat.mul_one _).symm
        _ ≤ r ^ n * r := Nat.mul_le_mul_left _ hr
    omega

/-- `(1 + m * p) ^ j ≡ 1 + j * m * p (mod p ^ 2)`. -/
theorem one_add_mul_pow_mod_sq (p m : Nat) :
    ∀ j : Nat, (1 + m * p) ^ j % (p * p) = (1 + j * m * p) % (p * p)
  | 0 => by simp
  | j + 1 => by
    have ih := one_add_mul_pow_mod_sq p m j
    rw [Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    have hexp : (1 + j * m * p) * (1 + m * p)
        = (1 + (j + 1) * m * p) + (j * m * m) * (p * p) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h1 : (j + 1) * m * p = j * m * p + m * p := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have h2 : j * m * p * (m * p) = j * m * m * (p * p) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [h1, h2]
      omega
    rw [hexp, Nat.add_mul_mod_self_right]

/-- Sum `0 + 1 + ... + (n - 1)`. -/
def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => triSum n + n

theorem two_mul_triSum : ∀ n : Nat, 2 * triSum n = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := two_mul_triSum (n + 1)
    have hdef : triSum (n + 2) = triSum (n + 1) + (n + 1) := rfl
    rw [hdef, Nat.mul_add, ih]
    have h1 : n + 1 - 1 = n := by omega
    have h2 : n + 2 - 1 = n + 1 := by omega
    rw [h1, h2]
    rw [Nat.add_mul (n + 1) 1 (n + 1), Nat.mul_add (n + 1) n 1, Nat.one_mul, Nat.mul_one]
    omega

/-- `geomSum (1 + m * p) n ≡ n + triSum n * m * p (mod p ^ 2)`. -/
theorem geomSum_one_add_mul_mod_sq (p m : Nat) :
    ∀ n : Nat, geomSum (1 + m * p) n % (p * p) = (n + triSum n * m * p) % (p * p)
  | 0 => by simp [geomSum, triSum]
  | n + 1 => by
    have ih := geomSum_one_add_mul_mod_sq p m n
    simp only [geomSum, triSum]
    rw [Nat.add_mod, ih, one_add_mul_pow_mod_sq p m n, ← Nat.add_mod]
    have h : (n + triSum n * m * p) + (1 + n * m * p)
        = (n + 1) + (triSum n + n) * m * p := by
      rw [Nat.add_mul (triSum n) n, Nat.add_mul]
      omega
    rw [h]

/--
  Lemma 7 (Guralnick case (b) LTE obstruction):
  For odd `p ≥ 3`, `r ≥ 2`, and `p ∣ (r - 1)`, the quotient `(r ^ p - 1) / (r - 1)` is
  congruent to `p` modulo `p ^ 2` and strictly exceeds `p ^ 2`, so it can never equal `p ^ a`.
-/
theorem lte_prime_power_quotient_impossible {p r a : Nat}
    (hp : 3 ≤ p) (hp_odd : p % 2 = 1) (hr : 2 ≤ r) (hdvd : p ∣ (r - 1)) :
    geomSum r p ≠ p ^ a := by
  rcases hdvd with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    cases m with
    | zero => simp at hm; omega
    | succ _ => exact Nat.succ_pos _
  have hr_eq : r = 1 + m * p := by
    rw [Nat.mul_comm]
    omega
  have hmod : geomSum r p % (p * p) = p := by
    rw [hr_eq, geomSum_one_add_mul_mod_sq p m p]
    have htri : triSum p = p * ((p - 1) / 2) := by
      have h2 := two_mul_triSum p
      have heven : 2 * ((p - 1) / 2) = p - 1 := by omega
      have h3 : 2 * (p * ((p - 1) / 2)) = p * (p - 1) := by
        calc 2 * (p * ((p - 1) / 2)) = p * (2 * ((p - 1) / 2)) := by
              rw [Nat.mul_left_comm]
          _ = p * (p - 1) := by rw [heven]
      omega
    rw [htri]
    have hmul : p * ((p - 1) / 2) * m * p = ((p - 1) / 2 * m) * (p * p) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hmul, Nat.add_mul_mod_self_right]
    have hlt : p < p * p := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact Nat.mod_eq_of_lt hlt
  have hr_gt : p < r := by
    have : p ≤ m * p := by
      calc p = 1 * p := (Nat.one_mul p).symm
        _ ≤ m * p := Nat.mul_le_mul_right p hm_pos
    omega
  have hgs_gt : p * p < geomSum r p := by
    have h3 : geomSum r 3 ≤ geomSum r p := by
      have mono : ∀ s t, s ≤ t → geomSum r s ≤ geomSum r t := by
        intro s t hst
        induction hst with
        | refl => exact Nat.le_refl _
        | step _ ih =>
          simp only [geomSum]
          exact Nat.le_trans ih (Nat.le_add_right _ _)
      exact mono 3 p hp
    have hgs3 : geomSum r 3 = 1 + r + r * r := by
      simp [geomSum, Nat.pow_succ, Nat.pow_zero]
    have hrr : p * p < r * r := Nat.mul_lt_mul'' hr_gt hr_gt
    omega
  intro heq
  rw [heq] at hmod hgs_gt
  cases a with
  | zero =>
    simp at hgs_gt
    have : 9 ≤ p * p := Nat.mul_le_mul hp hp
    omega
  | succ a' =>
    cases a' with
    | zero =>
      simp at hgs_gt
      have : p ≤ p * p := by
        calc p = p * 1 := (Nat.mul_one p).symm
          _ ≤ p * p := Nat.mul_le_mul_left p (by omega)
      omega
    | succ a'' =>
      have hdiv : p * p ∣ p ^ (a'' + 2) := by
        rw [Nat.pow_add, Nat.pow_two]
        exact ⟨p ^ a'', Nat.mul_comm _ _⟩
      have h0 : p ^ (a'' + 2) % (p * p) = 0 := Nat.mod_eq_zero_of_dvd hdiv
      have hmod' : p ^ (a'' + 2) % (p * p) = p := hmod
      omega

theorem div_prime_power_quotient_impossible {p r a : Nat}
    (hp : 3 ≤ p) (hp_odd : p % 2 = 1) (hr : 2 ≤ r) (hdvd : p ∣ (r - 1)) :
    (r ^ p - 1) / (r - 1) ≠ p ^ a := by
  have hmul := geomSum_mul_sub_one r (by omega) p
  rw [← hmul, Nat.mul_div_cancel_left _ (by omega : 0 < r - 1)]
  exact lte_prime_power_quotient_impossible hp hp_odd hr hdvd

/-! ### 7. Monomial exponent non-collision lemmas (Theorem A) -/

/--
  Reduced exponent in `{1, ..., q - 1}` congruent to `n` mod `q - 1` (for `n ≥ 1`, `q ≥ 2`),
  matching `x ^ n = x ^ (red q n)` in `𝔽_q[x] / (x ^ q - x)`.
-/
def red (q n : Nat) : Nat := (n - 1) % (q - 1) + 1

theorem red_eq_self {q n : Nat} (hn1 : 1 ≤ n) (hnle : n ≤ q - 1) : red q n = n := by
  unfold red
  have hlt : n - 1 < q - 1 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

/--
  Theorem A (exponent comparison for `β(y) = y ^ (p ^ i)`):
  For odd `p ≥ 3`, `q = p ^ e > 3`, and `i, m < e`, `p ^ i ≢ 2 * p ^ m (mod q - 1)`.
-/
theorem monomial_no_double_collision {p e i m : Nat}
    (hp : 3 ≤ p) (hp_odd : p % 2 = 1) (hq : 3 < p ^ e) (hi : i < e) (hm : m < e) :
    (p ^ i) % (p ^ e - 1) ≠ (2 * p ^ m) % (p ^ e - 1) := by
  have hpi_lt : p ^ i < p ^ e - 1 := by
    have hpow : p ^ (i + 1) ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ] at hpow
    have hpi_pos : 1 ≤ p ^ i := Nat.one_le_pow i p (by omega)
    have h3 : 3 * p ^ i ≤ p ^ i * p := by
      rw [Nat.mul_comm (p ^ i) p]
      exact Nat.mul_le_mul_right _ hp
    omega
  have h2pm_lt : 2 * p ^ m < p ^ e - 1 := by
    cases e with
    | zero => simp at hq
    | succ e' =>
      cases e' with
      | zero =>
        simp at hq hm
        subst hm
        simp
        omega
      | succ e'' =>
        have hpm_le : p ^ m ≤ p ^ (e'' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpe1 : 3 ≤ p ^ (e'' + 1) := by
          have : p ^ 1 ≤ p ^ (e'' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simp at this; omega
        have hpe_eq : p ^ (e'' + 1 + 1) = p ^ (e'' + 1) * p := Nat.pow_succ p (e'' + 1)
        have h3 : 3 * p ^ (e'' + 1) ≤ p ^ (e'' + 1) * p := by
          rw [Nat.mul_comm (p ^ (e'' + 1)) p]
          exact Nat.mul_le_mul_right _ hp
        have hpe_ge : 3 * p ^ (e'' + 1) ≤ p ^ (e'' + 1 + 1) := by
          rw [hpe_eq]
          exact h3
        omega
  rw [Nat.mod_eq_of_lt hpi_lt, Nat.mod_eq_of_lt h2pm_lt]
  have hodd : ∀ t, p ^ t % 2 = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, hp_odd]
  intro heq
  have h1 := hodd i
  rw [heq] at h1
  omega

/-- Base-`p` digit sum of a natural number (for `p ≥ 2`). -/
def digitSum (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if _ : 2 ≤ p then
      (n + 1) % p + digitSum p ((n + 1) / p)
    else 0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

theorem digitSum_zero (p : Nat) : digitSum p 0 = 0 := by
  simp [digitSum]

theorem digitSum_eq {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    digitSum p n = n % p + digitSum p (n / p) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [digitSum]
    simp [hp]

theorem digitSum_mul_p {p n : Nat} (hp : 2 ≤ p) :
    digitSum p (n * p) = digitSum p n := by
  cases n with
  | zero => simp [digitSum]
  | succ m =>
    have hpos : 0 < (m + 1) * p := Nat.mul_pos (Nat.succ_pos m) (by omega)
    rw [digitSum_eq hp hpos, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega)]
    simp

theorem digitSum_mul_pow {p n k : Nat} (hp : 2 ≤ p) :
    digitSum p (n * p ^ k) = digitSum p n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, digitSum_mul_p hp, ih]

theorem digitSum_small {p d : Nat} (hp : 2 ≤ p) (hd : d < p) :
    digitSum p d = d := by
  cases d with
  | zero => exact digitSum_zero p
  | succ d' =>
    rw [digitSum_eq hp (Nat.succ_pos d'), Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd, digitSum_zero, Nat.add_zero]

theorem digitSum_add_no_carry {p a b k : Nat}
    (hp : 2 ≤ p) (ha : a < p ^ k) :
    digitSum p (a + b * p ^ k) = digitSum p a + digitSum p b := by
  induction k generalizing a with
  | zero =>
    simp at ha
    subst ha
    simp [digitSum_zero]
  | succ k ih =>
    by_cases hzero : a + b * p ^ (k + 1) = 0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by
        cases b with
        | zero => rfl
        | succ b' =>
          have hpos : 0 < p ^ (k + 1) := Nat.pow_pos (by omega)
          have : 0 < (b' + 1) * p ^ (k + 1) := Nat.mul_pos (Nat.succ_pos b') hpos
          omega
      subst ha0; subst hb0; simp [digitSum_zero]
    · have hpos : 0 < a + b * p ^ (k + 1) := by omega
      rw [digitSum_eq hp hpos]
      have hsplit : b * p ^ (k + 1) = (b * p ^ k) * p := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hsplit, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega)]
      have hadiv : a / p < p ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [Nat.pow_succ] at ha
        exact ha
      rw [ih hadiv]
      by_cases ha0 : a = 0
      · subst ha0; simp [digitSum_zero]
      · rw [digitSum_eq hp (by omega : 0 < a)]
        omega

/-- For `p ≥ 5`, `digitSum p (4 * p ^ k) = 4`. -/
theorem digitSum_four_pow {p k : Nat} (hp : 5 ≤ p) :
    digitSum p (4 * p ^ k) = 4 := by
  rw [digitSum_mul_pow (by omega), digitSum_small (by omega) (by omega)]

/-- For `p ≥ 3`, `digitSum p (p ^ r) = 1` and `digitSum p (2 * p ^ r) = 2`. -/
theorem digitSum_allowed_one {p r : Nat} (hp : 3 ≤ p) :
    digitSum p (p ^ r) = 1 := by
  have := digitSum_mul_pow (p := p) (n := 1) (k := r) (by omega)
  rw [Nat.one_mul] at this
  rw [this, digitSum_small (by omega) (by omega)]

theorem digitSum_allowed_two {p r : Nat} (hp : 3 ≤ p) :
    digitSum p (2 * p ^ r) = 2 := by
  rw [digitSum_mul_pow (by omega), digitSum_small (by omega) (by omega)]

/-- For `p ≥ 3` and `i < j`, `p ^ i + p ^ j ≠ 2 * p ^ r` for every `r`. -/
theorem two_distinct_pows_ne_double {p i j r : Nat} (hp : 3 ≤ p) (hij : i < j) :
    p ^ i + p ^ j ≠ 2 * p ^ r := by
  intro heq
  have hpi_pos : 0 < p ^ i := Nat.pow_pos (by omega)
  by_cases hri : r = i
  · subst hri
    have : p ^ j = p ^ r := by omega
    have hlt : p ^ r < p ^ j := Nat.pow_lt_pow_right (by omega) hij
    omega
  · by_cases hr_lt : r < i
    · have h1 : p ^ r * p ∣ p ^ i := by
        have hsub : i = (r + 1) + (i - r - 1) := by omega
        rw [hsub, Nat.pow_add, Nat.pow_succ]
        exact ⟨p ^ (i - r - 1), rfl⟩
      have h2 : p ^ r * p ∣ p ^ j := by
        have hsub : j = (r + 1) + (j - r - 1) := by omega
        rw [hsub, Nat.pow_add, Nat.pow_succ]
        exact ⟨p ^ (j - r - 1), rfl⟩
      have hsum : p ^ r * p ∣ p ^ i + p ^ j := Nat.dvd_add h1 h2
      rw [heq] at hsum
      have hpr_pos : 0 < p ^ r := Nat.pow_pos (by omega)
      rw [Nat.mul_comm 2 (p ^ r)] at hsum
      have hp_dvd_2 : p ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hpr_pos hsum
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd_2
      omega
    · have h1 : p ^ (i + 1) ∣ p ^ j := by
        have hsub : j = (i + 1) + (j - i - 1) := by omega
        have hpow : p ^ j = p ^ (i + 1) * p ^ (j - i - 1) := by
          conv => lhs; rw [hsub, Nat.pow_add]
        exact ⟨p ^ (j - i - 1), hpow⟩
      have h2 : p ^ (i + 1) ∣ 2 * p ^ r := by
        have hsub : r = (i + 1) + (r - i - 1) := by omega
        have hpow : 2 * p ^ r = p ^ (i + 1) * (2 * p ^ (r - i - 1)) := by
          conv => lhs; rw [hsub, Nat.pow_add]
          rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm _ 2]
        exact ⟨2 * p ^ (r - i - 1), hpow⟩
      rw [← heq] at h2
      have hpi_dvd : p ^ (i + 1) ∣ p ^ i := (Nat.dvd_add_left h1).mp h2
      have hle : p ^ (i + 1) ≤ p ^ i := Nat.le_of_dvd hpi_pos hpi_dvd
      have hlt : p ^ i < p ^ (i + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self i)
      omega

/-- Base-3 digit-sum separation for `p = 3, e ≥ 2` (Theorem A). -/
theorem base3_two_twos_digitSum {k l : Nat} (hkl : k < l) :
    digitSum 3 (2 * 3 ^ k + 2 * 3 ^ l) = 4 := by
  have h1 : 2 * 3 ^ k < 3 ^ l := by
    have hpow : 3 ^ (k + 1) ≤ 3 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    rw [Nat.pow_succ] at hpow
    omega
  rw [digitSum_add_no_carry (by omega) h1, digitSum_allowed_two (by omega), digitSum_small (by omega) (by omega)]

theorem base3_one_two_digitSum_lt {k l : Nat} (hkl : k < l) :
    digitSum 3 (3 ^ k + 2 * 3 ^ l) = 3 := by
  have h1 : 3 ^ k < 3 ^ l := Nat.pow_lt_pow_right (by omega) hkl
  rw [digitSum_add_no_carry (by omega) h1, digitSum_allowed_one (by omega), digitSum_small (by omega) (by omega)]

theorem base3_one_two_digitSum_gt {k l : Nat} (hlk : l < k) :
    digitSum 3 (2 * 3 ^ l + 3 ^ k) = 3 := by
  have h1 : 2 * 3 ^ l < 3 ^ k := by
    have hpow : 3 ^ (l + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 3 ^ l := Nat.one_le_pow l 3 (by omega)
    rw [Nat.pow_succ] at hpow
    omega
  have hsplit : 3 ^ k = 1 * 3 ^ k := (Nat.one_mul _).symm
  rw [hsplit, digitSum_add_no_carry (by omega) h1, digitSum_allowed_two (by omega), digitSum_small (by omega) (by omega)]

theorem base3_four_pow_red {e k : Nat} (he : 2 ≤ e) (hk : k < e) :
    red (3 ^ e) (4 * 3 ^ k) = 3 ^ k + 3 ^ ((k + 1) % e) := by
  by_cases hlast : k + 1 < e
  · have hmod : (k + 1) % e = k + 1 := Nat.mod_eq_of_lt hlast
    rw [hmod]
    have h4 : 4 * 3 ^ k = 3 ^ k + 3 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    rw [h4]
    have hle : 3 ^ k + 3 ^ (k + 1) ≤ 3 ^ e - 1 := by
      have h1 : 3 ^ (k + 2) ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]; omega
      have h4' : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      omega
    exact red_eq_self (by have := Nat.one_le_pow k 3 (by omega); omega) hle
  · have hke : k + 1 = e := by omega
    have hmod : (k + 1) % e = 0 := by rw [hke, Nat.mod_self]
    rw [hmod, Nat.pow_zero]
    unfold red
    have h4 : 4 * 3 ^ k - 1 = 3 ^ k + (3 ^ e - 1) := by
      have hpe : 3 ^ e = 3 * 3 ^ k := by rw [← hke, Nat.pow_succ]; omega
      have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
      omega
    rw [h4, Nat.add_mod_right]
    have hlt : 3 ^ k < 3 ^ e - 1 := by
      have hpe : 3 ^ e = 3 * 3 ^ k := by rw [← hke, Nat.pow_succ]; omega
      have hge : 3 ≤ 3 ^ k := by
        have hk1 : 1 ≤ k := by omega
        have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk1
        simpa using this
      omega
    rw [Nat.mod_eq_of_lt hlt]

/-! ### 8. Self-contained W_2(q) distance-6 characterization (Lemma 6, Case A2 d = 3) -/

/--
  Minimal algebraic interface of a field `F` of odd cardinality `≥ 5`:
  every non-zero element has a multiplicative inverse, `2 ≠ 0`, and for every `d ≠ 0`
  there exists `u ≠ 0` with `u * u ≠ d` (immediate from `|F^*| = q - 1 ≥ 4 > 2` and
  the fact that `u^2 = d` has at most 2 roots in any field).
-/
structure OddFieldGe5 (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv : ∀ x, x ≠ zero → mul x (inv x) = one
  one_ne_zero : one ≠ zero
  two_ne_zero : add one one ≠ zero
  exists_ne_sqrt : ∀ d : F, d ≠ zero → ∃ u : F, u ≠ zero ∧ mul u u ≠ d
  exists_ne : ∀ x : F, ∃ y : F, y ≠ x

namespace OddFieldGe5

variable {F : Type} (K : OddFieldGe5 F)

def sub (x y : F) : F := K.add x (K.neg y)

theorem add_zero (x : F) : K.add x K.zero = x := by
  rw [K.add_comm, K.zero_add]

theorem mul_one (x : F) : K.mul x K.one = x := by
  rw [K.mul_comm, K.one_mul]

theorem right_distrib (x y z : F) : K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm z x, K.mul_comm z y]

theorem mul_zero (x : F) : K.mul x K.zero = K.zero := by
  have h1 : K.add (K.mul x K.zero) (K.mul x K.zero) = K.mul x K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (fun t => K.add t (K.neg (K.mul x K.zero))) h1
  rw [K.add_assoc, K.add_neg, K.add_zero] at h2
  exact h2

theorem zero_mul (x : F) : K.mul K.zero x = K.zero := by
  rw [K.mul_comm, K.mul_zero]

theorem neg_mul (x y : F) : K.mul (K.neg x) y = K.neg (K.mul x y) := by
  have h1 : K.add (K.mul x y) (K.mul (K.neg x) y) = K.zero := by
    rw [← K.right_distrib, K.add_neg, K.zero_mul]
  have h2 := congrArg (fun t => K.add (K.neg (K.mul x y)) t) h1
  rw [← K.add_assoc, K.add_comm (K.neg (K.mul x y)), K.add_neg, K.zero_add, K.add_zero] at h2
  exact h2

theorem mul_neg (x y : F) : K.mul x (K.neg y) = K.neg (K.mul x y) := by
  rw [K.mul_comm, K.neg_mul, K.mul_comm]

theorem inv_mul (x : F) (hx : x ≠ K.zero) : K.mul (K.inv x) x = K.one := by
  rw [K.mul_comm, K.mul_inv x hx]

theorem add_left_cancel {x y z : F} (h : K.add x y = K.add x z) : y = z := by
  have h2 := congrArg (fun t => K.add (K.neg x) t) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg x) x, K.add_neg, K.zero_add, K.zero_add] at h2
  exact h2

theorem mul_left_cancel {a x y : F} (ha : a ≠ K.zero) (h : K.mul a x = K.mul a y) : x = y := by
  have h2 := congrArg (fun t => K.mul (K.inv a) t) h
  rw [← K.mul_assoc, ← K.mul_assoc, K.inv_mul a ha, K.one_mul, K.one_mul] at h2
  exact h2

theorem sub_add_cancel (x y : F) : K.add (K.sub x y) y = x := by
  unfold sub
  rw [K.add_assoc, K.add_comm (K.neg y) y, K.add_neg, K.add_zero]

/--
  Lemma 6 (Case A2, `d = 3`, `W_2(q)` distance-6 characterization):
  For any non-zero `(a, b, c) ∈ F^3` over an odd field `F` of size `q ≥ 5`,
  `(a, b, c)` lies in `V_{y1} + V_{y2}` for some `y1 ≠ y2` (equivalently
  `a * y1 * y2 + c = b * (y1 + y2)`) if and only if `¬ (a = 0 ∧ b = 0)`.
  Hence `V_∞ \ {0} = {(0, 0, c) : c ≠ 0}` is the exact set of points at distance ≥ 6 from `0`.
-/
theorem w2q_distance6_characterization (a b c : F)
    (h_nz : ¬ (a = K.zero ∧ b = K.zero ∧ c = K.zero)) :
    (∃ y1 y2 : F, y1 ≠ y2 ∧ K.add (K.mul a (K.mul y1 y2)) c = K.mul b (K.add y1 y2))
      ↔ ¬ (a = K.zero ∧ b = K.zero) := by
  constructor
  · rintro ⟨y1, y2, _, heq⟩ ⟨ha, hb⟩
    rw [ha, hb, K.zero_mul, K.zero_mul, K.zero_add] at heq
    exact h_nz ⟨ha, hb, heq⟩
  · intro hab
    by_cases ha : a = K.zero
    · have hb : b ≠ K.zero := fun h => hab ⟨ha, h⟩
      let two := K.add K.one K.one
      let s := K.mul c (K.inv b)
      let half_s := K.mul s (K.inv two)
      rcases K.exists_ne half_s with ⟨y1, hy1⟩
      let y2 := K.sub s y1
      refine ⟨y1, y2, ?_, ?_⟩
      · intro h12
        have hsum : K.add y1 y1 = s := by
          have : K.add y2 y1 = s := K.sub_add_cancel s y1
          rw [← h12] at this
          exact this
        have h2y1 : K.mul two y1 = s := by
          unfold two
          rw [K.right_distrib, K.one_mul]
          exact hsum
        have hy1_eq : y1 = half_s := by
          have h3 := congrArg (fun t => K.mul t (K.inv two)) h2y1
          rw [K.mul_comm two y1, K.mul_assoc, K.mul_inv two K.two_ne_zero, K.mul_one] at h3
          exact h3
        exact hy1 hy1_eq
      · rw [ha, K.zero_mul, K.zero_add]
        have hsum : K.add y1 y2 = s := by
          rw [K.add_comm y1 y2]
          exact K.sub_add_cancel s y1
        rw [hsum]
        unfold s
        rw [K.mul_comm c (K.inv b), ← K.mul_assoc, K.mul_inv b hb, K.one_mul]
    · let d := K.sub (K.mul b b) (K.mul a c)
      by_cases hd : d = K.zero
      · let y1 := K.mul b (K.inv a)
        rcases K.exists_ne y1 with ⟨y2, hy2⟩
        refine ⟨y1, y2, fun h => hy2 h.symm, ?_⟩
        have hay1 : K.mul a y1 = b := by
          unfold y1
          rw [K.mul_comm b (K.inv a), ← K.mul_assoc, K.mul_inv a ha, K.one_mul]
        have hbb : K.mul b b = K.mul a c := by
          have h1 : K.add d (K.mul a c) = K.mul b b := K.sub_add_cancel (K.mul b b) (K.mul a c)
          rw [hd, K.zero_add] at h1
          exact h1.symm
        have hac : c = K.mul b y1 := by
          apply K.mul_left_cancel ha
          rw [← hbb, K.mul_comm b y1, ← K.mul_assoc, hay1]
        rw [← K.mul_assoc, hay1, hac, K.left_distrib, K.add_comm]
      · rcases K.exists_ne_sqrt d hd with ⟨u, hu, hu2⟩
        let v := K.mul d (K.inv u)
        have huv : K.mul u v = d := by
          unfold v
          rw [K.mul_comm d (K.inv u), ← K.mul_assoc, K.mul_inv u hu, K.one_mul]
        have hunev : u ≠ v := by
          intro h
          rw [← h] at huv
          exact hu2 huv
        let y1 := K.mul (K.add u b) (K.inv a)
        let y2 := K.mul (K.add v b) (K.inv a)
        have hay1 : K.mul a y1 = K.add u b := by
          unfold y1
          rw [K.mul_comm (K.add u b) (K.inv a), ← K.mul_assoc, K.mul_inv a ha, K.one_mul]
        have hay2 : K.mul a y2 = K.add v b := by
          unfold y2
          rw [K.mul_comm (K.add v b) (K.inv a), ← K.mul_assoc, K.mul_inv a ha, K.one_mul]
        refine ⟨y1, y2, ?_, ?_⟩
        · intro h12
          have h := congrArg (K.mul a) h12
          rw [hay1, hay2] at h
          have : u = v := K.add_left_cancel (by rw [K.add_comm b u, K.add_comm b v]; exact h)
          exact hunev this
        · apply K.mul_left_cancel ha
          rw [K.left_distrib, K.mul_comm a (K.mul b _), K.mul_assoc b, K.mul_comm (K.add y1 y2) a,
              K.left_distrib a y1 y2]
          have hlhs : K.mul a (K.mul a (K.mul y1 y2)) = K.mul (K.mul a y1) (K.mul a y2) := by
            rw [← K.mul_assoc a y1 y2, K.mul_comm a (K.mul (K.mul a y1) y2),
                K.mul_assoc (K.mul a y1) y2 a, K.mul_comm y2 a]
          rw [hlhs, hay1, hay2]
          have hexp : K.mul (K.add u b) (K.add v b)
              = K.add (K.mul u v) (K.add (K.mul b (K.add u v)) (K.mul b b)) := by
            rw [K.right_distrib, K.left_distrib, K.left_distrib, K.left_distrib]
            rw [K.mul_comm u b, K.mul_comm b v, K.mul_comm v b]
            rw [K.add_assoc, K.add_assoc]
          rw [hexp, huv]
          have hd_ac : K.add d (K.mul a c) = K.mul b b :=
            K.sub_add_cancel (K.mul b b) (K.mul a c)
          have hlhs2 :
              K.add (K.add d (K.add (K.mul b (K.add u v)) (K.mul b b))) (K.mul a c)
              = K.add (K.mul b (K.add u v)) (K.add (K.mul b b) (K.mul b b)) := by
            rw [K.add_assoc d, K.add_comm (K.add (K.mul b (K.add u v)) (K.mul b b)) (K.mul a c)]
            rw [← K.add_assoc d (K.mul a c), hd_ac]
            rw [K.add_comm (K.mul b b), K.add_assoc]
          rw [hlhs2]
          have hrhs2 :
              K.add (K.add u b) (K.add v b) = K.add (K.add u v) (K.add b b) := by
            rw [K.add_assoc u b, ← K.add_assoc b v b, K.add_comm b v, K.add_assoc v b b, ← K.add_assoc]
          rw [hrhs2, K.left_distrib b (K.add u v) (K.add b b), K.left_distrib b b b]

end OddFieldGe5

end ErskineCore
