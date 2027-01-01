/-
  Core.lean: elementary number theory and finite combinatorics
  (pure Lean 4, no external dependencies).
-/
namespace CDM26

/-- `p` is a prime number. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- `k` is a (positive) power of a prime. -/
def IsPrimePower (k : Nat) : Prop := ∃ p a, IsPrime p ∧ 1 ≤ a ∧ k = p ^ a

/-! ### Primes -/

theorem IsPrime.pos {p : Nat} (h : IsPrime p) : 0 < p := Nat.lt_of_lt_of_le (by decide) h.1

theorem isPrime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl _, fun d hd => ?_⟩
  have h1 := Nat.le_of_dvd (by decide) hd
  have h2 : d ≠ 0 := by
    intro h; subst h; simp at hd
  omega

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have h1 := Nat.le_of_dvd (by decide) hd
  have h2 : d ≠ 0 := by
    intro h; subst h; simp at hd
  have h3 : d ≠ 2 := by
    intro h; subst h; revert hd; decide
  omega

theorem IsPrime.coprime_of_not_dvd {p n : Nat} (hp : IsPrime p) (h : ¬ p ∣ n) :
    Nat.Coprime p n := by
  rcases hp.2 _ (Nat.gcd_dvd_left p n) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p n) h

theorem IsPrime.dvd_of_dvd_pow {p n e : Nat} (hp : IsPrime p) (h : p ∣ n ^ e) : p ∣ n := by
  refine Classical.byContradiction fun hn => ?_
  have h1 : Nat.Coprime p (n ^ e) := Nat.Coprime.pow_right e (hp.coprime_of_not_dvd hn)
  have h2 : p ∣ 1 := h1 ▸ Nat.dvd_gcd (Nat.dvd_refl p) h
  have := Nat.le_of_dvd (by decide) h2
  have := hp.1
  omega

theorem IsPrime.eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h | h
  · have := hp.1; omega
  · exact h

theorem IsPrime.coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ≠ q) :
    Nat.Coprime p q :=
  hp.coprime_of_not_dvd fun hd => h (hp.eq_of_dvd hq hd)

theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : IsPrime n
    · exact ⟨n, h, Nat.dvd_refl n⟩
    · have h2 : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        refine Classical.byContradiction fun hc => h ⟨hn, fun d hd => ?_⟩
        refine Classical.byContradiction fun hc2 => hc ⟨d, hd, ?_, ?_⟩
        · exact fun h => hc2 (Or.inl h)
        · exact fun h => hc2 (Or.inr h)
      obtain ⟨d, hd, h1, h3⟩ := h2
      have h4 := Nat.le_of_dvd (by omega) hd
      have h5 : d ≠ 0 := by
        intro h; subst h; rw [Nat.zero_dvd] at hd; omega
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

/-- Extract the full power of a prime. -/
theorem prime_part {p : Nat} (hp : IsPrime p) :
    ∀ n : Nat, 1 ≤ n → ∃ a r, Nat.Coprime p r ∧ n = p ^ a * r ∧ 1 ≤ r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : p ∣ n
    · obtain ⟨c, hc⟩ := h
      have hp2 := hp.1
      have hc0 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · subst h; simp at hc; omega
        · exact h
      have hlt : c < n := by
        rw [hc]
        have := Nat.mul_le_mul_right c hp2
        omega
      obtain ⟨a, r, h1, h2, h3⟩ := ih c hlt hc0
      refine ⟨a + 1, r, h1, ?_, h3⟩
      rw [hc, h2, Nat.pow_succ, Nat.mul_comm (p ^ a) p, Nat.mul_assoc]
    · exact ⟨0, n, hp.coprime_of_not_dvd h, by simp, hn⟩

theorem prime_part_pos {p n : Nat} (hp : IsPrime p) (hn : 1 ≤ n) (hd : p ∣ n) :
    ∃ a r, 1 ≤ a ∧ Nat.Coprime p r ∧ n = p ^ a * r ∧ 1 ≤ r := by
  obtain ⟨a, r, h1, h2, h3⟩ := prime_part hp n hn
  refine ⟨a, r, ?_, h1, h2, h3⟩
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h
    simp at h2
    subst h2
    have h4 : p ∣ 1 := h1 ▸ Nat.dvd_gcd (Nat.dvd_refl p) hd
    have := Nat.le_of_dvd (by decide) h4
    have := hp.1
    omega
  · exact h

/-- Every `k ≥ 2` that is not a prime power splits as `p ^ a * r` with coprime nontrivial
factors. -/
theorem non_prime_power_split {k : Nat} (hk : 2 ≤ k) (h : ¬ IsPrimePower k) :
    ∃ p a r, IsPrime p ∧ 1 ≤ a ∧ 2 ≤ r ∧ Nat.Coprime p r ∧ k = p ^ a * r := by
  obtain ⟨p, hp, hd⟩ := exists_prime_dvd k hk
  obtain ⟨a, r, ha, hc, he, hr⟩ := prime_part_pos hp (by omega) hd
  refine ⟨p, a, r, hp, ha, ?_, hc, he⟩
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · have : r = 1 := by omega
    subst this
    exact absurd ⟨p, a, hp, ha, by simpa using he⟩ h
  · exact h2

/-- Conversely a coprime splitting excludes prime powers. -/
theorem not_isPrimePower_of_split {p a r : Nat} (hp : IsPrime p) (ha : 1 ≤ a) (hr : 2 ≤ r)
    (hc : Nat.Coprime p r) : ¬ IsPrimePower (p ^ a * r) := by
  rintro ⟨q, b, hq, _, he⟩
  obtain ⟨p2, hp2, hd2⟩ := exists_prime_dvd r hr
  have h1 : p ∣ q ^ b := by
    rw [← he]
    exact Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p ha) (Nat.dvd_mul_right _ _)
  have h2 : p2 ∣ q ^ b := by
    rw [← he]; exact Nat.dvd_trans hd2 (Nat.dvd_mul_left _ _)
  have e1 := hp.eq_of_dvd hq (hp.dvd_of_dvd_pow h1)
  have e2 := hp2.eq_of_dvd hq (hp2.dvd_of_dvd_pow h2)
  have h3 : p ∣ 1 := hc ▸ Nat.dvd_gcd (Nat.dvd_refl p) (e1.trans e2.symm ▸ hd2)
  have := Nat.le_of_dvd (by decide) h3
  have := hp.1
  omega

/-- Swap the distinguished prime of a splitting. -/
theorem split_swap {p a r : Nat} (hp : IsPrime p) (ha : 1 ≤ a) (hr : 2 ≤ r)
    (hc : Nat.Coprime p r) :
    ∃ q b r', IsPrime q ∧ 1 ≤ b ∧ 1 ≤ r' ∧ r = q ^ b * r' ∧ 2 ≤ p ^ a * r' ∧
      Nat.Coprime q (p ^ a * r') ∧ p ^ a * r = q ^ b * (p ^ a * r') := by
  obtain ⟨q, hq, hd⟩ := exists_prime_dvd r hr
  obtain ⟨b, r', hb, hc', he, hr'⟩ := prime_part_pos hq (by omega) hd
  have hpq : q ≠ p := by
    intro h; subst h
    have h3 : q ∣ 1 := hc ▸ Nat.dvd_gcd (Nat.dvd_refl q) hd
    have := Nat.le_of_dvd (by decide) h3
    have := hq.1
    omega
  refine ⟨q, b, r', hq, hb, hr', he, ?_, ?_, ?_⟩
  · have h1 : p ^ 1 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    have h2 := Nat.mul_le_mul h1 hr'
    have := hp.1
    simp at h2
    omega
  · exact Nat.Coprime.mul_right (Nat.Coprime.pow_right a (hq.coprime_of_ne hp hpq)) hc'
  · rw [he, Nat.mul_left_comm]

theorem non_prime_power_split_lt {k : Nat} (hk : 2 ≤ k) (h : ¬ IsPrimePower k) :
    ∃ p a r, IsPrime p ∧ 1 ≤ a ∧ 2 ≤ r ∧ Nat.Coprime p r ∧ k = p ^ a * r ∧ p ^ a < r := by
  obtain ⟨p, a, r, hp, ha, hr, hc, he⟩ := non_prime_power_split hk h
  rcases Nat.lt_or_ge (p ^ a) r with h1 | h1
  · exact ⟨p, a, r, hp, ha, hr, hc, he, h1⟩
  · obtain ⟨q, b, r', hq, hb, hr', hre, h2, hcq, hs⟩ := split_swap hp ha hr hc
    refine ⟨q, b, p ^ a * r', hq, hb, h2, hcq, he.trans hs, ?_⟩
    have h3 : r ≠ p ^ a := by
      intro h3
      have h4 : p ∣ r := h3 ▸ (by simpa using Nat.pow_dvd_pow p ha)
      have h5 : p ∣ 1 := hc ▸ Nat.dvd_gcd (Nat.dvd_refl p) h4
      have := Nat.le_of_dvd (by decide) h5
      have := hp.1
      omega
    have h4 : q ^ b * 1 ≤ q ^ b * r' := Nat.mul_le_mul_left _ hr'
    have h5 : p ^ a * 1 ≤ p ^ a * r' := Nat.mul_le_mul_left _ hr'
    omega

theorem four_le_of_not_isPrimePower {k : Nat} (hk : 2 ≤ k) (h : ¬ IsPrimePower k) : 4 ≤ k := by
  have h2 : k ≠ 2 := fun e => h ⟨2, 1, isPrime_two, by decide, by simpa using e⟩
  have h3 : k ≠ 3 := fun e => h ⟨3, 1, isPrime_three, by decide, by simpa using e⟩
  omega

theorem not_isPrimePower_pow {k s : Nat} (hk : 2 ≤ k) (h : ¬ IsPrimePower k) (hs : 1 ≤ s) :
    ¬ IsPrimePower (k ^ s) := by
  obtain ⟨p, a, r, hp, ha, hr, hc, he⟩ := non_prime_power_split hk h
  rw [he, Nat.mul_pow, ← Nat.pow_mul]
  refine not_isPrimePower_of_split hp (Nat.mul_pos ha hs) ?_ (Nat.Coprime.pow_right s hc)
  have := Nat.pow_le_pow_right (n := r) (by omega) hs
  simp at this
  omega

/-! ### Congruences -/

theorem mod_add_congr {m a b c d : Nat} (h1 : a % m = b % m) (h2 : c % m = d % m) :
    (a + c) % m = (b + d) % m := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

theorem mod_mul_congr {m a b c d : Nat} (h1 : a % m = b % m) (h2 : c % m = d % m) :
    (a * c) % m = (b * d) % m := by
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

theorem mod_of_dvd {m n a b : Nat} (hd : m ∣ n) (h : a % n = b % n) : a % m = b % m := by
  rw [← Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd b hd]

theorem mod_zero_of_dvd {m a b : Nat} (h1 : m ∣ a) (h2 : m ∣ b) : a % m = b % m := by
  rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]

theorem mod_combine {A B a b : Nat} (hc : Nat.Coprime A B) (h1 : a % A = b % A)
    (h2 : a % B = b % B) : a % (A * B) = b % (A * B) := by
  have key : ∀ a b : Nat, a ≤ b → a % A = b % A → a % B = b % B → a % (A * B) = b % (A * B) := by
    intro a b hle h1 h2
    have d1 : A ∣ b - a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h1.symm)
    have d2 : B ∣ b - a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h2.symm)
    obtain ⟨c, hc'⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc d1 d2
    have : b = a + A * B * c := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rcases Nat.le_total a b with h | h
  · exact key a b h h1 h2
  · exact (key b a h h1.symm h2.symm).symm

theorem bezout (a b : Nat) : ∃ x y : Int, (a : Int) * x + b * y = (Nat.gcd a b : Nat) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n hm ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨y - (n / m : Nat) * x, x, ?_⟩
    rw [Nat.gcd_rec, ← h]
    have h1 : (n : Int) = m * (n / m : Nat) + (n % m : Nat) := by
      exact_mod_cast (Nat.div_add_mod n m).symm
    generalize (n / m : Nat) = q at *
    generalize (n % m : Nat) = r at *
    rw [h1]
    grind

/-- Modular inverse. -/
theorem exists_inv {a b : Nat} (hb : 0 < b) (h : Nat.Coprime a b) :
    ∃ y, a * y % b = 1 % b := by
  obtain ⟨x, y, hxy⟩ := bezout a b
  rw [h] at hxy
  refine ⟨(x % b).toNat, ?_⟩
  have hb' : (b : Int) ≠ 0 := by omega
  have h1 : (((x % b).toNat : Nat) : Int) = x % b := Int.toNat_of_nonneg (Int.emod_nonneg _ hb')
  have h2 : ((a * (x % b).toNat % b : Nat) : Int) = ((1 % b : Nat) : Int) := by
    push_cast
    rw [h1, Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]
    have : (a : Int) * x = 1 + b * (-y) := by
      have : (b : Int) * (-y) = - (b * y) := by grind
      simp at hxy
      omega
    rw [this, Int.add_mul_emod_self_left]
  exact_mod_cast h2

/-- Two-modulus Chinese remainder theorem. -/
theorem crt_two {A B : Nat} (hA : 0 < A) (hB : 0 < B) (hc : Nat.Coprime A B) (x y : Nat) :
    ∃ n, n < A * B ∧ n % A = x % A ∧ n % B = y % B := by
  obtain ⟨i, hi⟩ := exists_inv hB hc
  refine ⟨(x + A * (i * (y + (B - 1) * x))) % (A * B), Nat.mod_lt _ (Nat.mul_pos hA hB), ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right A B), Nat.add_mul_mod_self_left]
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left B A), ← Nat.mul_assoc]
    have h1 : (A * i * (y + (B - 1) * x)) % B = (y + (B - 1) * x) % B := by
      have := mod_mul_congr hi (rfl : (y + (B - 1) * x) % B = _)
      simpa using this
    rw [mod_add_congr rfl h1]
    have h2 : x + (y + (B - 1) * x) = y + B * x := by
      obtain ⟨C, rfl⟩ : ∃ C, B = C + 1 := ⟨B - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      grind
    rw [h2, Nat.add_mul_mod_self_left]

/-- Product of the moduli of a system of congruences `(residue, modulus)`. -/
def moduliProd : List (Nat × Nat) → Nat
  | [] => 1
  | c :: l => c.2 * moduliProd l

theorem moduliProd_pos : ∀ l : List (Nat × Nat), (∀ c ∈ l, 0 < c.2) → 0 < moduliProd l
  | [], _ => by simp [moduliProd]
  | c :: l, h => Nat.mul_pos (h c (by simp))
      (moduliProd_pos l fun c' hc' => h c' (by simp [hc']))

theorem dvd_moduliProd : ∀ (l : List (Nat × Nat)) (c), c ∈ l → c.2 ∣ moduliProd l
  | [], _, h => by simp at h
  | d :: l, c, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_moduliProd l c h) (Nat.dvd_mul_left _ _)

theorem coprime_moduliProd (a : Nat) : ∀ l : List (Nat × Nat), (∀ c ∈ l, Nat.Coprime a c.2) →
    Nat.Coprime a (moduliProd l)
  | [], _ => Nat.coprime_one_right a
  | c :: l, h => Nat.Coprime.mul_right (h c (by simp))
      (coprime_moduliProd a l fun c' hc' => h c' (by simp [hc']))

/-- Chinese remainder theorem for a list of `(residue, modulus)` pairs with pairwise coprime
positive moduli. -/
theorem crt_list : ∀ l : List (Nat × Nat), (∀ c ∈ l, 0 < c.2) →
    l.Pairwise (fun c d => Nat.Coprime c.2 d.2) →
    ∃ n, n < moduliProd l ∧ ∀ c ∈ l, n % c.2 = c.1 % c.2
  | [], _, _ => ⟨0, by simp [moduliProd], by simp⟩
  | c :: l, hpos, hpw => by
    rw [List.pairwise_cons] at hpw
    have hpos' : ∀ c' ∈ l, 0 < c'.2 := fun c' hc' => hpos c' (by simp [hc'])
    obtain ⟨n, _, hn⟩ := crt_list l hpos' hpw.2
    obtain ⟨N, hlt, h1, h2⟩ := crt_two (hpos c (by simp)) (moduliProd_pos l hpos')
      (coprime_moduliProd c.2 l hpw.1) c.1 n
    refine ⟨N, hlt, fun c' hc' => ?_⟩
    rcases List.mem_cons.1 hc' with h | h
    · subst h; exact h1
    · rw [← hn c' h]; exact mod_of_dvd (dvd_moduliProd l c' h) h2

/-! ### Finite combinatorics -/

/-- Pigeonhole for sequences with values in a finite list. -/
theorem pigeonhole_list {β : Type} (s : Nat → β) (R : List β) (h : ∀ i, i ≤ R.length → s i ∈ R) :
    ∃ i j, i < j ∧ j < R.length + 1 ∧ s i = s j := by
  refine Classical.byContradiction fun hc => ?_
  have hnd : ((List.range (R.length + 1)).map s).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := R.length + 1))
    intro a b _ hb hab he
    exact hc ⟨a, b, hab, List.mem_range.1 hb, he⟩
  have hsub : ((List.range (R.length + 1)).map s) ⊆ R := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (Nat.le_of_lt_succ (List.mem_range.1 hi))
  have := hnd.length_le_of_subset hsub
  simp at this
  omega

/-- Finite pigeonhole principle: `n + 1` pigeons, `n` holes. -/
theorem pigeonhole_fin (n : Nat) (f : Fin (n + 1) → Fin n) : ∃ i j, i < j ∧ f i = f j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (f 0).2
  obtain ⟨i, j, hij, hj, he⟩ := pigeonhole_list
    (fun i => if h : i < n + 1 then f ⟨i, h⟩ else ⟨0, hn⟩) (List.finRange n)
    (fun i _ => List.mem_finRange _)
  simp only [List.length_finRange] at hj
  refine ⟨⟨i, by omega⟩, ⟨j, hj⟩, hij, ?_⟩
  simpa [hj, show i < n + 1 by omega] using he

/-- Finitely many dependent functions with values in prescribed finite lists. -/
theorem finite_pi : ∀ (r : Nat) (β : Fin r → Type) (R : ∀ i, List (β i)),
    ∃ T : List (∀ i, β i), ∀ f : ∀ i, β i, (∀ i, f i ∈ R i) → f ∈ T
  | 0, _, _ => ⟨[fun i => i.elim0], fun f _ => by
      rw [List.mem_singleton]; funext i; exact i.elim0⟩
  | r + 1, β, R => by
    obtain ⟨T, hT⟩ := finite_pi r (fun i => β i.succ) (fun i => R i.succ)
    refine ⟨(R 0).flatMap fun b => T.map fun g => fun i =>
      Fin.cases (motive := β) b g i, fun f hf => ?_⟩
    rw [List.mem_flatMap]
    refine ⟨f 0, hf 0, List.mem_map.2 ⟨fun i => f i.succ, hT _ fun i => hf i.succ, ?_⟩⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl

/-- Finitely many lists of given length with entries in a finite list. -/
theorem finite_lists {β : Type} (R : List β) : ∀ n : Nat,
    ∃ T : List (List β), ∀ l : List β, l.length = n → (∀ x ∈ l, x ∈ R) → l ∈ T
  | 0 => ⟨[[]], fun l h _ => by simp [List.length_eq_zero_iff.1 h]⟩
  | n + 1 => by
    obtain ⟨T, hT⟩ := finite_lists R n
    refine ⟨R.flatMap fun b => T.map fun l => b :: l, fun l hl hm => ?_⟩
    match l, hl, hm with
    | b :: l, hl, hm =>
      rw [List.mem_flatMap]
      exact ⟨b, hm b (by simp), List.mem_map.2 ⟨l, hT l (by simpa using hl)
        fun x hx => hm x (by simp [hx]), rfl⟩⟩

theorem lt_two_pow (n : Nat) : n < 2 ^ n := Nat.lt_two_pow_self

theorem self_lt_pow {b : Nat} (hb : 2 ≤ b) (n : Nat) : n < b ^ n :=
  Nat.lt_of_lt_of_le (lt_two_pow n) (Nat.pow_le_pow_left hb n)

end CDM26
