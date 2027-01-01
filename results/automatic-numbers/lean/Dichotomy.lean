/-
  Dichotomy.lean: the valuation / low-block dichotomy (Theorem 2) and Theorem 1.
-/
import MasterLemma
namespace CDM26

theorem pow_split (p a q e : Nat) : (p ^ a * q) ^ e = p ^ (a * e) * q ^ e := by
  rw [Nat.mul_pow, ← Nat.pow_mul]

section Steps

variable {α : Type} {s : Nat → α} {p a q m S e0 D W : Nat} {ψ : Nat → Nat → α}

/-- The hypothesis of the dichotomy: `s n` is the value of `ψ` at the valuation and low block of
`Y = D * n + W`, for all `n` with `Y` large and of large valuation. -/
def Agrees (s : Nat → α) (k m S e0 D W : Nat) (ψ : Nat → Nat → α) : Prop :=
  ∀ n, 1 ≤ D * n + W → e0 ≤ v_k k (D * n + W) → k ^ (v_k k (D * n + W) + S) < D * n + W →
    s n = ψ (v_k k (D * n + W) % m)
      ((D * n + W) / k ^ v_k k (D * n + W) % k ^ S)

/-- Evaluate `s` at a point whose residues modulo powers of `p` and `q` are prescribed. -/
theorem Agrees.hit (h : Agrees s (p ^ a * q) m S e0 D W ψ) (hc : Nat.Coprime p q)
    (hk : 2 ≤ p ^ a * q) (hS : 1 ≤ S) {n u e L : Nat} (hu : u < (p ^ a * q) ^ S)
    (hku : ¬ (p ^ a * q) ∣ u) (he : e0 ≤ e) (hL : e + S ≤ L)
    (hbig : (p ^ a * q) ^ L < D * n + W)
    (h1 : (D * n + W) % p ^ (a * (e + S)) = u * (p ^ a * q) ^ e % p ^ (a * (e + S)))
    (h2 : (D * n + W) % q ^ (e + S) = u * (p ^ a * q) ^ e % q ^ (e + S)) :
    s n = ψ (e % m) u := by
  have h3 := mod_combine (Nat.Coprime.pow (a * (e + S)) (e + S) hc) h1 h2
  rw [← pow_split] at h3
  obtain ⟨h4, h5⟩ := v_k_low_block hk hS hu hku h3
  have h6 := h n (by omega) (by omega) (by
    rw [h4]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hL) hbig)
  rw [h5, h4] at h6
  exact h6

theorem two_le_split (hp : IsPrime p) (ha : 1 ≤ a) (hq : 2 ≤ q) :
    2 ≤ p ^ a * q ∧ q < p ^ a * q := by
  have h1 : p ^ 1 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have h2 := hp.1
  simp only [Nat.pow_one] at h1
  have h3 := Nat.mul_le_mul_right q (Nat.le_trans h2 h1)
  omega

/-- Step A. -/
theorem step_A (hs : InG s) (hp : IsPrime p) (ha : 1 ≤ a) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hm : 1 ≤ m) (hS : 1 ≤ S) (hD : Nat.Coprime D (p ^ a * q))
    (h : Agrees s (p ^ a * q) m S e0 D W ψ) {t w : Nat} (ht : t < m)
    (hw : w < (p ^ a * q) ^ S) (hpw : p ^ (a * S) ∣ w) (hkw : ¬ (p ^ a * q) ∣ w) :
    ψ t w = ψ 0 (q ^ S) := by
  obtain ⟨hk, hqk⟩ := two_le_split hp ha hq
  obtain ⟨M, hM⟩ := collision hs hp hq hc D W hD
  obtain ⟨e, he⟩ : ∃ e : Nat → Nat, ∀ μ, e μ = m * e0 + m * (2 * S + 1) * μ := ⟨_, fun _ => rfl⟩
  obtain ⟨i, j, hij, hj, hz⟩ := hM (e M) (fun μ => q ^ S * (p ^ a * q) ^ e μ)
  have hSm : S ≤ m * S := Nat.le_mul_of_pos_left _ hm
  have hem : e0 ≤ m * e0 := Nat.le_mul_of_pos_left _ hm
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = m * S + t := ⟨_, rfl⟩
  have hstep : ∀ x y, x < y → e x + m * (2 * S + 1) ≤ e y := fun x y hxy => by
    have := Nat.mul_le_mul_left (m * (2 * S + 1)) (show x + 1 ≤ y from hxy)
    rw [he, he]
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hG : m * (2 * S + 1) = 2 * (m * S) + m := by grind
  have h1 := hstep i j hij
  have h2 := hstep j M hj
  have hei : e0 ≤ e i := by rw [he]; omega
  obtain ⟨N1, N2, heq, b1, b2, p1, q1, p2, q2⟩ := hz (w * (p ^ a * q) ^ (e i + δ))
  have hqS : q ^ S < (p ^ a * q) ^ S := Nat.pow_lt_pow_left hqk (by omega)
  have hkq : ¬ (p ^ a * q) ∣ q ^ S := fun hd => by
    have h3 : p ∣ q ^ S := Nat.dvd_trans (Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p ha)
      (Nat.dvd_mul_right (p ^ a) q)) hd
    have h4 : p ∣ 1 := (Nat.Coprime.pow_right S hc : Nat.gcd p (q ^ S) = 1) ▸
      Nat.dvd_gcd (Nat.dvd_refl p) h3
    have := Nat.le_of_dvd (by decide) h4
    have := hp.1
    omega
  have pd : ∀ x y, x ≤ y → p ^ (a * x) ∣ p ^ (a * y) := fun x y hxy =>
    Nat.pow_dvd_pow p (Nat.mul_le_mul_left a hxy)
  have qd : ∀ x y, x ≤ y → q ^ x ∣ q ^ y := fun x y hxy => Nat.pow_dvd_pow q hxy
  have r1 : s N1 = ψ (e i % m) (q ^ S) := by
    refine h.hit hc hk hS hqS hkq hei (L := e M) (by omega) b1
      (mod_of_dvd (pd _ _ (by omega)) p1) ?_
    refine (mod_of_dvd (qd (e i + S) (e M) (by omega)) q1).trans (mod_zero_of_dvd ?_ ?_)
    · rw [pow_split]
      exact Nat.dvd_trans (qd _ _ (by omega))
        (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _))
    · rw [pow_split, Nat.pow_add, Nat.mul_comm]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.dvd_mul_left _ _)
  have r2 : s N2 = ψ ((e i + δ) % m) w := by
    refine h.hit hc hk hS hw hkw (by omega) (L := e M) (by omega) b2 ?_
      (mod_of_dvd (qd _ _ (by omega)) q2)
    refine (mod_of_dvd (pd (e i + δ + S) (e M) (by omega)) p2).trans (mod_zero_of_dvd ?_ ?_)
    · rw [pow_split]
      exact Nat.dvd_trans (pd _ _ (by omega))
        (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
    · rw [pow_split, Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      exact Nat.mul_dvd_mul hpw (Nat.dvd_mul_right _ _)
  have m1 : e i % m = 0 := by
    rw [he, Nat.mul_assoc, ← Nat.mul_add, Nat.mul_mod_right]
  have m2 : (e i + δ) % m = t := by
    rw [hδ, ← Nat.add_assoc, he, Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht]
  rw [m1] at r1
  rw [m2] at r2
  rw [← r1, ← r2, heq]

/-- Step B. -/
theorem step_B (hs : InG s) (hp : IsPrime p) (ha : 1 ≤ a) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hm : 1 ≤ m) (hS : 1 ≤ S) (hD : Nat.Coprime D (p ^ a * q))
    (h : Agrees s (p ^ a * q) m S e0 D W ψ) {t u : Nat} (ht : t < m)
    (hu : u < (p ^ a * q) ^ S) (hqu : ¬ q ∣ u) :
    ψ t u = ψ 0 (q ^ S) := by
  obtain ⟨hk, _⟩ := two_le_split hp ha hq
  have hku : ¬ (p ^ a * q) ∣ u := fun hd => hqu (Nat.dvd_trans (Nat.dvd_mul_left _ _) hd)
  obtain ⟨M, hM⟩ := collision hs hp hq hc D W hD
  obtain ⟨e, he⟩ : ∃ e : Nat → Nat, ∀ μ, e μ = m * e0 + m * S * μ + t := ⟨_, fun _ => rfl⟩
  obtain ⟨i, j, hij, hj, hz⟩ := hM (e M) (fun μ => u * (p ^ a * q) ^ e μ)
  have hSm : S ≤ m * S := Nat.le_mul_of_pos_left _ hm
  have hem : e0 ≤ m * e0 := Nat.le_mul_of_pos_left _ hm
  have hstep : ∀ x y, x < y → e x + m * S ≤ e y := fun x y hxy => by
    have := Nat.mul_le_mul_left (m * S) (show x + 1 ≤ y from hxy)
    rw [he, he]
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have h1 := hstep i j hij
  have h2 := hstep j M hj
  have hei : e0 ≤ e i := by rw [he]; omega
  obtain ⟨N1, N2, heq, b1, b2, p1, q1, p2, q2⟩ := hz (u * (p ^ a * q) ^ e i)
  -- the companion block
  obtain ⟨u', hu'lt, hu'p, hu'q⟩ := crt_two (Nat.pow_pos (n := a * S) hp.pos)
    (Nat.pow_pos (n := S) (show 0 < q by omega)) (Nat.Coprime.pow (a * S) S hc) 0 u
  rw [← pow_split] at hu'lt
  have hpu' : p ^ (a * S) ∣ u' := Nat.dvd_of_mod_eq_zero (by rw [hu'p, Nat.zero_mod])
  have hku' : ¬ (p ^ a * q) ∣ u' := fun hd => by
    have h3 : q ∣ u' := Nat.dvd_trans (Nat.dvd_mul_left _ _) hd
    have h4 := mod_of_dvd (show q ∣ q ^ S by simpa using Nat.pow_dvd_pow q hS) hu'q
    rw [Nat.mod_eq_zero_of_dvd h3] at h4
    exact hqu (Nat.dvd_of_mod_eq_zero h4.symm)
  have pd : ∀ x y, x ≤ y → p ^ (a * x) ∣ p ^ (a * y) := fun x y hxy =>
    Nat.pow_dvd_pow p (Nat.mul_le_mul_left a hxy)
  have qd : ∀ x y, x ≤ y → q ^ x ∣ q ^ y := fun x y hxy => Nat.pow_dvd_pow q hxy
  have r1 : s N1 = ψ (e i % m) u :=
    h.hit hc hk hS hu hku hei (L := e M) (by omega) b1
      (mod_of_dvd (pd _ _ (by omega)) p1) (mod_of_dvd (qd _ _ (by omega)) q1)
  have r2 : s N2 = ψ (e i % m) u' := by
    refine h.hit hc hk hS hu'lt hku' hei (L := e M) (by omega) b2 ?_ ?_
    · refine (mod_of_dvd (pd (e i + S) (e M) (by omega)) p2).trans (mod_zero_of_dvd ?_ ?_)
      · rw [pow_split]
        exact Nat.dvd_trans (pd _ _ (by omega))
          (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
      · rw [pow_split, Nat.mul_add, Nat.pow_add, Nat.mul_comm]
        exact Nat.mul_dvd_mul hpu' (Nat.dvd_mul_right _ _)
    · refine (mod_of_dvd (qd (e i + S) (e M) (by omega)) q2).trans ?_
      have h5 : ∀ v, v * (p ^ a * q) ^ e i % q ^ (e i + S)
          = q ^ e i * (v * p ^ (a * e i) % q ^ S) := fun v => by
        rw [pow_split, Nat.pow_add, ← Nat.mul_mod_mul_left]
        congr 1
        rw [← Nat.mul_assoc, Nat.mul_comm]
      rw [h5, h5, mod_mul_congr hu'q rfl]
  have m1 : e i % m = t := by
    rw [he, Nat.mul_assoc, ← Nat.mul_add, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  rw [m1] at r1 r2
  rw [← r1, heq, r2]
  exact step_A hs hp ha hq hc hm hS hD h ht hu'lt hpu' hku'

/-- The dichotomy along an affine image `D * n + W` with `D` coprime to `k`. -/
theorem dichotomy_affine {k : Nat} (hk : 2 ≤ k) (hpp : ¬ IsPrimePower k) (hs : InG s)
    (hm : 1 ≤ m) (hS : 1 ≤ S) (hD : Nat.Coprime D k) (h : Agrees s k m S e0 D W ψ)
    {t t' u u' : Nat} (ht : t < m) (ht' : t' < m) (hu : u < k ^ S) (hku : ¬ k ∣ u)
    (hu' : u' < k ^ S) (hku' : ¬ k ∣ u') : ψ t u = ψ t' u' := by
  obtain ⟨p, a, q, hp, ha, hq, hc, rfl⟩ := non_prime_power_split hk hpp
  obtain ⟨p2, b, q', hp2, hb, hq', hqe, hq2, hc2, hsw⟩ := split_swap hp ha hq hc
  have h' : Agrees s (p2 ^ b * (p ^ a * q')) m S e0 D W ψ := hsw ▸ h
  have hD' : Nat.Coprime D (p2 ^ b * (p ^ a * q')) := hsw ▸ hD
  have one_lt : 1 < (p ^ a * q) ^ S := Nat.one_lt_pow (by omega) (by omega)
  have ndvd1 : ∀ x, 2 ≤ x → ¬ x ∣ 1 := fun x hx hd => by
    have := Nat.le_of_dvd (by decide) hd; omega
  have key : ∀ t u, t < m → u < (p ^ a * q) ^ S → ¬ (p ^ a * q) ∣ u → ψ t u = ψ 0 1 := by
    intro t u ht hu hku
    by_cases h1 : q ∣ u
    · have h2 : ¬ (p ^ a * q') ∣ u := by
        intro h3
        have h4 : p ^ a ∣ u := Nat.dvd_trans (Nat.dvd_mul_right _ _) h3
        exact hku (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left a hc) h4 h1)
      rw [step_B hs hp2 hb hq2 hc2 hm hS hD' h' ht (hsw ▸ hu) h2,
        step_B hs hp2 hb hq2 hc2 hm hS hD' h' hm (hsw ▸ one_lt) (ndvd1 _ hq2)]
    · rw [step_B hs hp ha hq hc hm hS hD h ht hu h1,
        step_B hs hp ha hq hc hm hS hD h hm one_lt (ndvd1 _ hq)]
  rw [key t u ht hu hku, key t' u' ht' hu' hku']

end Steps

/-- **Theorem 2** (valuation / low-block dichotomy). If `k ≥ 2` is not a prime power and
`s ∈ 𝒢` agrees with `ψ (v_k n mod m, (n / k ^ v_k n) mod k ^ S)` for all `n ≥ 1` with
`v_k n ≥ e0` and `n > k ^ (v_k n + S)`, then `ψ` is constant on its domain
`{0, …, m - 1} × {u < k ^ S : k ∤ u}`. -/
theorem theorem2_valuation_low_suffix_dichotomy {α : Type} {k m S e0 : Nat} (hk : 2 ≤ k)
    (hpp : ¬ IsPrimePower k) (hm : 1 ≤ m) (hS : 1 ≤ S) (ψ : Nat → Nat → α) {s : Nat → α}
    (hs : InG s)
    (h : ∀ n, 1 ≤ n → e0 ≤ v_k k n → k ^ (v_k k n + S) < n →
      s n = ψ (v_k k n % m) (n / k ^ v_k k n % k ^ S)) :
    ∀ t t' u u', t < m → t' < m → u < k ^ S → ¬ k ∣ u → u' < k ^ S → ¬ k ∣ u' →
      ψ t u = ψ t' u' := by
  intro t t' u u' ht ht' hu hku hu' hku'
  refine dichotomy_affine (D := 1) (W := 0) (e0 := e0) hk hpp hs hm hS (Nat.coprime_one_left k)
    ?_ ht ht' hu hku hu' hku'
  intro n
  simp only [Nat.one_mul, Nat.add_zero]
  exact h n

/-! ### Theorem 1 -/

/-- `f_k n = 1` iff the least significant nonzero base-`k` digit of `n ≥ 1` is `1`. -/
def f_k (k n : Nat) : Fin 2 := if n = 0 then 0 else if d_k k n = 1 then 1 else 0

/-- The 2-state automaton: digit `0` keeps the state, digit `1` moves to state `1`, every other
digit moves to state `0`; the output is the state. -/
def witnessDfao (k : Nat) : MsdDfao k (Fin 2) where
  states := 2
  init := 0
  trans := fun q d => if d.val = 0 then q else if d.val = 1 then 1 else 0
  out := fun q => q
  init_zero := fun _ => rfl

theorem f_k_of_digit {k t d : Nat} (hd : 1 ≤ d) (hdk : d < k) :
    f_k k (k * t + d) = if d = 1 then 1 else 0 := by
  have h1 : ¬ k ∣ k * t + d := fun h => by
    have := Nat.le_of_dvd hd ((Nat.dvd_add_right (Nat.dvd_mul_right k t)).1 h)
    omega
  have h2 : k * t + d ≠ 0 := by omega
  simp only [f_k, h2, ite_false, d_k, v_k_of_not_dvd h1, Nat.pow_zero, Nat.div_one,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hdk]

theorem f_k_mul {k c : Nat} (hk : 2 ≤ k) : f_k k (k * c) = f_k k c := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h; rfl
  · have h1 : k * c ≠ 0 := by
      have := Nat.mul_pos (show 0 < k by omega) h
      omega
    have h2 : c ≠ 0 := by omega
    simp only [f_k, h1, h2, ite_false, d_k, v_k_mul hk h]
    rw [Nat.pow_succ, Nat.mul_comm (k ^ _) k, Nat.mul_div_mul_left _ _ (by omega)]
    rfl

/-- The automaton computes `f_k`. -/
theorem witnessDfao_eval {k : Nat} (hk : 2 ≤ k) : (witnessDfao k).eval hk = f_k k := by
  funext n
  show (witnessDfao k).run hk (witnessDfao k).init (toDigits k n) = f_k k n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [toDigits_zero]; rfl
    · rw [MsdDfao.run_step, ih _ (Nat.div_lt_self h (by omega))]
      show (if n % k = 0 then f_k k (n / k) else if n % k = 1 then 1 else 0) = f_k k n
      have h1 := Nat.div_add_mod n k
      by_cases h0 : n % k = 0
      · rw [ite_eq_left h0, ← f_k_mul hk]
        congr 1
        omega
      · rw [ite_eq_right h0]
        conv => rhs; rw [← h1]
        exact (f_k_of_digit (by omega) (Nat.mod_lt _ (by omega))).symm

theorem f_k_isAuto {k : Nat} (hk : 2 ≤ k) : IsAuto k (f_k k) :=
  witnessDfao_eval hk ▸ msdDfao_isAuto hk (witnessDfao k)

/-- **Theorem 1**, sequence form. -/
theorem theorem1_nonprime_witness_not_in_G {k : Nat} (hk : 2 ≤ k) (hpp : ¬ IsPrimePower k) :
    ¬ InG (f_k k) := by
  intro hs
  have hk4 := four_le_of_not_isPrimePower hk hpp
  have h := theorem2_valuation_low_suffix_dichotomy (m := 1) (S := 1) (e0 := 0) hk hpp
    (Nat.le_refl 1) (Nat.le_refl 1) (fun _ u => if u = 1 then (1 : Fin 2) else 0) hs (by
      intro n hn _ _
      have : n ≠ 0 := by omega
      simp only [f_k, this, ite_false, d_k, Nat.pow_one]
      rfl) 0 0 1 2 (by decide) (by decide)
    (by simp; omega) (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    (by simp; omega) (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  revert h
  decide

/-- Positive control: the hypothesis of Theorem 1 is necessary. For every prime power `k` the
witness `f_k` does belong to `𝒢`. -/
theorem theorem1_prime_power_witness_in_G {k : Nat} (hpp : IsPrimePower k) : InG (f_k k) := by
  obtain ⟨p, a, hp, ha, rfl⟩ := hpp
  have h1 : p ^ 1 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have h2 := hp.1
  rw [Nat.pow_one] at h1
  exact (isAuto_of_pow hp.1 ha (f_k_isAuto (Nat.le_trans h2 h1))).inG hp

/-- The simplest instance of the positive control. -/
theorem f_2_in_G : InG (f_k 2) :=
  theorem1_prime_power_witness_in_G ⟨2, 1, isPrime_two, Nat.le_refl 1, rfl⟩

/-- **Theorem 1**, real-number form: the base-`b` real with digits `f_k` has no digit sequence
in `𝒢`. -/
theorem theorem1_not_in_RbG {k b : Nat} (hk : 2 ≤ k) (hpp : ¬ IsPrimePower k) (hb : 2 ≤ b) :
    ∀ a' : Nat → Nat, InG a' → (∀ t, a' t < b) →
      ¬ SameBaseReal b (fun t => (f_k k t).val) a' := by
  intro a' hG hlt hsame
  have hk4 := four_le_of_not_isPrimePower hk hpp
  have hge : ∀ N, N ≤ k * N := fun N => Nat.le_mul_of_pos_left _ (by omega)
  have f1 : ∀ N, (f_k k (k * N + 1)).val = 1 := fun N => by
    rw [f_k_of_digit (Nat.le_refl 1) (by omega)]; rfl
  have f2 : ∀ N, (f_k k (k * N + 2)).val = 0 := fun N => by
    rw [f_k_of_digit (by decide) (by omega)]; rfl
  have heq := sameBaseReal_eq_of_not_eventually_const hb
    (fun t => ⟨Nat.lt_of_lt_of_le (f_k k t).2 hb, hlt t⟩) hsame
    (fun N => ⟨k * N + 1, by have := hge N; omega, by show (f_k k _).val ≠ 0; rw [f1]; decide⟩)
    (fun N => ⟨k * N + 2, by have := hge N; omega, by
      show (f_k k _).val ≠ b - 1; rw [f2]; omega⟩)
  refine theorem1_nonprime_witness_not_in_G hk hpp
    ((hG.map fun x => if x = 1 then (1 : Fin 2) else 0).congr fun n => ?_)
  rw [← heq n]
  show f_k k n = if (f_k k n).val = 1 then 1 else 0
  generalize f_k k n = y
  revert y
  decide

/-- **Theorem 1**, characterization: every `k`-automatic base-`b` real is a base-`b` real with
digits in `𝒢` if and only if `k` is a prime power. -/
theorem theorem1_iff_prime_power {k b : Nat} (hk : 2 ≤ k) (hb : 2 ≤ b) :
    (∀ a : Nat → Nat, (∀ t, a t < b) → IsAuto k a →
      ∃ a', InG a' ∧ (∀ t, a' t < b) ∧ SameBaseReal b a a') ↔ IsPrimePower k := by
  constructor
  · intro h
    refine Classical.byContradiction fun hpp => ?_
    obtain ⟨a', h1, h2, h3⟩ := h (fun t => (f_k k t).val)
      (fun t => Nat.lt_of_lt_of_le (f_k k t).2 hb) ((f_k_isAuto hk).map _)
    exact theorem1_not_in_RbG hk hpp hb a' h1 h2 h3
  · rintro ⟨p, e, hp, he, rfl⟩ a ha hauto
    exact ⟨a, (isAuto_of_pow hp.1 he hauto).inG hp, ha, sameBaseReal_refl (by omega) a⟩

end CDM26
