import Hks.Defs

/-! `Inputs.noSplit`. -/

namespace HKS.Proof
open HKS

theorem N1_commCount :
    ∀ r t : W, r ++ t = t ++ r → ∀ l, r.count l * t.length = t.count l * r.length := by
  have key : ∀ n : ℕ, ∀ r t : W, r.length + t.length ≤ n → r ++ t = t ++ r →
      ∀ l, r.count l * t.length = t.count l * r.length := by
    intro n
    induction n with
    | zero =>
      intro r t hn _ l
      have h1 : r = [] := List.length_eq_zero_iff.1 (by omega)
      have h2 : t = [] := List.length_eq_zero_iff.1 (by omega)
      simp [h1, h2]
    | succ n ih =>
      intro r t hn hc l
      by_cases hr : r = []
      · simp [hr]
      by_cases ht : t = []
      · simp [ht]
      have pr := List.length_pos_iff.2 hr
      have pt := List.length_pos_iff.2 ht
      rcases List.append_eq_append_iff.1 hc with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
      · -- t = r ++ q
        subst h1
        have hc' : r ++ q = q ++ r := by simpa using hc
        have := ih r q (by simp at hn; omega) hc' l
        simp only [List.count_append, List.length_append]
        nlinarith
      · subst h1
        have hc' : t ++ q = q ++ t := by simpa using hc.symm
        have := ih t q (by simp at hn; omega) hc' l
        simp only [List.count_append, List.length_append]
        nlinarith
  intro r t hc l
  exact key _ r t le_rfl hc l

theorem count_h (v : List Y) :
    (v.flatMap h).count .i = 5 * v.count .i + 2 * v.count .j + 2 * v.count .a + 2 * v.count .b ∧
    (v.flatMap h).count .j = 2 * v.count .i + 5 * v.count .j + 2 * v.count .a + 3 * v.count .b ∧
    (v.flatMap h).count .a = 10 * v.count .i ∧ (v.flatMap h).count .b = 8 * v.count .j := by
  induction v with
  | nil => simp
  | cons l v ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have c1 : ∀ m : Y, (h l).count m = (h l).count m := fun _ => rfl
    simp only [List.flatMap_cons, List.count_append, h1, h2, h3, h4]
    cases l <;> simp [h] <;> omega

theorem count_e (v : List Y) :
    (v.flatMap e).count .z = v.count .i ∧ (v.flatMap e).count .o = v.count .j ∧
    (v.flatMap e).count .u = 2 * v.count .a ∧
    (v.flatMap e).count .v = 2 * v.count .a + v.count .b ∧
    (v.flatMap e).count .d = 2 * v.count .b := by
  induction v with
  | nil => simp
  | cons l v ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only [List.flatMap_cons, List.count_append, h1, h2, h3, h4, h5]
    cases l <;> simp [e, A, B] <;> omega

/-- The four symbol counts of `h^n(01)`. -/
def pair (n : ℕ) : List Y := it h n .i ++ it h n .j

theorem pair_succ (n : ℕ) : pair (n + 1) = (pair n).flatMap h := by
  simp [pair, iterSucc]

theorem PQ_eq (n : ℕ) : P n ++ Q n = (pair n).flatMap e := by simp [pair, P, Q, block]

theorem pair_odd (n : ℕ) : (pair n).count .i % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pair_succ, (count_h _).1]; omega

theorem pair_five (n : ℕ) : (pair n).count .a % 5 = 0 ∧
    ¬((pair n).count .i % 5 = 0 ∧ (pair n).count .j % 5 = 0 ∧ (pair n).count .b % 5 = 0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := count_h (pair n)
    rw [pair_succ, h1, h2, h3, h4]; omega

theorem pair_other (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (n : ℕ) :
    ¬(p ∣ (pair n).count .i ∧ p ∣ (pair n).count .j ∧ p ∣ (pair n).count .a ∧
      p ∣ (pair n).count .b) := by
  have c2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).2 h2
  have c5 : p.Coprime 5 := (Nat.coprime_primes hp Nat.prime_five).2 h5
  induction n with
  | zero =>
    rintro ⟨h1, -⟩
    have : (pair 0).count .i = 1 := by decide
    rw [this] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  | succ n ih =>
    rintro ⟨d1, d2, d3, d4⟩
    obtain ⟨e1, e2, e3, e4⟩ := count_h (pair n)
    rw [pair_succ] at d1 d2 d3 d4
    rw [e1] at d1; rw [e2] at d2; rw [e3] at d3; rw [e4] at d4
    have hi : p ∣ (pair n).count .i :=
      (Nat.Coprime.mul_right c2 c5 : p.Coprime (2 * 5)).dvd_of_dvd_mul_left d3
    have hj : p ∣ (pair n).count .j :=
      (Nat.Coprime.pow_right 3 c2 : p.Coprime (2 ^ 3)).dvd_of_dvd_mul_left d4
    have f1 : p ∣ 2 * (pair n).count .a + 2 * (pair n).count .b := by
      have := (Nat.dvd_add_right (Dvd.dvd.mul_left hi 5 |>.add (Dvd.dvd.mul_left hj 2))).1
        (by rw [← add_assoc]; exact d1 :
          p ∣ (5 * (pair n).count .i + 2 * (pair n).count .j) +
            (2 * (pair n).count .a + 2 * (pair n).count .b))
      exact this
    have f2 : p ∣ 2 * (pair n).count .a + 3 * (pair n).count .b := by
      have := (Nat.dvd_add_right (Dvd.dvd.mul_left hi 2 |>.add (Dvd.dvd.mul_left hj 5))).1
        (by rw [← add_assoc]; exact d2 :
          p ∣ (2 * (pair n).count .i + 5 * (pair n).count .j) +
            (2 * (pair n).count .a + 3 * (pair n).count .b))
      exact this
    have hb : p ∣ (pair n).count .b := by
      have := Nat.dvd_sub f2 f1
      have q : 2 * (pair n).count .a + 3 * (pair n).count .b -
        (2 * (pair n).count .a + 2 * (pair n).count .b) = (pair n).count .b := by omega
      rwa [q] at this
    have ha : p ∣ (pair n).count .a := by
      have := (Nat.dvd_add_left (Dvd.dvd.mul_left hb 2)).1 f1
      exact c2.dvd_of_dvd_mul_left this
    exact ih ⟨hi, hj, ha, hb⟩

theorem N2_coprime : ∀ n q : ℕ, (∀ l : X, q ∣ (P n ++ Q n).count l) → q = 1 := by
  intro n q hq
  by_contra hne
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hne
  have H : ∀ l : X, p ∣ ((pair n).flatMap e).count l := by
    intro l; rw [← PQ_eq]; exact hpq.trans (hq l)
  obtain ⟨e1, e2, e3, e4, e5⟩ := count_e (pair n)
  have h1 := H .z; have h2 := H .o; have h3 := H .u; have h5 := H .d
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e5] at h5
  by_cases p2 : p = 2
  · subst p2; have := pair_odd n; omega
  have c2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).2 p2
  have h3' := c2.dvd_of_dvd_mul_left h3
  have h5' := c2.dvd_of_dvd_mul_left h5
  by_cases p5 : p = 5
  · subst p5; have := (pair_five n).2; omega
  exact pair_other p hp p2 p5 n ⟨h1, h2, h3', h5'⟩

theorem N3_noSplit :
    ∀ n (r t : W), P n ++ Q n = r ++ t → r ++ t = t ++ r → r = [] ∨ t = [] := by
  intro n r t hs hc
  by_contra hne
  push Not at hne
  have pr := List.length_pos_iff.2 hne.1
  have pt := List.length_pos_iff.2 hne.2
  let L := r.length + t.length
  let g := Nat.gcd r.length L
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ pr
  have cop : Nat.Coprime (r.length / g) (L / g) := Nat.coprime_div_gcd_div_gcd gpos
  have gr : g ∣ r.length := Nat.gcd_dvd_left _ _
  have gL : g ∣ L := Nat.gcd_dvd_right _ _
  have one := N2_coprime n (L / g) (by
    intro l
    have h1 := N1_commCount r t hc l
    have h2 : (P n ++ Q n).count l * r.length = r.count l * L := by
      rw [hs, List.count_append]
      simp only [L]; nlinarith
    obtain ⟨a, ha⟩ := gr
    obtain ⟨b, hb⟩ := gL
    have ea : r.length / g = a := by rw [ha]; exact Nat.mul_div_cancel_left _ gpos
    have eb : L / g = b := by rw [hb]; exact Nat.mul_div_cancel_left _ gpos
    rw [ea, eb] at cop
    rw [eb]
    have h3 : (P n ++ Q n).count l * a = r.count l * b := by
      apply Nat.eq_of_mul_eq_mul_left gpos
      calc g * ((P n ++ Q n).count l * a) = (P n ++ Q n).count l * (g * a) := by ring
        _ = r.count l * (g * b) := by rw [← ha, ← hb]; exact h2
        _ = _ := by ring
    exact cop.symm.dvd_of_dvd_mul_right ⟨r.count l, by rw [h3]; ring⟩)
  have : L = g := by
    obtain ⟨b, hb⟩ := gL
    rw [hb, Nat.mul_div_cancel_left _ gpos] at one
    rw [hb, one, mul_one]
  have : L ≤ r.length := by rw [this]; exact Nat.le_of_dvd pr gr
  simp only [L] at this
  omega

end HKS.Proof
