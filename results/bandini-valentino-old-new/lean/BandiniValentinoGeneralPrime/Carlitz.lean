import BandiniValentinoGeneralPrime.Statements
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith

/-!
# Carlitz Power-Sum Lemma and Weighted-Degree Summation Lemma

1. `sum_pow_eq_zero_of_not_dvd`: standard finite-field power-sum vanishing
   $\sum_{a \in \mathbb{F}_q} a^N = 0$ unless $N > 0$ and $(q - 1) \mid N$.
2. `carlitzSum_bound` (Lemma 6.1): for $S_{s,N} = \sum_{\deg f \le s} (-f)^N \in \mathbb{F}_q[t]$,
   if $S_{s,N} \neq 0$ then $(s + 1)(q - 1) \le N$, $(q - 1) \mid N$, and
   $2 \deg_t(S_{s,N}) + s(s + 1)(q - 1) \le 2 s N$.
3. `weighted_eval_sum_deg_le` (Step 7): for any polynomial $Q \in (\mathbb{F}_q[t])[f]$ whose
   monomials $t^a f^b$ satisfy $2 a + b \le W$, if $\sum_{f \in \mathbb{F}_q} Q(f) \neq 0$ then
   $2 \deg_t\big(\sum_{f \in \mathbb{F}_q} Q(f)\big) + (q - 1) \le W$.
-/

namespace BandiniValentinoGeneralPrime

open scoped Polynomial BigOperators

section FiniteFieldPowerSum

/-- In any finite field $F$, `(Fintype.card F : F) = 0`. -/
lemma natCast_card_eq_zero (F : Type*) [Field F] [Fintype F] :
    (Fintype.card F : F) = 0 := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨n, _, hcard⟩ := FiniteField.card F p
  rw [hcard, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow n.ne_zero]

/-- In any finite field $F$ of cardinality $q$, $\sum_{a \in F} a^N = 0$ whenever $N = 0$ or
$(q - 1) \nmid N$. -/
lemma sum_pow_eq_zero_of_not_dvd {F : Type*} [Field F] [Fintype F]
    {N : ℕ} (h : N = 0 ∨ ¬ (Fintype.card F - 1) ∣ N) :
    (∑ a : F, a ^ N) = 0 := by
  classical
  rcases h with rfl | hndvd
  · simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact natCast_card_eq_zero F
  · have hN0 : N ≠ 0 := by
      intro h0
      subst h0
      exact hndvd (dvd_zero _)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hgN : (g : F) ^ N ≠ 1 := by
      intro h1
      have h1u : g ^ N = 1 := Units.ext (by simpa using h1)
      have hdvd : orderOf g ∣ N := orderOf_dvd_of_pow_eq_one h1u
      rw [hord] at hdvd
      exact hndvd hdvd
    have hmul : (g : F) ^ N * (∑ a : F, a ^ N) = ∑ a : F, a ^ N := by
      rw [Finset.mul_sum]
      have hbij : (∑ a : F, (g : F) ^ N * a ^ N) = ∑ a : F, ((g : F) * a) ^ N := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_pow]
      rw [hbij]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : F) g.ne_zero) _ _ (fun _ => rfl)
    have hsub : ((g : F) ^ N - 1) * (∑ a : F, a ^ N) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgN)

lemma card_sub_one_dvd_of_sum_pow_ne_zero {F : Type*} [Field F] [Fintype F]
    {N : ℕ} (h : (∑ a : F, a ^ N) ≠ 0) :
    (Fintype.card F - 1) ∣ N ∧ Fintype.card F - 1 ≤ N := by
  have hnot : ¬ (N = 0 ∨ ¬ (Fintype.card F - 1) ∣ N) := fun hc => h (sum_pow_eq_zero_of_not_dvd hc)
  push Not at hnot
  rcases hnot with ⟨hN0, hdvd⟩
  refine ⟨hdvd, Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd⟩

end FiniteFieldPowerSum

section Carlitz

/-- Helper: `natDegree` of a finite sum is bounded by `D` if every nonzero term has `natDegree ≤ D`. -/
lemma natDegree_sum_le_of_forall_le' {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (D : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ D) :
    (∑ i ∈ s, f i).natDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The Carlitz power sum $S_{s, N} = \sum_{\deg f \le s} (-f)^N \in F[t]$. -/
noncomputable def carlitzSum (F : Type*) [Field F] [Fintype F] (s N : ℕ) : F[X] :=
  ∑ v : Fin (s + 1) → F, (-polyOfVec v) ^ N

lemma polyOfVec_snoc {F : Type*} [Field F] {s : ℕ} (w : Fin (s + 1) → F) (a : F) :
    polyOfVec (Fin.snoc w a) = polyOfVec w + Polynomial.C a * Polynomial.X ^ (s + 1) := by
  unfold polyOfVec
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

lemma carlitzSum_succ {F : Type*} [Field F] [Fintype F] (s N : ℕ) :
    carlitzSum F (s + 1) N =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * (∑ a : F, a ^ k)) *
          Polynomial.X ^ ((s + 1) * k) * carlitzSum F s (N - k) := by
  classical
  unfold carlitzSum
  have heq : (∑ v : Fin (s + 2) → F, (-polyOfVec v) ^ N) =
      ∑ p : (Fin (s + 1) → F) × F, (-polyOfVec (Fin.snoc p.1 p.2)) ^ N := by
    let e : ((Fin (s + 1) → F) × F) ≃ (Fin (s + 2) → F) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun v => (Fin.init v, v (Fin.last (s + 1)))
        left_inv := fun p => by
          ext i
          · simp [Fin.init]
          · simp
        right_inv := fun v => by
          simp }
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  rw [heq, Fintype.sum_prod_type]
  have hterm : ∀ (w : Fin (s + 1) → F) (a : F),
      (-polyOfVec (Fin.snoc w a)) ^ N =
        ∑ k ∈ Finset.range (N + 1),
          Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * a ^ k) *
            Polynomial.X ^ ((s + 1) * k) * (-polyOfVec w) ^ (N - k) := by
    intro w a
    rw [polyOfVec_snoc, neg_add, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (-(Polynomial.C a * Polynomial.X ^ (s + 1))) ^ k =
        Polynomial.C ((-1 : F) ^ k * a ^ k) * Polynomial.X ^ ((s + 1) * k) := by
      have : -(Polynomial.C a * Polynomial.X ^ (s + 1)) =
          Polynomial.C ((-1 : F) * a) * Polynomial.X ^ (s + 1) := by
        simp [Polynomial.C_neg]
      rw [this, mul_pow, ← Polynomial.C_pow, mul_pow, ← pow_mul]
    rw [h1]
    simp only [Polynomial.C_mul, Polynomial.C_eq_natCast]
    ring
  simp_rw [hterm]
  trans (∑ k ∈ Finset.range (N + 1),
    ∑ w : Fin (s + 1) → F, ∑ a : F,
      Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * a ^ k) *
        Polynomial.X ^ ((s + 1) * k) * (-polyOfVec w) ^ (N - k))
  · trans (∑ w : Fin (s + 1) → F, ∑ k ∈ Finset.range (N + 1), ∑ a : F,
      Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * a ^ k) *
        Polynomial.X ^ ((s + 1) * k) * (-polyOfVec w) ^ (N - k))
    · refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hpull : (∑ a : F, Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * a ^ k)) =
        Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * ∑ a : F, a ^ k) := by
      rw [← map_sum (Polynomial.C (R := F)), ← Finset.mul_sum]
    calc
      (∑ w : Fin (s + 1) → F, ∑ a : F,
          Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * a ^ k) *
            Polynomial.X ^ ((s + 1) * k) * (-polyOfVec w) ^ (N - k))
          = ∑ w : Fin (s + 1) → F,
              (∑ a : F, Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * a ^ k)) *
                Polynomial.X ^ ((s + 1) * k) * (-polyOfVec w) ^ (N - k) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
      _ = Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * ∑ a : F, a ^ k) *
            Polynomial.X ^ ((s + 1) * k) * ∑ w : Fin (s + 1) → F, (-polyOfVec w) ^ (N - k) := by
            simp_rw [hpull]
            rw [← Finset.mul_sum]

/-- **Lemma 6.1 (Carlitz):** If `carlitzSum F s N ≠ 0`, then:
1. `(Fintype.card F - 1) ∣ N`,
2. `(s + 1) * (Fintype.card F - 1) ≤ N`, and
3. `2 * (carlitzSum F s N).natDegree + s * (s + 1) * (Fintype.card F - 1) ≤ 2 * s * N`. -/
lemma carlitzSum_bound {F : Type*} [Field F] [Fintype F] (s : ℕ) :
    ∀ N : ℕ, carlitzSum F s N ≠ 0 →
      (Fintype.card F - 1) ∣ N ∧
      (s + 1) * (Fintype.card F - 1) ≤ N ∧
      2 * (carlitzSum F s N).natDegree + s * (s + 1) * (Fintype.card F - 1) ≤ 2 * s * N := by
  induction s with
  | zero =>
    intro N hne
    have hval : carlitzSum F 0 N = Polynomial.C ((-1 : F) ^ N * (∑ a : F, a ^ N)) := by
      unfold carlitzSum
      have heq : (∑ v : Fin 1 → F, (-polyOfVec v) ^ N) = ∑ a : F, (-Polynomial.C a) ^ N := by
        let e : F ≃ (Fin 1 → F) := (Equiv.funUnique (Fin 1) F).symm
        refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
        simp [polyOfVec, e]
      rw [heq]
      have hterm : ∀ a : F, (-Polynomial.C a) ^ N = Polynomial.C ((-1 : F) ^ N * a ^ N) := by
        intro a
        rw [← Polynomial.C_neg, ← Polynomial.C_pow, neg_eq_neg_one_mul, mul_pow]
      simp_rw [hterm, ← map_sum, ← Finset.mul_sum]
    rw [hval] at hne ⊢
    have hsum : (∑ a : F, a ^ N) ≠ 0 := by
      intro h0
      apply hne
      rw [h0, mul_zero, map_zero]
    obtain ⟨hdvd, hle⟩ := card_sub_one_dvd_of_sum_pow_ne_zero hsum
    refine ⟨hdvd, by simpa using hle, ?_⟩
    rw [Polynomial.natDegree_C]
    simp
  | succ s ih =>
    intro N hne
    rw [carlitzSum_succ] at hne ⊢
    set f : ℕ → F[X] := fun k =>
      Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * (∑ a : F, a ^ k)) *
        Polynomial.X ^ ((s + 1) * k) * carlitzSum F s (N - k)
    have hterm_props : ∀ k ∈ Finset.range (N + 1), f k ≠ 0 →
        (Fintype.card F - 1) ∣ N ∧
        (s + 2) * (Fintype.card F - 1) ≤ N ∧
        2 * (f k).natDegree + (s + 1) * (s + 2) * (Fintype.card F - 1) ≤ 2 * (s + 1) * N := by
      intro k hk hfk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsum_ne : (∑ a : F, a ^ k) ≠ 0 := by
        intro h0
        apply hfk
        dsimp only [f]
        rw [h0, mul_zero, map_zero, zero_mul, zero_mul]
      have hcs_ne : carlitzSum F s (N - k) ≠ 0 := by
        intro h0
        apply hfk
        dsimp only [f]
        rw [h0, mul_zero]
      obtain ⟨hdvd_k, hle_k⟩ := card_sub_one_dvd_of_sum_pow_ne_zero hsum_ne
      obtain ⟨hdvd_rem, hle_rem, hdeg_rem⟩ := ih (N - k) hcs_ne
      have hdvd_N : (Fintype.card F - 1) ∣ N := by
        have hadd := dvd_add hdvd_rem hdvd_k
        rwa [Nat.sub_add_cancel hkN] at hadd
      have hle_N : (s + 2) * (Fintype.card F - 1) ≤ N := by
        have : (s + 1) * (Fintype.card F - 1) + (Fintype.card F - 1) ≤ (N - k) + k :=
          Nat.add_le_add hle_rem hle_k
        rw [Nat.sub_add_cancel hkN] at this
        linarith
      have hdeg_fk : (f k).natDegree ≤ (s + 1) * k + (carlitzSum F s (N - k)).natDegree := by
        dsimp only [f]
        calc
          (Polynomial.C _ * Polynomial.X ^ ((s + 1) * k) * carlitzSum F s (N - k)).natDegree
              ≤ (Polynomial.C _ * Polynomial.X ^ ((s + 1) * k)).natDegree +
                  (carlitzSum F s (N - k)).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (Polynomial.C ((Nat.choose N k : F) * (-1 : F) ^ k * ∑ a : F, a ^ k)).natDegree +
                (Polynomial.X ^ ((s + 1) * k) : F[X]).natDegree +
                (carlitzSum F s (N - k)).natDegree :=
                  Nat.add_le_add_right Polynomial.natDegree_mul_le _
          _ = 0 + (s + 1) * k + (carlitzSum F s (N - k)).natDegree := by
                  rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
          _ = (s + 1) * k + (carlitzSum F s (N - k)).natDegree := by omega
      have hdeg_bound :
          2 * (f k).natDegree + (s + 1) * (s + 2) * (Fintype.card F - 1) ≤ 2 * (s + 1) * N := by
        have h1 : 2 * (f k).natDegree ≤ 2 * ((s + 1) * k) + 2 * (carlitzSum F s (N - k)).natDegree := by
          linarith
        have h2 : k + (N - k) = N := Nat.add_sub_of_le hkN
        nlinarith
      exact ⟨hdvd_N, hle_N, hdeg_bound⟩
    have hex : ∃ k ∈ Finset.range (N + 1), f k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero hall)
    obtain ⟨k0, hk0, hfk0⟩ := hex
    obtain ⟨hdvd_N, hle_N, _⟩ := hterm_props k0 hk0 hfk0
    refine ⟨hdvd_N, hle_N, ?_⟩
    set D : ℕ := (2 * (s + 1) * N - (s + 1) * (s + 2) * (Fintype.card F - 1)) / 2
    have h2le : (s + 1) * (s + 2) * (Fintype.card F - 1) ≤ 2 * (s + 1) * N := by nlinarith
    have hD : ∀ k ∈ Finset.range (N + 1), (f k).natDegree ≤ D := by
      intro k hk
      have hk_bound : 2 * (f k).natDegree + (s + 1) * (s + 2) * (Fintype.card F - 1) ≤ 2 * (s + 1) * N := by
        by_cases hfk : f k = 0
        · rw [hfk, Polynomial.natDegree_zero, mul_zero, zero_add]; exact h2le
        · exact (hterm_props k hk hfk).2.2
      dsimp only [D]
      omega
    have hsum_deg : ((Finset.range (N + 1)).sum f).natDegree ≤ D :=
      natDegree_sum_le_of_forall_le' (Finset.range (N + 1)) f D hD
    dsimp only [D] at hsum_deg
    have hmul_eq : (s + 1) * (s + 1 + 1) = (s + 1) * (s + 2) := rfl
    rw [hmul_eq]
    omega

end Carlitz

section WeightedPoly

/-- A polynomial $Q \in (F[t])[f]$ has weighted degree $(2 \deg_t + \deg_f) \le W$ if every nonzero
coefficient $Q_b \in F[t]$ of $f^b$ satisfies $2 \deg_t(Q_b) + b \le W$. -/
def WeightedDegLe {F : Type*} [Field F] (W : ℕ) (Q : Polynomial F[X]) : Prop :=
  ∀ b : ℕ, Q.coeff b ≠ 0 → 2 * (Q.coeff b).natDegree + b ≤ W

lemma WeightedDegLe.zero {F : Type*} [Field F] (W : ℕ) :
    WeightedDegLe W (0 : Polynomial F[X]) := by
  intro b hb
  exact absurd (Polynomial.coeff_zero b) hb

lemma WeightedDegLe.mono {F : Type*} [Field F] {W₁ W₂ : ℕ} {Q : Polynomial F[X]}
    (h : WeightedDegLe W₁ Q) (hle : W₁ ≤ W₂) : WeightedDegLe W₂ Q :=
  fun b hb => le_trans (h b hb) hle

lemma WeightedDegLe.add {F : Type*} [Field F] {W : ℕ} {Q₁ Q₂ : Polynomial F[X]}
    (h₁ : WeightedDegLe W Q₁) (h₂ : WeightedDegLe W Q₂) :
    WeightedDegLe W (Q₁ + Q₂) := by
  intro b hb
  rw [Polynomial.coeff_add] at hb ⊢
  have hdeg : (Q₁.coeff b + Q₂.coeff b).natDegree ≤
      max (Q₁.coeff b).natDegree (Q₂.coeff b).natDegree :=
    Polynomial.natDegree_add_le _ _
  by_cases h1 : Q₁.coeff b = 0
  · rw [h1, zero_add] at hb ⊢
    exact h₂ b hb
  · by_cases h2 : Q₂.coeff b = 0
    · rw [h2, add_zero] at hb ⊢
      exact h₁ b hb
    · have ha := h₁ b h1
      have hb' := h₂ b h2
      rcases max_choice (Q₁.coeff b).natDegree (Q₂.coeff b).natDegree with hm | hm <;> omega

lemma WeightedDegLe.neg {F : Type*} [Field F] {W : ℕ} {Q : Polynomial F[X]}
    (h : WeightedDegLe W Q) : WeightedDegLe W (-Q) := by
  intro b hb
  rw [Polynomial.coeff_neg, neg_ne_zero] at hb
  rw [Polynomial.coeff_neg, Polynomial.natDegree_neg]
  exact h b hb

lemma WeightedDegLe.sub {F : Type*} [Field F] {W : ℕ} {Q₁ Q₂ : Polynomial F[X]}
    (h₁ : WeightedDegLe W Q₁) (h₂ : WeightedDegLe W Q₂) :
    WeightedDegLe W (Q₁ - Q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

lemma WeightedDegLe.C {F : Type*} [Field F] {W : ℕ} {p : F[X]}
    (hp : p ≠ 0 → 2 * p.natDegree ≤ W) :
    WeightedDegLe W (Polynomial.C p) := by
  intro b hb
  rw [Polynomial.coeff_C] at hb ⊢
  split_ifs at hb with h0
  · subst h0
    simp only [↓reduceIte, add_zero]
    exact hp hb
  · exact absurd rfl hb

lemma WeightedDegLe.C_mul_X_pow {F : Type*} [Field F] {W k : ℕ} {p : F[X]}
    (hp : p ≠ 0 → 2 * p.natDegree + k ≤ W) :
    WeightedDegLe W (Polynomial.C p * Polynomial.X ^ k) := by
  intro b hb
  rw [Polynomial.coeff_C_mul_X_pow] at hb ⊢
  split_ifs at hb with hbk
  · subst hbk
    simp only [↓reduceIte]
    exact hp hb
  · exact absurd rfl hb

lemma WeightedDegLe.mul {F : Type*} [Field F] {W₁ W₂ : ℕ} {Q₁ Q₂ : Polynomial F[X]}
    (h₁ : WeightedDegLe W₁ Q₁) (h₂ : WeightedDegLe W₂ Q₂) :
    WeightedDegLe (W₁ + W₂) (Q₁ * Q₂) := by
  intro b hb
  rw [Polynomial.coeff_mul] at hb ⊢
  set g : ℕ × ℕ → F[X] := fun x => Q₁.coeff x.1 * Q₂.coeff x.2
  have hterm : ∀ x ∈ Finset.antidiagonal b, g x ≠ 0 →
      2 * (g x).natDegree + b ≤ W₁ + W₂ := by
    intro x hx hgx
    have hxsum : x.1 + x.2 = b := Finset.mem_antidiagonal.mp hx
    have h1ne : Q₁.coeff x.1 ≠ 0 := left_ne_zero_of_mul hgx
    have h2ne : Q₂.coeff x.2 ≠ 0 := right_ne_zero_of_mul hgx
    have hd1 := h₁ x.1 h1ne
    have hd2 := h₂ x.2 h2ne
    have hmul : (Q₁.coeff x.1 * Q₂.coeff x.2).natDegree ≤
        (Q₁.coeff x.1).natDegree + (Q₂.coeff x.2).natDegree :=
      Polynomial.natDegree_mul_le
    dsimp only [g]
    omega
  have hex : ∃ x ∈ Finset.antidiagonal b, g x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb (Finset.sum_eq_zero hall)
  obtain ⟨x0, hx0, hgx0⟩ := hex
  have hbW : b ≤ W₁ + W₂ := by
    have := hterm x0 hx0 hgx0
    omega
  set D : ℕ := (W₁ + W₂ - b) / 2
  have hD : ∀ x ∈ Finset.antidiagonal b, (g x).natDegree ≤ D := by
    intro x hx
    dsimp only [D]
    by_cases hgx : g x = 0
    · rw [hgx, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have := hterm x hx hgx; omega
  have hsum_deg : ((Finset.antidiagonal b).sum g).natDegree ≤ D :=
    natDegree_sum_le_of_forall_le' (Finset.antidiagonal b) g D hD
  dsimp only [D] at hsum_deg
  omega

lemma WeightedDegLe.pow {F : Type*} [Field F] {W : ℕ} {Q : Polynomial F[X]}
    (h : WeightedDegLe W Q) : ∀ k : ℕ, WeightedDegLe (k * W) (Q ^ k)
  | 0 => by
    simp only [pow_zero, zero_mul]
    intro b hb
    rw [Polynomial.coeff_one] at hb ⊢
    split_ifs at hb with h0
    · subst h0; simp
    · exact absurd rfl hb
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (WeightedDegLe.pow h k).mul h

/-- **Step 7 summation lemma:** If $Q \in (F[t])[f]$ has weighted degree $(2\deg_t + \deg_f) \le W$,
then summing $Q(f)$ over all $f \in F$ kills all terms of $f$-degree $< q - 1$, so whenever the sum
is nonzero, $2 \deg_t\big(\sum_{f \in F} Q(f)\big) + (q - 1) \le W$. -/
lemma weighted_eval_sum_deg_le {F : Type*} [Field F] [Fintype F]
    {W : ℕ} {Q : Polynomial F[X]} (hQ : WeightedDegLe W Q)
    (hne : (∑ f : F, Q.eval (Polynomial.C f)) ≠ 0) :
    2 * (∑ f : F, Q.eval (Polynomial.C f)).natDegree + (Fintype.card F - 1) ≤ W := by
  classical
  have hrewrite : (∑ f : F, Q.eval (Polynomial.C f)) =
      ∑ b ∈ Q.support, Q.coeff b * Polynomial.C (∑ f : F, f ^ b) := by
    have hev : ∀ f : F, Q.eval (Polynomial.C f) =
        ∑ b ∈ Q.support, Q.coeff b * Polynomial.C (f ^ b) := by
      intro f
      rw [Polynomial.eval_eq_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Polynomial.C_pow]
    simp_rw [hev]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← map_sum]
  rw [hrewrite] at hne ⊢
  set g : ℕ → F[X] := fun b => Q.coeff b * Polynomial.C (∑ f : F, f ^ b)
  have hterm : ∀ b ∈ Q.support, g b ≠ 0 →
      2 * (g b).natDegree + (Fintype.card F - 1) ≤ W := by
    intro b hb hgb
    have hqb : Q.coeff b ≠ 0 := Polynomial.mem_support_iff.mp hb
    have hsum : (∑ f : F, f ^ b) ≠ 0 := by
      intro h0
      apply hgb
      dsimp only [g]
      rw [h0, map_zero, mul_zero]
    obtain ⟨_, hle⟩ := card_sub_one_dvd_of_sum_pow_ne_zero hsum
    have hdegQ := hQ b hqb
    have hdeg_g : (g b).natDegree ≤ (Q.coeff b).natDegree := by
      dsimp only [g]
      calc (Q.coeff b * Polynomial.C (∑ f : F, f ^ b)).natDegree
          ≤ (Q.coeff b).natDegree + (Polynomial.C (∑ f : F, f ^ b)).natDegree :=
            Polynomial.natDegree_mul_le
        _ = (Q.coeff b).natDegree := by rw [Polynomial.natDegree_C, add_zero]
    omega
  have hex : ∃ b ∈ Q.support, g b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  obtain ⟨b0, hb0, hgb0⟩ := hex
  have hqW : Fintype.card F - 1 ≤ W := by
    have := hterm b0 hb0 hgb0
    omega
  set D : ℕ := (W - (Fintype.card F - 1)) / 2
  have hD : ∀ b ∈ Q.support, (g b).natDegree ≤ D := by
    intro b hb
    dsimp only [D]
    by_cases hgb : g b = 0
    · rw [hgb, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have := hterm b hb hgb; omega
  have hsum_deg : (Q.support.sum g).natDegree ≤ D :=
    natDegree_sum_le_of_forall_le' Q.support g D hD
  dsimp only [D] at hsum_deg
  omega

end WeightedPoly

end BandiniValentinoGeneralPrime
