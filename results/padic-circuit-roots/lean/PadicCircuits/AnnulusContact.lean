import PadicCircuits.AnnulusPower
import PadicCircuits.Binomial
import PadicCircuits.Moments
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The finite occupied-depth criterion for a two-sided circuit product. -/

namespace LocalFewnomial

variable {p m : ℕ} [Fact p.Prime]

/-- A side and a positive degree, indexed from zero, determine one divided moment.
Unused node slots have weight zero. -/
noncomputable def sideMoment (x : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (j : Bool × ℕ) : ℚ_[p] :=
  (∑ i : Fin m, (e (j.1, i) : ℚ_[p]) * x (j.1, i) ^ (j.2 + 1)) /
    ((j.2 + 1 : ℕ) : ℚ_[p])

/-- Splitting by the two sides before taking norms retains cancellation
within each signed degree. -/
theorem normalizedPowerSum_eq_side_moments (x : Bool × Fin m → ℚ_[p])
    (e : Bool × Fin m → ℤ) (M : ℕ) (hM : 0 < M) :
    normalizedPowerSum Finset.univ x e M =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range M,
        sideMoment x e j * ((M - 1).choose j.2 : ℚ_[p]) := by
  calc
    _ = ∑ i, (e i : ℚ_[p]) * (((1 + x i) ^ M - 1) / (M : ℚ_[p])) := by
      simp only [normalizedPowerSum, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ = ∑ k ∈ Finset.range M, (∑ i, (e i : ℚ_[p]) * x i ^ (k + 1)) *
          (((M - 1).choose k : ℚ_[p]) / ((k + 1 : ℕ) : ℚ_[p])) :=
      weighted_normalized_binomial Finset.univ (fun i ↦ (e i : ℚ_[p])) x M hM
    _ = _ := by
      rw [Finset.sum_product_right]
      apply Finset.sum_congr rfl
      intro k _
      rw [Fintype.sum_prod_type]
      simp only [sideMoment, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- A positive power can simultaneously include every prescribed index and
make the normalized product error smaller than any observed nonzero norm. -/
private theorem exists_prime_power_for_contact (p : ℕ) [hp : Fact p.Prime]
    (cut : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ N : ℕ, cut ≤ p ^ N ∧
      ‖((p ^ N : ℕ) : ℚ_[p])‖ * ‖(p : ℚ_[p])‖ ^ 2 < A := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hA (Padic.norm_p_lt_one (p := p))
  refine ⟨n + cut, ?_, ?_⟩
  · exact (Nat.le_add_left _ _).trans (Nat.lt_pow_self hp.out.one_lt).le
  · calc
      _ = ‖(p : ℚ_[p])‖ ^ n * ‖(p : ℚ_[p])‖ ^ (cut + 2) := by
        rw [show (((p ^ (n + cut) : ℕ) : ℚ_[p])) = (p : ℚ_[p]) ^ (n + cut) from
          Nat.cast_pow p (n + cut), norm_pow, pow_add, pow_add, mul_assoc]
      _ ≤ ‖(p : ℚ_[p])‖ ^ n := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)
      _ < A := hn

/-- At a circuit root a unique largest nonzero moment among the first
twice the node count on each side gives exactly the norm of the constant
minus one. The full tail is controlled by the moment recurrence. -/
theorem norm_constant_of_unique_initial_moment (hp : 2 < p)
    (node : Bool × Fin m → ℤ_[p]) (e : Bool × Fin m → ℤ) (C : ℚ_[p])
    (j : Bool × ℕ) (hj : j.2 < 2 * m)
    (x : Bool × Fin m → ℚ_[p])
    (hx : ∀ i, x i = (p : ℚ_[p]) * PadicInt.Coe.ringHom (node i))
    (hroot : C * (∏ i, (1 + x i) ^ e i) = 1)
    (hpos : 0 < ‖sideMoment x e j‖)
    (hunique : ∀ k : Bool × ℕ, k.2 < 2 * m → k ≠ j →
      ‖sideMoment x e k‖ < ‖sideMoment x e j‖) :
    ‖C - 1‖ = ‖sideMoment x e j‖ := by
  let A := ‖sideMoment x e j‖
  have hinit (i : Bool × ℕ) (hi : i.2 < 2 * m) : ‖sideMoment x e i‖ ≤ A := by
    by_cases he : i = j
    · rw [he]
    · exact (hunique i hi he).le
  have hfirst (b : Bool) (k : Fin m) :
      ‖∑ i : Fin m, (e (b, i) : ℚ_[p]) *
        ((p : ℚ_[p]) * PadicInt.Coe.ringHom (node (b, i))) ^ (k.val + 1)‖ ≤ A := by
    simp only [← hx]
    let S := ∑ i : Fin m, (e (b, i) : ℚ_[p]) * x (b, i) ^ (k.val + 1)
    let d : ℚ_[p] := ((k.val + 1 : ℕ) : ℚ_[p])
    have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hdle : ‖d‖ ≤ 1 := by
      exact_mod_cast Padic.norm_int_le_one (p := p) ((k.val + 1 : ℕ) : ℤ)
    calc
      ‖S‖ = ‖S / d‖ * ‖d‖ := by rw [← norm_mul, div_mul_cancel₀ _ hd]
      _ ≤ ‖S / d‖ := mul_le_of_le_one_right (norm_nonneg _) hdle
      _ ≤ A := hinit (b, k.val) (by have := k.isLt; dsimp; omega)
  have htail (i : Bool × ℕ) (hi : 2 * m ≤ i.2) : ‖sideMoment x e i‖ < A := by
    simpa only [sideMoment, hx] using
      padic_divided_moment_cutoff (fun k ↦ node (i.1, k)) (fun k ↦ (e (i.1, k) : ℚ_[p]))
        i.2 (by omega) A hpos (hfirst i.1)
  obtain ⟨N, hcut, herr⟩ := exists_prime_power_for_contact p (2 * m) hpos
  let M := p ^ N
  let S := (Finset.univ : Finset Bool) ×ˢ Finset.range M
  let B (i : Bool × ℕ) := sideMoment x e i * ((M - 1).choose i.2 : ℚ_[p])
  have hM : 0 < M := pow_pos (Fact.out : p.Prime).pos _
  have hjmem : j ∈ S := Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hj.trans_le hcut)⟩
  have hcoeff (i : Bool × ℕ) (hi : i ∈ S) : ‖B i‖ = ‖sideMoment x e i‖ := by
    have hik := Finset.mem_range.mp (Finset.mem_product.mp hi).2
    have hunit : ‖((M - 1).choose i.2 : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
          (not_dvd_choose_before_prime_power (Fact.out : p.Prime) N i.2 hik))
    simp only [B, norm_mul, hunit, mul_one]
  have heval : ‖normalizedPowerSum Finset.univ x e M‖ = A := by
    apply norm_observation_of_unique_moment S (sideMoment x e) B j hjmem
    · rw [show normalizedPowerSum Finset.univ x e M = ∑ i ∈ S, B i from
            normalizedPowerSum_eq_side_moments x e M hM, sub_self, norm_zero]
      exact hpos
    · exact hcoeff
    · intro k _ hne
      by_cases hk : k.2 < 2 * m
      · exact hunique k hk hne
      · exact htail k (Nat.le_of_not_gt hk)
  have hsmall (i : Bool × Fin m) (_ : i ∈ (Finset.univ : Finset (Bool × Fin m))) :
      ‖x i‖ ≤ ‖(p : ℚ_[p])‖ := by
    rw [hx, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  exact (norm_constant_of_root_of_large_power_sum hp Finset.univ x e hsmall M hM C hroot
    (heval ▸ herr)).trans heval

/-- Every root either meets the norm of the constant or has a second
signed degree attaining the same maximum. This uses the actual principal
unit increments as input; no condition on moments past degree `2*m` is needed. -/
theorem constant_contact_or_repeated_maximum (hp : 2 < p)
    (x : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (hsmall : ∀ i, ‖x i‖ ≤ ‖(p : ℚ_[p])‖)
    (C : ℚ_[p]) (hroot : C * (∏ i, (1 + x i) ^ e i) = 1)
    (j : Bool × ℕ) (hj : j.2 < 2 * m) (hpos : 0 < ‖sideMoment x e j‖)
    (hmax : ∀ k : Bool × ℕ, k.2 < 2 * m → ‖sideMoment x e k‖ ≤ ‖sideMoment x e j‖) :
    ‖C - 1‖ = ‖sideMoment x e j‖ ∨
      ∃ k : Bool × ℕ, k.2 < 2 * m ∧ k ≠ j ∧ ‖sideMoment x e k‖ = ‖sideMoment x e j‖ := by
  classical
  by_cases ht : ∃ k : Bool × ℕ, k.2 < 2 * m ∧ k ≠ j ∧ ‖sideMoment x e k‖ = ‖sideMoment x e j‖
  · exact Or.inr ht
  left
  have hpnz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let node (i : Bool × Fin m) : ℤ_[p] := ⟨x i / (p : ℚ_[p]), by
    change ‖x i / (p : ℚ_[p])‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hpnz)).mpr (hsmall i)⟩
  apply norm_constant_of_unique_initial_moment hp node e C j hj x _ hroot hpos
  · intro k hk hne
    exact lt_of_le_of_ne (hmax k hk) (fun he ↦ ht ⟨k, hk, hne, he⟩)
  · intro i
    change x i = (p : ℚ_[p]) * (x i / (p : ℚ_[p]))
    field_simp

end LocalFewnomial
