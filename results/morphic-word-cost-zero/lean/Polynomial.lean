import PublishedInputs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MorphicWordCost

open Filter
universe u
variable {A : Type u}

def PolynomialWord (σ : Substitution A) (w : List A) : Prop :=
  ∃ C d : ℕ, ∀ n, (tileWord σ n w).length ≤ C * (n + 1) ^ d

theorem PolynomialWord.append {σ : Substitution A} {v w : List A}
    (hv : PolynomialWord σ v) (hw : PolynomialWord σ w) : PolynomialWord σ (v ++ w) := by
  obtain ⟨C, d, hv⟩ := hv
  obtain ⟨K, e, hw⟩ := hw
  refine ⟨C + K, max d e, fun n => ?_⟩
  rw [tileWord_append, List.length_append, Nat.add_mul]
  exact Nat.add_le_add
    ((hv n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
    ((hw n).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

theorem polynomialWord_iff {σ : Substitution A} {w : List A} :
    PolynomialWord σ w ↔ AllPolynomial (PolynomiallyBounded σ) w := by
  constructor
  · rintro ⟨C, d, h⟩ a ha
    exact ⟨C, d, fun n => (tile_length_le_tileWord ha).trans (h n)⟩
  · induction w with
    | nil => exact fun _ => ⟨0, 0, by simp⟩
    | cons a w ih =>
      intro h
      have ha : PolynomialWord σ [a] := by
        obtain ⟨C, d, hbound⟩ := h a (by simp)
        exact ⟨C, d, by simpa using hbound⟩
      exact ha.append (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem polynomial_closed (σ : Substitution A) (a : A) :
    AllPolynomial (PolynomiallyBounded σ) (σ a) ↔ PolynomiallyBounded σ a := by
  rw [← polynomialWord_iff]
  constructor
  · rintro ⟨C, d, h⟩
    refine ⟨C + 1, d, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [tile_succ]
      exact (h n).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
  · rintro ⟨C, d, h⟩
    refine ⟨C * 2 ^ d, d, fun n => ?_⟩
    have hbase : n + 1 + 1 ≤ 2 * (n + 1) := by omega
    rw [Nat.mul_assoc, ← mul_pow]
    change ((σ a).flatMap (tile σ n)).length ≤ _
    rw [← tile_succ]
    exact (h (n + 1)).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase _))

theorem ThetaPower.natPolynomial {f : ℕ → ℕ} {d : ℕ} (h : ThetaPower f d) :
    ∃ C : ℕ, ∀ n, f n ≤ C * (n + 1) ^ d := by
  obtain ⟨_, C, _, _, hC⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  let M := ⌈C⌉₊ + ((List.range N).map f).sum
  refine ⟨M, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hbound : (f n : ℝ) ≤ ((⌈C⌉₊ * (n + 1) ^ d : ℕ) : ℝ) := by
      push_cast
      apply (hN n hn).2.trans
      exact mul_le_mul (Nat.le_ceil C) (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by positivity) (by positivity)
    exact (by exact_mod_cast hbound : f n ≤ _).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · have hm : f n ∈ (List.range N).map f := List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), rfl⟩
    have hsmall := List.le_sum_of_mem hm
    exact hsmall.trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem EventuallyExponential.not_natPolynomial {f : ℕ → ℕ}
    (h : EventuallyExponential f) {C d : ℕ} (hbound : ∀ n, f n ≤ C * (n + 1) ^ d) : False := by
  obtain ⟨q, c, hq, hc, hg⟩ := h
  have hlog := Real.log_pos hq
  have hsmall := (isLittleO_pow_exp_pos_mul_atTop d hlog).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let M : ℝ := (C : ℝ) * 2 ^ d
  have hpos : 0 < c / (2 * (M + 1)) := by dsimp [M]; positivity
  have hs := hsmall.def hpos
  have hn : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_atTop.mpr ⟨1, fun _ h => h⟩
  obtain ⟨n, hg, hs, hn⟩ := (hg.and (hs.and hn)).exists
  have hexp : Real.exp (Real.log q * (n : ℝ)) = q ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith : 0 < q)]
  have hq' : 0 < q ^ n := by positivity
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ d),
    hexp, abs_of_pos hq'] at hs
  have hle : (f n : ℝ) ≤ M * (n : ℝ) ^ d := by
    have he : (f n : ℝ) ≤ (C : ℝ) * ((n : ℝ) + 1) ^ d := by exact_mod_cast hbound n
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    apply he.trans
    dsimp only [M]
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hscale : M * (c / (2 * (M + 1))) < c := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  exact ((hg.trans hle).trans (mul_le_mul_of_nonneg_left hs hM)).not_gt
    (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hscale hq')

theorem polynomialCover {A : Type u} [Finite A] (σ : Substitution A) (a : A)
    (x : InfiniteWord A) (hσ : Nonerasing σ) (hx : Generates σ a x)
    (hp : PolynomiallyBounded σ a) : HasSubpowerCover x := by
  rcases deviatov_lemma1_growth σ a a x hσ hx with ⟨k, _, hk⟩ | he
  · exact subpowerCover_of_zigzag ((smith_theorem3 x _).mpr ⟨A, inferInstance, σ, a, x, id, hx, rfl, hk⟩)
  · obtain ⟨C, d, hp⟩ := hp
    exact (he.not_natPolynomial hp).elim

theorem exponential_of_not_polynomial {A : Type u} [Finite A] {σ : Substitution A} {a : A}
    {x : InfiniteWord A} (hσ : Nonerasing σ) (hx : Generates σ a x) {b : A}
    (hb : ¬ PolynomiallyBounded σ b) : EventuallyExponential (fun n => (tile σ n b).length) := by
  rcases deviatov_lemma1_growth σ a b x hσ hx with ⟨k, _, hk⟩ | he
  · obtain ⟨C, hC⟩ := hk.natPolynomial
    exact (hb ⟨C, k - 1, hC⟩).elim
  · exact he

end MorphicWordCost
