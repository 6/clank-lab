import Polynomial
import Mathlib.Data.Fintype.Order

namespace MorphicWordCost

open Filter
universe u
variable {A : Type u}

def longEdges (σ : Substitution A) : Dictionary A :=
  {w | ∃ (t : ℕ) (a b : A), ¬ PolynomiallyBounded σ b ∧
    (tile σ t b).length ≤ w.length ∧ (w <+: tile σ (t + 1) a ∨ w <:+ tile σ (t + 1) a)}

private theorem EventuallyExponential.index_bound {f : ℕ → ℕ} (hf : EventuallyExponential f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t n : ℕ, 1 ≤ n → f t ≤ n → (t : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨q, c, hq, hc, hb⟩ := hf
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hq0 : 0 < q := by linarith
  let U := 1 / ε / Real.log q
  let V := |Real.log c| / Real.log q
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨(N : ℝ) + U + V + 1, by positivity, fun t n hn htn => ?_⟩
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hone : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have hR : 0 ≤ (n : ℝ) ^ ε := by positivity
  by_cases ht : N ≤ t
  · have hlt : Real.log c + (t : ℝ) * Real.log q ≤ Real.log n := by
      rw [← Real.log_pow, ← Real.log_mul hc.ne' (pow_ne_zero _ hq0.ne')]
      exact Real.log_le_log (by positivity) ((hN t ht).trans (by exact_mod_cast htn))
    have hpow := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 ε)
    rw [Real.log_rpow hn0] at hpow
    have hln : Real.log n ≤ (1 / ε) * (n : ℝ) ^ ε := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]
      nlinarith
    have ht' : (t : ℝ) ≤ U * (n : ℝ) ^ ε + V := by
      dsimp [U, V]
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hlog]
      linarith [neg_abs_le (Real.log c)]
    exact ht'.trans (by nlinarith)
  · have ht' : (t : ℝ) ≤ N := by exact_mod_cast (show t ≤ N by omega)
    exact ht'.trans (by nlinarith)

theorem longEdges_growth [Finite A] {σ : Substitution A} {a : A} {x : InfiniteWord A}
    (hσ : Nonerasing σ) (hx : Generates σ a x) {ε : ℝ} (hε : 0 < ε) :
    HasGrowth (longEdges σ) ε := by
  classical
  let B := {b : A // ¬ PolynomiallyBounded σ b}
  choose C hC hbound using fun b : B => (exponential_of_not_polynomial hσ hx b.property).index_bound hε
  obtain ⟨M, hM⟩ := Finite.bddAbove_range C
  let K := max 1 M
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htime (t n : ℕ) (b : B) (hn : 1 ≤ n) (ht : (tile σ t b.val).length ≤ n) :
      (t : ℝ) ≤ K * (n : ℝ) ^ ε :=
    (hbound b t n hn ht).trans
      (mul_le_mul_of_nonneg_right ((hM (Set.mem_range_self b)).trans (le_max_right _ _)) (by positivity))
  let L : ℝ := (Nat.card A : ℝ) * 2
  refine ⟨(K + 1) * (L + 1), by dsimp [L]; positivity, fun n hn => ?_⟩
  let T := ⌊K * (n : ℝ) ^ ε⌋₊
  let W := {w : Fin n → A // List.ofFn w ∈ longEdges σ}
  have hw (w : W) := w.property
  change ∀ w : W, ∃ (t : ℕ) (a b : A), ¬ PolynomiallyBounded σ b ∧
    (tile σ t b).length ≤ (List.ofFn w.val).length ∧
      (List.ofFn w.val <+: tile σ (t + 1) a ∨ List.ofFn w.val <:+ tile σ (t + 1) a) at hw
  choose t a b hb hlen hedge using hw
  have hT (w : W) : t w < T + 1 := by
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    exact htime _ _ ⟨b w, hb w⟩ hn (by simpa using hlen w)
  let encode (w : W) : Fin (T + 1) × A × Bool :=
    (⟨t w, hT w⟩, a w, if List.ofFn w.val <+: tile σ (t w + 1) (a w) then true else false)
  let decode (z : Fin (T + 1) × A × Bool) : List A :=
    let w := tile σ (z.1.val + 1) z.2.1
    if z.2.2 then w.take n else w.drop (w.length - n)
  have hdecode (w : W) : List.ofFn w.val = decode (encode w) := by
    dsimp [decode, encode]
    by_cases he : List.ofFn w.val <+: tile σ (t w + 1) (a w)
    · simpa [he] using List.prefix_iff_eq_take.mp he
    · simpa [he] using List.suffix_iff_eq_drop.mp ((hedge w).resolve_left he)
  have hinj : Function.Injective encode := by
    intro u v he
    exact Subtype.ext (List.ofFn_injective (by rw [hdecode u, hdecode v, he]))
  have hcard : lengthCount (longEdges σ) n ≤ (T + 1) * (Nat.card A * 2) := by
    simpa [lengthCount, Nat.card_prod] using Nat.card_le_card_of_injective encode hinj
  have hfloor : (T : ℝ) ≤ K * (n : ℝ) ^ ε := Nat.floor_le (by positivity)
  have hR : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have hL : 0 ≤ L := by dsimp [L]; positivity
  calc
    _ ≤ ((T : ℝ) + 1) * L := by dsimp [L]; exact_mod_cast hcard
    _ ≤ ((K + 1) * (n : ℝ) ^ ε) * (L + 1) :=
      mul_le_mul (by linarith [hfloor]) (by linarith) hL (by positivity)
    _ = (K + 1) * (L + 1) * (n : ℝ) ^ ε := by ring

end MorphicWordCost
