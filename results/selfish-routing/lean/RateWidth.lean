import NearStrip

/-! The number of blocks times the width of the interval that can
pay a given cut. The rounding cost uses the shortest block. -/
namespace Traffic.V2.Dyadic
noncomputable section
open DyadLaw

def stripRate (N K : ℕ) (η : ℝ) := 8*η + (12+(K:ℝ))/2^N

namespace Data
variable {d : Data} (a : Scale d) {i : ℕ} (K : ℕ)

theorem strip_nn (d : Data) : 0 ≤ stripRate d.N K d.η := by
  have := d.hη
  unfold stripRate
  positivity

theorem Scale.strip_width (hc : a.c ≤ 1) (hi : i ≤ d.N) :
    (2:ℝ)^i * a.nearWidth K (d.q i) ≤ (n d.N:ℝ) * stripRate d.N K d.η := by
  have hq : (d.q i : ℝ) ≤ d.η * k d.N i + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg d.hη (Nat.cast_nonneg _))).le
  have h1 : 2+2*a.params.c ≤ 4 := by
    change 2+2*a.c ≤ 4
    linarith
  have h2 : a.nearWidth K (d.q i) ≤ 8*d.η*(k d.N i:ℝ) + (12+K) := by
    refine (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) le_rfl).trans ?_
    linarith only [hq]
  have hn : (2:ℝ)^i * k d.N i = n d.N := by exact_mod_cast blocks hi
  have hu : (2:ℝ)^i * (12 + K) ≤ (n d.N:ℝ) * ((12+K)/2^d.N) := by
    rw [← hn, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < 2^d.N),mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_k hi) (by positivity)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2:ℝ)^i)).trans ?_
  unfold stripRate
  rw [mul_add, mul_add (n d.N:ℝ), mul_left_comm ((2:ℝ)^i), hn, mul_comm (8*d.η)]
  exact add_le_add le_rfl hu

theorem Scale.width_two (q : ℕ) : 2 ≤ a.nearWidth K q := by
  have hc := a.params.hc
  unfold nearWidth
  have hp : 0 ≤ a.params.c * (q:ℝ) := by positivity
  linarith only [hc, hp, Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) K]

end Data
end
end Traffic.V2.Dyadic

#print axioms Traffic.V2.Dyadic.Data.Scale.strip_width
#print axioms Traffic.V2.Dyadic.Data.Scale.width_two
