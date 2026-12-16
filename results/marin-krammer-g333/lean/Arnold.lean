import Arrangement
import Cyclic

/- The Arnold relation, including coincident
forms, for the same hyperplanes used by the path construction. -/
namespace Marin.Paths
open Rigidity
noncomputable section
set_option maxHeartbeats 1600000

variable (r : Root)

/-- Numerator of the cyclic sum of wedges of logarithmic differentials. -/
private def triple (p q t : Mirror) (x v w : V) : ℂ :=
  let b := hyperplane r
  (b p v * b q w - b q v * b p w) * b t x +
  (b q v * b t w - b t v * b q w) * b p x +
  (b t v * b p w - b p v * b t w) * b q x

private lemma dependent (x v w : V) (p q : Mirror) :
    triple r p q (conj p q) x v w = 0 := by
  have neg (a b : Fin 3) : 2*a-b = -(a+b) := by revert a b; decide
  have h₀ (a b : Fin 3) : phase r (-b) = phase r a * phase r (-(a+b)) := by
    rw [← phases,show a + -(a+b) = -b by revert a b; decide]
  obtain ⟨k,a⟩ := p
  obtain ⟨l,b⟩ := q
  fin_cases k <;> fin_cases l <;>
    simp +decide only [triple,conj,hyperplane,neg,neg_neg,if_true,if_false]
  · ring
  · rw [phases]; ring
  · rw [h₀ a b]; ring
  · rw [phases]; ring
  · ring
  · rw [h₀ a b]; ring
  · rw [h₀ b a,add_comm b a]; ring
  · rw [h₀ b a,add_comm b a]; ring
  · ring

def logWeight (x v : V) (p : Mirror) : ℂ :=
  hyperplane r p v / hyperplane r p x / unitH

theorem arnold {x : V} (hx : Regular x) (v w : V) (p q : Mirror) :
    skew (logWeight r x v) (logWeight r x w) p q +
    skew (logWeight r x v) (logWeight r x w) q (conj p q) +
    skew (logWeight r x v) (logWeight r x w) (conj p q) p = 0 := by
  have hn := (complement r x).mp hx
  have hu : unitH ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have d := dependent r x v w p q
  unfold triple at d
  dsimp only at d
  have clear (a : Mirror) (u : V) :
      hyperplane r a u = logWeight r x u a * unitH * hyperplane r a x := by
    rw [logWeight,div_mul_cancel₀ _ hu,div_mul_cancel₀ _ (hn a)]
  rw [clear p v,clear q v,clear (conj p q) v,clear p w,clear q w,clear (conj p q) w] at d
  apply (mul_eq_zero.mp (show _ * (unitH^2 * hyperplane r p x * hyperplane r q x *
      hyperplane r (conj p q) x) = 0 from ?_)).resolve_right
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (hn p)) (hn q)) (hn _))
  unfold skew
  linear_combination d

#print axioms arnold
end
end Marin.Paths
