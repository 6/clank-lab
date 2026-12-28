import PayCuts
import RoughCost
import RowBill

/-! Total cost of one row. Only the loss coefficient is enlarged to
give the same bound in both cases, since the first value can be signed. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset CutSum

variable (s : Params)

def mainRate (w : ℕ) : ℝ := 2 * s.M + 4 * s.O * w

def rareRate (n : ℕ) : ℝ := s.C * (2 * (n : ℝ)^3)

theorem mainRate_nn (w : ℕ) : 0 ≤ s.mainRate w := by
  have := s.M_nn
  have := s.O_nn
  unfold mainRate
  positivity

theorem rareRate_nn (n : ℕ) : 0 ≤ s.rareRate n :=
  mul_nonneg s.C_nn (by positivity)

private theorem triples_add (n : ℕ) (F G : Coeff) :
    triples n (fun i j k => F i j k + G i j k) = triples n F + triples n G := by
  simp only [triples, sum_add_distrib]

private theorem triples_mul (n : ℕ) (a : ℝ) (F : Coeff) :
    triples n (fun i j k => a * F i j k) = a * triples n F := by
  simp only [triples, mul_sum]

open scoped Classical in
theorem total_cost (x : ℕ → ℕ) (T : ℕ → ℝ) (light : Prop) {w n : ℕ} (hw : 0 < w)
    (win : light → ∀ a, a + w ≤ n → CutProd.Q (s.r ∘ x) a (a+w) ≤ 1 / 2) :
    let E := s.eligible x n
    triples n (s.cost x light T) ≤
      (if light then s.mainRate w else s.rareRate n) * CutCost.first E T +
      (s.mainRate w + 2 * s.rareRate n) * (∑ i ∈ E, CutCost.loss E T i) := by
  intro E
  have hl : 0 ≤ ∑ i ∈ E, CutCost.loss E T i :=
    sum_nonneg fun i _ => CutCost.loss_nn E T i
  by_cases h : light
  · simp only [h, ite_true]
    have hp := PayCuts.bound_first E T (R := s.r ∘ x)
      (fun a _ => s.r_unit (x a)) hw (win h) s.M_nn s.O_nn
    have hn := mul_le_mul_of_nonneg_left (RoughCost.neg_triples E T n) s.C_nn
    refine le_trans ?_ ((add_le_add hp hn).trans ?_)
    · rw [PayCuts.charge, ← triples_mul, ← triples_add]
      exact le_triples _ _ fun _ _ _ hij hjk hk =>
        s.light_bound x T (hij.trans (hjk.trans hk)) (hjk.trans hk) hk
    · refine (le_add_of_nonneg_right (mul_nonneg (s.rareRate_nn n) hl)).trans_eq ?_
      unfold mainRate rareRate
      ring
  · simp only [h, ite_false]
    have ha := mul_le_mul_of_nonneg_left (RoughCost.abs_triples E T n) s.C_nn
    refine le_trans ?_ (ha.trans ?_)
    · rw [← triples_mul]
      exact le_triples _ _ fun _ _ _ hij hjk hk =>
        s.heavy_bound x T (hij.trans (hjk.trans hk)) (hjk.trans hk) hk
    · refine (le_add_of_nonneg_right (mul_nonneg (s.mainRate_nn w) hl)).trans_eq ?_
      unfold mainRate rareRate
      ring

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.mainRate_nn
#print axioms Traffic.V2.LevelWeights.Params.rareRate_nn
#print axioms Traffic.V2.LevelWeights.Params.total_cost
