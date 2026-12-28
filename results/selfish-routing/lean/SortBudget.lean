import InitialScore
import Dyadic

/-! Sum all mesh advances. The bound holds for fixed offsets, averaged
over the prefix. In particular there is no factor for the stage count. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule DyadLaw
noncomputable section

variable (d : Data) (x : Fin d.g.m → ℕ) (Y : Prices d.g.m)

def first := mesh d.C 0 (K d.N 0) (L d.R 0) (d.q 0)
def last := mesh d.C 0 1 (L d.R (d.N+1)) 0
def moves := (path d.C d.first x).count
def gains (t : ℕ) : ℝ :=
  ∑ i ∈ range (d.N+1), ∑ j ∈ range (L d.R i),
    change d.C x Y (z d.T.Z t) (k d.N i) (L d.R i+j) (d.q i)
def total_gain := (shifts d.T.prefix_pos).avg (d.gains x Y)

theorem gain_step (ht : Tests d.g Y) (l : ℕ) (hl : l ≤ d.T.Z) :
    d.gains x Y (d.T.Z+l) ≤
      paid d.C (shift d.T.s d.last l) x Y - paid d.C (shift d.T.s d.first l) x Y := by
  have hz := d.T.z_grid (n d.N) hl
  have e : z d.T.Z (d.T.Z+l) = WalkBudget.z d.T.s l := (d.T.z_eq l).symm
  unfold gains
  rw [e]
  have he : (∑ i ∈ range (d.N+1), ∑ j ∈ range (L d.R i),
      change d.C x Y (WalkBudget.z d.T.s l) (k d.N i) (L d.R i+j) (d.q i)) =
      (∑ i ∈ range (d.N+1), ∑ j ∈ range (L d.R i),
      change d.C x Y (WalkBudget.z d.T.s l) (K d.N i) (L d.R i+j) (d.q i)) := by
    apply sum_congr rfl
    intro i hi
    rw [K_eq (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [he]
  exact together d.C x ht d.sizes.toRegular d.sizes.hν.le hz _ _ _
    (d.N+1) (transitions d.N d.R).1 (transitions d.N d.R).2

theorem total_gain_eq :
    d.total_gain x Y = (∑ l ∈ range d.T.Z, d.gains x Y (d.T.Z+l)) / d.T.Z := by
  have hz : 2*d.T.Z - d.T.Z = d.T.Z := by omega
  simp only [total_gain, shifts, Law.avg, Law.uniform, Nat.card_Ico, hz, ← mul_sum,
    mul_one, div_eq_inv_mul, sum_Ico_eq_sum_range]

theorem score_gap (ht : Tests d.g Y) {P F : ℝ}
    (hb : ∀ l ≤ d.T.Z, ∀ j ≤ d.moves x,
      WalkBudget.Weighted Y P ((path d.C (shift d.T.s d.first l) x).row j))
    (hf : ∀ l < d.T.Z, paid d.C (shift d.T.s d.last l) x Y ≤ F) :
    d.total_gain x Y ≤ F + 2*P + 12*P*d.T.s*d.moves x := by
  have hp : (0:ℝ) < d.T.Z := by exact_mod_cast d.T.prefix_pos
  have hi := initial_score d.C d.first x d.sizes.toRegular d.T.step d.T.span
    (fun _ hl => d.T.z_grid _ hl) ht hb
  rw [total_gain_eq]
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun _ hl =>
    (d.gain_step x Y ht _ (mem_range.mp hl).le).trans
      (sub_le_sub (hf _ (mem_range.mp hl)) le_rfl)) hp.le) ?_
  rw [sum_sub_distrib, sub_div, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hp.ne']
  change -2*P - 12*P*d.T.s*d.moves x ≤
      (∑ l ∈ range d.T.Z, paid d.C (shift d.T.s d.first l) x Y) / (d.T.Z:ℝ) at hi
  linarith

/-- The allowance on ordinary positions sees the true number of
exceptions. Only the exceptional allowance sees the crude bound m. -/
def allowance (D m b U A e H : ℝ) :=
  (5 + 24*b*m/D)*A + 24*A*U/D*e + (5 + 24*(b+U)*m/D)*H

lemma split_cost {D m b U A e H s n : ℝ} (hD : 0 < D)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hu : 0 ≤ U) (he : e ≤ m)
    (hn : n*(D*s) ≤ m*b+U*e) :
    A+H + 2*(2*(A+H)) + 12*(2*(A+H))*s*n ≤ allowance D m b U A e H := by
  have h₁ := mul_le_mul_of_nonneg_left hn hA
  have h₂ := mul_le_mul_of_nonneg_left
    (hn.trans (add_le_add_right (mul_le_mul_of_nonneg_left he hu) (m*b))) hH
  unfold allowance
  field_simp
  linarith

theorem budget (ht : Tests d.g Y) {A H e b : ℝ}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (he : e ≤ d.g.m)
    (hn : (d.moves x:ℝ)*d.T.τ ≤ d.g.m*b + d.T.U*e)
    (hb : ∀ l ≤ d.T.Z, ∀ j ≤ d.moves x,
      WalkBudget.Weighted Y (2*(A+H)) ((path d.C (shift d.T.s d.first l) x).row j))
    (hf : ∀ l < d.T.Z, paid d.C (shift d.T.s d.last l) x Y ≤ A+H) :
    d.total_gain x Y ≤ allowance d.T.D d.g.m b d.T.U A e H := by
  refine (d.score_gap x Y ht hb hf).trans (split_cost ?_ hA hH (Nat.cast_nonneg _) he ?_)
  · exact_mod_cast d.T.hD
  · rw [d.T.step]
    exact hn

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.gain_step
#print axioms Traffic.V2.Dyadic.Data.total_gain_eq
#print axioms Traffic.V2.Dyadic.Data.score_gap
#print axioms Traffic.V2.Dyadic.Data.budget
