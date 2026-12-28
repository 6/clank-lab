import SortTotal

/-! At scale k the number of speeds is δ²/(2kν). This cancels
the 1/(kν) charge before averaging over the scales. -/
namespace Traffic.V2
open Finset
noncomputable section

theorem Law.exchange {α β : Type} (P : Law α) (Q : Law β) (f : α → β → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  simp only [Law.avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

namespace Dyadic.Data
open Schedule DyadLaw Law
variable (d : Data) (Y : Prices d.g.m) (x : Fin d.g.m → ℕ)

/-- One advance, before screening. -/
def advance (w : DyadLaw.Sample) :=
  change d.C x Y (z d.T.Z w.2.2) (k d.N w.1) (L d.R w.1 + w.2.1) (d.q w.1)

def fee (A : ℝ) (i : ℕ) := A / (d.η * k d.N i * d.C.ν)
def factor (A : ℝ) := 2*A / (d.η * d.δ^2) / ((d.N:ℝ)+1)

theorem fee_eq (hh : 0 < d.η) (A : ℝ) (i : ℕ) (hi : i ≤ d.N) :
    d.fee A i = 2*A / (d.η * d.δ^2) * L d.R i := by
  have hk : (0:ℝ) < k d.N i := by exact_mod_cast k_pos d.N i
  have hν : 0 < d.C.ν := d.sizes.hν
  have hd := d.hd
  have e : (L d.R i:ℝ)*d.C.ν = d.δ^2/(2*k d.N i) := left_endpoint d.hR hi _
  field_simp at e
  unfold fee
  field_simp
  linear_combination -A * e

theorem speed_total (hh : 0 < d.η) (A : ℝ) :
    d.Q.avg (fun w => d.fee A w.1 * d.advance Y x w) = d.factor A * d.total_gain x Y := by
  have tot : d.total_gain x Y = ∑ i ∈ range (d.N+1), ∑ j ∈ range (L d.R i),
      (shifts d.T.prefix_pos).avg fun t => d.advance Y x ⟨i,j,t⟩ := by
    unfold total_gain gains
    simp only [advance, Law.linear]
  rw [Q, DyadLaw.avg, tot]
  simp only [Law.scale]
  simp only [stages, speeds, Law.avg, Law.uniform, card_range, Nat.cast_add,
    Nat.cast_one, ← mul_sum]
  unfold factor
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hp : (0:ℝ) < L d.R i := by exact_mod_cast L_pos d.hR i
  rw [d.fee_eq hh A i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  field_simp

/-- Stage by stage, the estimates can be averaged over offsets first.
In particular, the exceptional part need not be good on every offset. -/
theorem far_mean {K J H : ℕ} {c a t A err : ℝ} (ht : Tests d.g Y)
    (hs : d.screens K J) (r : d.MarginsOK K J H c a t) (hh : 0 < d.η) (ha : 0 ≤ A)
    (F : DyadLaw.Sample → (Fin d.g.m → ℕ) → ℝ)
    (h : ∀ w ∈ d.Q.S, d.offsets.avg (F w) ≤ d.offsets.avg
      (fun x => flag (d.good x) * (d.fee A w.1 * d.advance Y x w)) + err) :
    d.draw.dist.avg (fun u => F u.1 u.2) ≤ d.factor A * d.bound K H t + err := by
  change (d.Q.joint (β := fun _ => Fin d.g.m → ℕ) (fun _ => d.offsets)).avg _ ≤ _
  rw [Law.joint_avg]
  refine (d.Q.mono h).trans ?_
  rw [Law.add, Law.const, Law.exchange]
  simp_rw [Law.scale, d.speed_total Y _ hh, mul_left_comm (flag _) (d.factor A)]
  rw [Law.scale]
  have hn : 0 ≤ d.factor A := by unfold factor; positivity
  exact add_le_add_left (mul_le_mul_of_nonneg_left (d.sort_total ht hs r) hn) err

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.Law.exchange
#print axioms Traffic.V2.Dyadic.Data.fee_eq
#print axioms Traffic.V2.Dyadic.Data.speed_total
#print axioms Traffic.V2.Dyadic.Data.far_mean
