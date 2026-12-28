import Bill
import Law

/-! Divide the triangle inequality by its positive step. The left and
right sides then use precisely the original product of the three laws. -/
namespace Traffic.V2.LevelWeights
noncomputable section
open CurlSums Finset

structure Box (s : Params) (I : Law ℕ) : Prop extends Cell s I.μ where
  box : I.S = range (s.L + 1)
  zero : I.μ 0 = 0

variable {s : Params} {I J K : Law ℕ}

theorem Box.le (h : Box s I) {a : ℕ} (ha : a ∈ I.S) : a ≤ s.L :=
  Nat.le_of_lt_succ (mem_range.mp (h.box ▸ ha : a ∈ range (s.L+1)))

def Params.force (s : Params) (a b c : ℕ) (x : ℝ) := s.r a * s.b b * s.r c * x

theorem box_price (hI : Box s I) (hJ : Box s J) (hK : Box s K)
    (d P Q : ℕ → ℕ → ℕ → ℝ) (light : ℕ → ℕ → ℕ → Prop)
    (hs : ∀ a b c, a ≤ s.L → b ≤ s.L → c ≤ s.L → light a b c → s.p b ≤ s.U / 2)
    (h :
      (∑ a ∈ range (s.L+1), ∑ b ∈ range (s.L+1), ∑ c ∈ range (s.L+1),
        s.outerW I.μ a * prev (s.midW J.μ) b * s.outerW K.μ c * (s.τ * d a b c)) ≤
      ∑ a ∈ range (s.L+1), ∑ b ∈ range (s.L+1), ∑ c ∈ range (s.L+1),
        terms (s.outerW I.μ) (s.midW J.μ) (s.outerW K.μ) a b c (P a b c) (Q a b c)) :
    I.avg (fun a => J.avg fun b => K.avg fun c => s.force a b c (d a b c)) ≤
      I.avg (fun a => J.avg fun b => K.avg fun c =>
        s.bill (light a b c) a b c (P a b c) (Q a b c)) := by
  apply le_of_mul_le_mul_left _ s.ht
  simp only [Law.avg, hI.box, hJ.box, hK.box, mul_sum]
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [s.prev_mid]
    unfold Params.outerW Params.force
    ring
  · refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => ?_
    have ha' := Nat.le_of_lt_succ (mem_range.mp ha)
    have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
    have hc' := Nat.le_of_lt_succ (mem_range.mp hc)
    exact (s.pay hI.toCell hJ.toCell hK.toCell ha' hb' hc' (hs a b c ha' hb' hc')).trans_eq
      (by ring)

end
end Traffic.V2.LevelWeights

#print axioms Traffic.V2.LevelWeights.box_price
