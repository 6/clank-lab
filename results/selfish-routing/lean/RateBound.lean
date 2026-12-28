import RankJoin

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

open Finset

structure World (p : ℝ → Point G) : Prop where
  init : Initial p
  all : Piece p (Ici 0)

namespace World
variable {p : ℝ → Point G} (h : World p)
include h

theorem mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Pair (p a) (p b) :=
  h.all.pair a ha b (ha.trans hab) hab

theorem late {z : ℝ} (hz : 0 ≤ z) (v : G.V) : z / G.rate ≤ (p z).L v := by
  induction (h.all.valid z hz).via v with
  | start => exact (h.all.valid z hz).src.ge
  | @step e _ he ih => exact (ih.trans (le_add_of_nonneg_right (G.delayNN e))).trans he

theorem nn {z : ℝ} (hz : 0 ≤ z) (v : G.V) : 0 ≤ (p z).L v :=
  (div_nonneg hz G.ratePos.le).trans (h.late hz v)

theorem head {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (e : G.E) :
    (p b).X e - (p a).X e ≤ G.cap e * ((p b).L (G.head e) - (p a).L (G.head e)) :=
  ((h.mono ha hab).bound e).cap (G.capPos e).le ((h.mono ha hab).mono _)

theorem tail {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (e : G.E) :
    (p b).X e - (p a).X e ≤
      (G.rate + ∑ i, G.cap i) * ((p b).L (G.tail e) - (p a).L (G.tail e)) := by
  let v := G.tail e
  let f := fun i => (p b).X i - (p a).X i
  let dt := (p b).L v - (p a).L v
  have hn : 0 ≤ dt := sub_nonneg.mpr ((h.mono ha hab).mono v)
  have hf (i) : 0 ≤ f i := ((h.mono ha hab).bound i).nn
  have eq : G.div f v = G.flux b v - G.flux a v := by
    rw [← (h.all.valid b (ha.trans hab)).div, ← (h.all.valid a ha).div]
    unfold Network.div f
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  have src : G.flux b v - G.flux a v ≤ G.rate * dt := by
    unfold Network.flux
    rw [ite_eq_right (show v ≠ G.dst from G.noLeave e), ite_eq_right (show v ≠ G.dst from G.noLeave e)]
    by_cases hv : v = G.src
    · simp only [ite_true, dt, hv, (h.all.valid b (ha.trans hab)).src,
        (h.all.valid a ha).src, mul_sub, mul_div_cancel₀ _ G.ratePos.ne', sub_zero]
      exact le_rfl
    simpa only [ite_eq_right hv, sub_self] using mul_nonneg G.ratePos.le hn
  have one : f e ≤ ∑ i, if G.tail i = v then f i else 0 := by
    have hh := single_le_sum (s := univ) (f := fun i => if G.tail i = v then f i else 0)
      (fun i _ => by split; exact hf i; exact le_rfl) (mem_univ e)
    simpa only [v, ite_true] using hh
  have many : (∑ i, if G.head i = v then f i else 0) ≤ (∑ i, G.cap i) * dt := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    split
    next hv => simpa only [hv, f, dt] using h.head ha hab i
    exact mul_nonneg (G.capPos i).le hn
  unfold Network.div at eq
  rw [sum_sub_distrib] at eq
  change f e ≤ _ * dt
  linarith only [one, many, eq, src]

end World

end
end Traffic.Forever

#print axioms Traffic.Forever.World.late
#print axioms Traffic.Forever.World.tail
