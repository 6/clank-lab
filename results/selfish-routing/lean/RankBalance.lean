import TimeMap

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

namespace World
variable {p : ℝ → Point G} {A B : G.Curves}
    (h : World p) (k : Physical p A B)
include h k

theorem balance {z : ℝ} (hz : 0 ≤ z) (v : G.V) :
    ∑ e, ((if G.tail e = v then A e ((p z).L v) else 0) -
          (if G.head e = v then B e ((p z).L v) else 0)) = G.flux z v := by
  rw [← (h.all.valid z hz).div]
  unfold Network.div
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · split
    next he => rw [← he]; exact (k.inArc i).rank z hz
    rfl
  split
  next he => rw [← he]; exact (k.outArc i).rank z hz
  rfl

theorem supply (t : ℝ) (ht : 0 ≤ t) (v : G.V) (hv : v ≠ G.dst) :
    ∑ e, ((if G.tail e = v then A e t else 0) -
          (if G.head e = v then B e t else 0)) =
      (if v = G.src then G.rate*t else 0) := by
  rcases lt_or_ge t ((p 0).L v) with he | he
  · have hs : v ≠ G.src := by
      intro hv'
      rw [hv', (h.all.valid 0 (mem_Ici.mpr le_rfl)).src, zero_div] at he
      exact (not_lt_of_ge ht) he
    rw [ite_eq_right hs]
    apply Finset.sum_eq_zero
    intro i _
    have a : (if G.tail i = v then A i t else 0) = 0 := by
      split
      next hi => rw [← hi] at he; exact (k.inArc i).early _ he.le
      rfl
    have b : (if G.head i = v then B i t else 0) = 0 := by
      split
      next hi => rw [← hi] at he; exact (k.outArc i).early _ he.le
      rfl
    rw [a, b, sub_zero]
  obtain ⟨z, hz, rfl⟩ := h.inverse v t he
  rw [h.balance k hz, Network.flux, ite_eq_right hv, sub_zero]
  split
  · subst v
    rw [(h.all.valid z hz).src, mul_div_cancel₀ _ G.ratePos.ne']
  rfl

theorem demand (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ e, if G.head e = G.dst then B e t else 0) = t := by
  have u := h.balance k ht G.dst
  rw [h.init.dst t ⟨ht, ht'⟩, Network.flux, ite_eq_right G.distinct.symm,
    ite_eq_left rfl, Finset.sum_sub_distrib] at u
  have a : (∑ e, if G.tail e = G.dst then A e t else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (G.noLeave i)
  rw [a] at u
  linarith only [u]

end World

end
end Traffic.Forever

#print axioms Traffic.Forever.World.balance
#print axioms Traffic.Forever.World.supply
#print axioms Traffic.Forever.World.demand
