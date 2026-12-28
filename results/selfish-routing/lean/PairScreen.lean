import BlockOrder
import DonorRow
import TailScreen

/-! The outside screen survives a change of both offsets. Restoring
two cool offsets suffices for the short windows. Every full long
window in the block still supplies an anchor. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Schedule Windows Function
open scoped Classical
variable {d : Data} {x : Fin d.g.m → ℕ} {i : Fin d.g.m} {K B l u v : ℕ}

def replacePair (i : Fin d.g.m) (x : Fin d.g.m → ℕ) (u v : ℕ) :=
  update (update x i u) (pred i) v

theorem replacePair_mem (hx : x ∈ d.offsets.S) (hu : u ∈ d.P.S) (hv : v ∈ d.P.S) :
    replacePair i x u v ∈ d.offsets.S := by
  apply Fintype.mem_piFinset.mpr
  intro a
  by_cases h : a = pred i
  · simpa only [replacePair,h,update_self] using hv
  rw [replacePair,update_of_ne h]
  by_cases h' : a = i
  · simpa only [h',update_self] using hu
  rw [update_of_ne h']
  exact Fintype.mem_piFinset.mp hx a

theorem pairAllowed.replace (h : d.pairAllowed i x) (u v : ℕ) :
    d.pairAllowed i (replacePair i x u v) := by
  refine (d.C.R.fixed ?_ 4).mp h
  intro j hj
  simp only [mem_insert,mem_singleton,not_or] at hj
  rw [replacePair,update_of_ne hj.2,update_of_ne hj.1]

theorem pairAllowed.good (h : d.pairAllowed i x) (he : d.screen.high = d.hot)
    (hu : ¬d.hot (x i)) (hv : ¬d.hot (x (pred i))) : d.good x := by
  intro s hs
  refine le_trans ?_ (h.2.1 s hs)
  apply card_le_card
  intro j hj
  obtain ⟨hj,hp⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,?_⟩,hp⟩
  rw [he] at hp
  intro hm
  rcases mem_insert.mp hm with e|e
  · exact hu (e ▸ hp)
  · have heq := mem_singleton.mp e
    exact hv (heq ▸ hp)

theorem fits.anchor (h : d.fits K B) (ho : d.pairAllowed i x)
    (hlong : d.screen.long = family d.g.m d.M)
    (ha : d.screen.anchor = d.central) (hl : l+d.M ≤ K) :
    ∃ j, l ≤ j ∧ j < l+d.M ∧ d.central (x (d.atSlot K B j)) := by
  let start := d.C.D + K*B
  have hfit : start + K ≤ d.g.m := by
    unfold fits at h
    rw [Nat.mul_succ, ← Nat.add_assoc] at h
    exact h
  let s := interval d.g.m (start+l) (start+l+d.M)
  have hs : s ∈ d.screen.long := by
    rw [hlong]
    exact mem_family.mpr ⟨start+l,by omega,rfl⟩
  have ht : 4 ≤ Law.hits (s \ {i,pred i}) d.screen.anchor x := ho.2.2 s hs
  obtain ⟨a,ha'⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 4) ht)
  obtain ⟨hm,hc⟩ := mem_filter.mp ha'
  obtain ⟨h₁,h₂⟩ := mem_interval.mp (mem_sdiff.mp hm).1
  rw [ha] at hc
  have hj : a.val - start < K := by omega
  have he : d.atSlot K B (a.val-start) = a := by
    apply Fin.ext
    rw [h.val hj]
    change start + _ = _
    omega
  exact ⟨a.val-start,by omega,by omega,by rw [he]; exact hc⟩

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.replacePair_mem
#print axioms Traffic.V2.Dyadic.Data.pairAllowed.good
#print axioms Traffic.V2.Dyadic.Data.fits.anchor
