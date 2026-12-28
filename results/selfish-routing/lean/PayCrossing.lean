import Isolated

/-! One mesh advance buys each direction of disjoint swaps. Scores
include discarded events. The cost is computed at the old prefix. -/
namespace Traffic.V2.Schedule
open Finset SwapScore Curl
open scoped Classical
noncomputable section
variable {g : Grid} {α : Type} (C : Config g α) (x : Fin g.m → α) (Y : Prices g.m)
    (z : ℝ) (k j q : ℕ)

def prior (a : Keys.Label g.m) : Profile g.m :=
  PairGain.before Prod.fst C.τ (start C (mesh C z k j q)) (steps C (mesh C z k j q) x) a

def value (a b : Keys.Label g.m) :=
  PairGain.gain Y C.τ (prior C x z k j q a) a.1 b.1

def pairs :=
  (E C x ×ˢ E C x).filter fun p => Crossing C x k j p.1 p.2

theorem mem_pairs {a b : Keys.Label g.m} :
    (a,b) ∈ pairs C x k j ↔ Crossing C x k j a b :=
  ⟨fun h => (mem_filter.mp h).2,
   fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.left,h.right⟩,h⟩⟩

variable {C x Y z k j} {a b : Keys.Label g.m}

/-- The later site is a. The earlier site is b. -/
theorem Crossing.pays (h : Crossing C x k j a b)
    (ht : Tests g Y) (r : Regular C) (hf : fineClock C) (hz : z ∈ g.S) :
    let p := prior C x z k j q a
    let v := value C x Y z k j q a b
    0 ≤ v ∧ C.τ * D Y p b.1 a.1 C.τ ≤ v ∧ C.τ * (-D Y p a.1 b.1 C.τ) ≤ v := by
  obtain ⟨U,V,e⟩ := (h.marked r hf).adjacent z q
  have nd : (steps C (mesh C z k j q) x).Nodup := Keys.nodup ..
  have hl := legal C (mesh C z k j q) x r hz
  rw [sites, e, List.map_append, List.map_cons, List.map_cons] at hl
  rw [e] at nd
  obtain ⟨_,_,hp,hfwd,hrev⟩ := swap_budget ht r.ht h.later hl
  dsimp only [value, prior]
  rw [e, PairGain.before_eq _ _ _ nd, PairGain.gain_eq_sub _ _ _ _ (V.map Prod.fst)]
  exact ⟨sub_nonneg.mpr hp, hfwd, hrev⟩

theorem pay_all (ht : Tests g Y) (r : Regular C) (hf : fineClock C) (hz : z ∈ g.S)
    (k j : ℕ) :
    (∑ p ∈ pairs C x k j, value C x Y z k j q p.1 p.2) ≤ change C x Y z k j q := by
  have h (p) (hp : p ∈ pairs C x k j) : Crossing C x k j p.1 p.2 := (mem_filter.mp hp).2
  exact sum_marked_gain_le_change C x ht r hf.1 hz k j q _
    (separate_crossings r hf _ h) (fun p hp => (h p hp).marked r hf)

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.mem_pairs
#print axioms Traffic.V2.Schedule.Crossing.pays
#print axioms Traffic.V2.Schedule.pay_all
