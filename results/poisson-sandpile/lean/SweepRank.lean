import Sweep

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

namespace Stage
variable (g : Stage d) (x : Site d) (F Seeds : Site d → Prop) (a : Nat)

def grows (U : Site d → Prop) (y : Site d) :=
  Seeds y ∨ g.enough a y (g.source x F U)

theorem grows_mono {U V : Site d → Prop} {y : Site d}
    (le : ∀ i t, U (move y i t) → V (move y i t)) (h : g.grows x F Seeds a U y) :
    g.grows x F Seeds a V y := by
  have hp (i : Fin d) (t : Bool) : g.source x F U (move y i t) →
      g.source x F V (move y i t) :=
    fun hw => ⟨hw.1,hw.2.imp id (fun k => ⟨k.1,le i t k.2⟩)⟩
  exact h.imp id (fun hh =>
    ⟨Int.le_trans hh.1 (weight_mono (fun i hi => hi.imp (hp i false) (hp i true))),
      fun i hi t => hp i t (hh.2 i hi t)⟩)

def active : Nat → Site d → Prop
  | 0 => fun _ => False
  | t+1 => g.grows x F Seeds a (active t)

theorem monotone (y : Site d) {t k : Nat} (le : t ≤ k)
    (h : g.active x F Seeds a t y) : g.active x F Seeds a k y := by
  have next : ∀ m z, g.active x F Seeds a m z → g.active x F Seeds a (m+1) z := by
    intro m
    induction m with
    | zero => intro z hz; exact False.elim hz
    | succ m ih => intro z hz; exact g.grows_mono x F Seeds a (fun _ _ => ih _) hz
  induction le with
  | refl => exact h
  | step _ ih => exact next _ y ih

def finalSet (y : Site d) := ∃ m, g.active x F Seeds a m y

theorem final_valid : g.Valid x F Seeds a (g.finalSet x F Seeds a) := by
  intro y _ add
  have bound (l : List (Site d)) : ∃ m, ∀ z ∈ l, g.finalSet x F Seeds a z →
      g.active x F Seeds a m z := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons z l ih =>
      have one : ∃ m, g.finalSet x F Seeds a z → g.active x F Seeds a m z := by
        by_cases e : g.finalSet x F Seeds a z
        · obtain ⟨m,hm⟩ := e; exact ⟨m,fun _ => hm⟩
        · exact ⟨0,fun h => (e h).elim⟩
      obtain ⟨m,hm⟩ := one
      obtain ⟨n,hn⟩ := ih
      refine ⟨m+n,?_⟩
      intro v hv h
      rcases List.mem_cons.mp hv with rfl|inside
      · exact g.monotone x F Seeds a _ (by omega) (hm h)
      · exact g.monotone x F Seeds a _ (by omega) (hn v inside h)
  obtain ⟨t,ht⟩ := bound (adj y)
  exact ⟨t+1,g.grows_mono x F Seeds a (fun i s => ht _ (mem_adj.mpr ⟨i,step _ _ _⟩)) add⟩

theorem rank_of_full (full : ∀ y, g.eligible x y → g.finalSet x F Seeds a y) :
    ∃ rank : Site d → Nat, ∀ y, g.eligible x y →
      g.grows x F Seeds a (fun z => rank z < rank y) y := by
  have best (y : Site d) : ∃ m, (g.finalSet x F Seeds a y → g.active x F Seeds a m y) ∧
      ∀ k, g.active x F Seeds a k y → m ≤ k := by
    by_cases ok : g.finalSet x F Seeds a y
    · obtain ⟨m,hm⟩ := ok
      induction m using Nat.strongRecOn with
      | ind m ih =>
        by_cases early : ∃ k, k < m ∧ g.active x F Seeds a k y
        · obtain ⟨k,hk,f⟩ := early; exact ih k hk f
        · exact ⟨m,fun _ => hm,fun k f => Nat.le_of_not_gt (fun lt => early ⟨k,lt,f⟩)⟩
    · exact ⟨0,fun h => (ok h).elim,fun _ _ => Nat.zero_le _⟩
  let rank := fun y => (best y).choose
  refine ⟨rank,?_⟩
  intro y hy
  have h : g.active x F Seeds a (rank y) y := (best y).choose_spec.1 (full y hy)
  cases e : rank y with
  | zero => rw [e] at h; exact False.elim h
  | succ k =>
    rw [e] at h
    apply g.grows_mono x F Seeds a (U := g.active x F Seeds a k) _ h
    intro i s z
    exact Nat.lt_succ_of_le ((best _).choose_spec.2 _ z)

#print axioms rank_of_full
end Stage
end
end Sandpile.Lattice
