import Speed.Tree

-- Zero-based level: index j means the family's S_{j+1}.
def level (u : T) (j : Nat) : Prop :=
  Built j u ∧ ∀ i, i < j → ¬ Built i u

/- `Kept r u` says that `u` is a substructure of the rooted tree `r`, containing its root.
Every child of a chosen vertex is kept, and exactly one child of that child is chosen.
In `u` the chosen vertices are joined directly. -/
mutual
inductive Kept : T → T → Prop where
  | tip : Kept .tip .tip
  | add : Kept a x → Chosen b y → Kept (.add a b) (.add x y)
inductive Chosen : T → T → Prop where
  | here : Kept b y → Chosen (.add a b) y
  | later : Chosen a y → Chosen (.add a b) y
end

theorem keptIff (r : T) : (∀ u, Kept r u ↔ Keeps (black r) u) ∧
    ∀ y, Chosen r y ↔ Picks (white r) y := by
  induction r with
  | tip =>
    refine ⟨fun u => ⟨fun h => ?_, fun h => ?_⟩, fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h; exact .leaf
    · cases h; exact .tip
    · cases h
    · cases h
  | add a b ia ib =>
    refine ⟨fun u => ⟨fun h => ?_, fun h => ?_⟩, fun y => ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h with
      | add p q => exact .more ((ia.1 _).mp p) ((ib.2 _).mp q)
    · cases h with
      | more p q => exact .add ((ia.1 _).mpr p) ((ib.2 _).mpr q)
    · cases h with
      | here p => exact .first ((ib.1 _).mp p)
      | later p => exact .later ((ia.2 _).mp p)
    · cases h with
      | first p => exact .here ((ib.1 _).mpr p)
      | later p => exact .later ((ia.2 _).mpr p)

def occurs (t : T) (j : Nat) : Prop :=
  ∃ v : Vertex t, ∃ u, Kept (focus id v) u ∧ level u j

-- The value of the game. some j denotes j+1 Staller moves. none denotes ∞.
open Classical in
noncomputable def stallerFirst (t : T) : Option Nat :=
  if h : ∃ j, TreeGame.speedIs t (j+1) then some (choose h) else none

theorem firstIff (t : T) (j : Nat) : stallerFirst t = some j ↔ TreeGame.speedIs t (j+1) := by
  classical
  unfold stallerFirst
  have one {a b : Nat} (p : TreeGame.speedIs t (a+1)) (q : TreeGame.speedIs t (b+1)) : a = b := by
    rcases Nat.lt_trichotomy a b with l | e | l
    · exact (q.2 (a+1) (by omega) p.1).elim
    · exact e
    · exact (p.2 (b+1) (by omega) q.1).elim
  split
  · rename_i e
    constructor
    · intro h
      cases h
      exact Classical.choose_spec e
    · exact fun h => congrArg some (one (Classical.choose_spec e) h)
  · rename_i e
    exact ⟨fun h => (nomatch h), fun h => (e ⟨j, h⟩).elim⟩

/-- Bujtás, Dokyeesun and Klavžar, Theorem 3.5, with `k = j+1`. It is assumed, not proved. -/
def BDK35 : Prop := ∀ t j, TreeGame.speedIs t (j+1) ↔
  occurs t j ∧ ∀ i, i < j → ¬ occurs t i

def byMove (t : T) (moves : Nat) := ∃ j, stallerFirst t = some j ∧ j+1 ≤ moves

theorem leastBelow {P : Nat → Prop} {k : Nat} (h : P k) :
    ∃ i, i ≤ k ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases s : ∃ j, j < k ∧ P j
    · obtain ⟨j,l,p⟩ := s
      obtain ⟨i,e,q,r⟩ := ih j l p
      exact ⟨i,by omega,q,r⟩
    · exact ⟨k,Nat.le_refl _,h,fun j l p => s ⟨j,l,p⟩⟩

theorem treeThreshold (bdk : BDK35) (t : T) (k : Nat) : decision t k = true ↔ byMove t (k+1) := by
  rw [correct]
  constructor
  · rintro ⟨v,u,w,h⟩
    obtain ⟨j,l,p⟩ := leastBelow (P := fun i => Built i u) h
    have o : occurs t j := ⟨v,u,((keptIff _).1 u).mpr w,p⟩
    obtain ⟨i,e,q⟩ := leastBelow o
    exact ⟨i,(firstIff ..).mpr ((bdk ..).mpr q),by omega⟩
  · rintro ⟨j,h,l⟩
    obtain ⟨v,u,w,b,_⟩ := ((bdk ..).mp ((firstIff ..).mp h)).1
    exact ⟨v,u,((keptIff _).1 u).mp w,b.mono (by omega)⟩

theorem impossibleGame (bdk : BDK35) (t : T) : decision t (edges t) = false ↔ stallerFirst t = none := by
  constructor
  · intro h
    cases e : stallerFirst t with
    | none => rfl
    | some j =>
      have q := (treeThreshold bdk t (edges t+j)).mpr ⟨j,e,by omega⟩
      simp only [decision,Nat.min_eq_right (Nat.le_add_right _ _),Nat.min_self] at h q
      simp [h] at q
  · intro h
    cases q : decision t (edges t) with
    | false => rfl
    | true =>
      obtain ⟨_,e,_⟩ := (treeThreshold bdk ..).mp q
      simp [h] at e

theorem subdivisionGame (bdk : BDK35) (t : T) (k : Nat) : byMove (sd t) (k+1) ↔ Built k t :=
  (treeThreshold bdk ..).symm.trans (reverseTransfer t k)

theorem valueIff (t : T) (k : Nat) : byMove t (k+1) ↔ TreeGame.wins t (k+1) := by
  constructor
  · rintro ⟨j, h, l⟩
    exact TreeGame.mono ((firstIff t j).mp h).1 l
  · intro h
    obtain ⟨j, l, w, r⟩ := leastBelow (P := fun j => TreeGame.wins t (j+1)) h
    refine ⟨j, (firstIff t j).mpr ⟨w, fun i m => ?_⟩, by omega⟩
    cases i with
    | zero => exact TreeGame.zero t
    | succ i => exact r i (by omega)
