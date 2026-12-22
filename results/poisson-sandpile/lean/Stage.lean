import AxisCount

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

structure Stage (d : Nat) where
  L : Int
  n : Int
  pos : 0 < L
  unit : 0 < n
  H : Int → Prop
  P : Int → Prop
  sub : ∀ z, P z → H z
  spacing : Spaced P (n*L)
  S : Family d (Hits n H)
  B : Family d (Hits n H)

namespace Stage
variable (g : Stage d)
def par (y : Site d) : Site d := fun i => y i / g.L
def I (x : Site d) (i : Fin d) : Interval :=
  ⟨g.L*x i,g.L*(x i+1)-1,by rw [Int.mul_add,Int.mul_one]; have := g.pos; omega⟩

theorem child (x y : Site d) : g.par y = x ↔ Inside (g.I x) y := by
  have h (i : Fin d) : g.par y i = x i ↔ (g.I x i).Contains (y i) := by
    unfold par
    rw [parent_coord g.pos]
    unfold I Interval.Contains InBlock
    dsimp only; omega
  exact ⟨fun e i => (h i).mp (congrFun e i),fun f => funext fun i => (h i).mpr (f i)⟩

def blocked (x : Site d) := deferred g.S g.B x

def doub (x : Site d) (i : Fin d) := Hits g.n g.P (x i)
def both (x : Site d) (i : Fin d) := Hits (g.n*g.L) g.P (x i)

theorem parent_hit {x y : Site d} (hy : g.par y = x) (i : Fin d)
    (hi : g.doub y i) : g.both x i := by
  obtain ⟨u,hu,lo,up⟩ := hi
  have ⟨a,b⟩ := (parent_coord g.pos).mp (congrFun hy i)
  have l := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt g.unit)
  have r := Int.mul_le_mul_of_nonneg_left (show y i + 1 ≤ g.L * (x i+1) by omega)
    (Int.le_of_lt g.unit)
  exact ⟨u,hu,by unfold InBlock; rw [Int.mul_assoc,Int.mul_assoc]; omega⟩

theorem unique {x : Site d} {i : Fin d} {u v : Int}
    (hu : (g.I x i).Contains u) (hv : (g.I x i).Contains v)
    (au : Hits g.n g.P u) (av : Hits g.n g.P v) : u = v := by
  apply target_unique g.unit g.spacing _ hu hv au av
  unfold I; dsimp only
  rw [show g.L * (x i + 1) - 1 + 1 - g.L * x i = g.L by
    rw [Int.mul_add,Int.mul_one]; omega]
  exact Int.le_refl _

theorem adjacent {x y : Site d} (hy : g.par y = x) (i : Fin d) (s : Bool) :
    g.par (move y i s) = x ∨ g.par (move y i s) = move x i s := by
  have he (j : Fin d) (hj : j ≠ i) : g.par (move y i s) j = x j := by
    rw [← hy]; simp [par,move,hj]
  by_cases same : g.par (move y i s) i = x i
  · exact .inl (funext fun j => if h : j = i then h.symm ▸ same else he j h)
  right
  funext j
  by_cases e : j = i
  · subst j
    have hj := (parent_coord g.pos).mp (congrFun hy i)
    unfold par at same ⊢
    rw [parent_coord g.pos] at same ⊢
    have := g.pos
    cases s <;> simp only [move,↓reduceIte,Bool.false_eq_true,InBlock,
      Int.mul_add,Int.mul_sub,Int.mul_one] at hj same ⊢ <;> omega
  · simpa only [(step x i s).2 j e] using he j e

variable (x : Site d) (F : Site d → Prop)

def goal (i : Fin d) := if h : ∃ u, (g.I x i).Contains u ∧ Hits g.n g.P u then
    h.choose else if F (move x i false) then (g.I x i).hi else (g.I x i).lo

theorem goal_in (i : Fin d) : (g.I x i).Contains (g.goal x F i) := by
  unfold goal
  split
  · rename_i h; exact h.choose_spec.1
  · have := (g.I x i).ordered
    unfold Interval.Contains; split <;> omega

theorem goal_hit {y : Site d} (hy : g.par y = x) (i : Fin d)
    (hi : g.doub y i) : g.goal x F i = y i := by
  have h := (g.child x y).mp hy i
  unfold goal
  split
  · rename_i hh; exact g.unique hh.choose_spec.1 h hh.choose_spec.2 hi
  · rename_i hh; exact (hh ⟨y i,h,hi⟩).elim

def val (y : Site d) (i : Fin d) :=
  if served F x i then g.L.toNat - (y i - g.goal x F i).natAbs else 0

def level (y : Site d) := score (g.val x F y)
def first (y z : Site d) := F (g.par z) ∨ g.par z = x ∧ g.level x F z < g.level x F y

theorem outward {y : Site d} (hy : g.par y = x) (i : Fin d) (s : Bool)
    (hi : served F x i) (ok : F (move x i s))
    (away : (y i - g.goal x F i).natAbs < (move y i s i - g.goal x F i).natAbs) :
    g.first x F y (move y i s) := by
  rcases g.adjacent hy i s with e|e
  · refine Or.inr ⟨e,score_step (i := i) ?_ ?_⟩
    · have ha := (g.child _ _).mp e i
      have hb := g.goal_in x F i
      have hw : (g.I x i).hi - (g.I x i).lo < g.L := by
        unfold I; dsimp only; rw [Int.mul_add,Int.mul_one]; omega
      unfold Interval.Contains at ha hb
      simp only [val,hi,↓reduceIte]
      omega
    · intro j hj; simp [val,(step y i s).2 j hj]
  · exact .inl (e.symm ▸ ok)

variable (dbl : ∀ i, g.both x i → ∀ s, F (move x i s))
include dbl
theorem ordinary {y : Site d} (hy : g.par y = x) (i : Fin d) (hi : served F x i) :
    ∃ s, g.first x F y (move y i s) := by
  have ha := (g.child _ _).mp hy i
  have go : (F (move x i false) ∧ y i ≤ g.goal x F i) ∨
      (F (move x i true) ∧ g.goal x F i ≤ y i) := by
    unfold goal
    split
    · rename_i h
      have hh : g.both x i := by
        let z := fun j => if j = i then h.choose else y j
        have hz : g.par z = x := by
          apply (g.child _ _).mpr; intro j; unfold z
          split
          · rename_i e; subst j; exact h.choose_spec.1
          · exact (g.child _ _).mp hy j
        exact g.parent_hit hz i (by simpa [doub,z] using h.choose_spec.2)
      have hf := dbl i hh false
      have ht := dbl i hh true
      by_cases le : y i ≤ h.choose
      · exact .inl ⟨hf,le⟩
      · exact .inr ⟨ht,by omega⟩
    · split
      · rename_i hf; exact .inl ⟨hf,ha.2⟩
      · rename_i hf; exact .inr ⟨hi.resolve_left hf,ha.1⟩
  rcases go with ⟨ok,le⟩|⟨ok,le⟩
  · exact ⟨false,g.outward x F hy i false hi ok (by simp [move]; omega)⟩
  · exact ⟨true,g.outward x F hy i true hi ok (by simp [move]; omega)⟩

theorem doubled {y : Site d} (hy : g.par y = x) (i : Fin d) (hi : g.doub y i)
    (s : Bool) (free : ¬g.blocked y) :
    g.first x F y (move y i s) ∧ ¬g.blocked (move y i s) := by
  have ok := dbl i (g.parent_hit hy i hi) s
  have hf := g.outward x F hy i s (serves ok) ok (by
    rw [g.goal_hit x F hy i hi]; cases s <;> simp [move] <;> omega)
  have hit := Hits.mono g.sub hi
  exact ⟨hf,fun h => h.elim
    (fun b => g.S.protected_axis (fun a => free (.inl a)) i hit ⟨_,step _ _ _,b⟩)
    (fun b => g.B.protected_axis (fun a => free (.inr a)) i hit ⟨_,step _ _ _,b⟩)⟩

#print axioms ordinary
#print axioms doubled
end Stage
end
end Sandpile.Lattice
