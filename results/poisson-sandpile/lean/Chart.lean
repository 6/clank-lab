import SweepRank
import Volume

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

structure Chart {d : Nat} (Q : Fin d → Prop) (m : Nat) where
  axis : Fin m → Fin d
  off : ∀ k, ¬ Q (axis k)
  all : ∀ i, ¬Q i → ∃ k, axis k = i
  inj : ∀ j k, axis j = axis k → j = k

theorem chart (Q : Fin d → Prop) : ∃ m : Nat, (m:Int) + weight Q = d ∧ Nonempty (Chart Q m) := by
  let l := (axes d).filter (fun i => decide (¬Q i))
  have cnt (a : List (Fin d)) :
      ((a.filter (fun i => decide (¬Q i))).length:Int) + total (bit Q) a = a.length := by
    induction a with
    | nil => simp [total]
    | cons i a ih =>
      by_cases h : Q i <;>
        simp only [bit,total,List.filter_cons,List.map_cons,List.sum_cons,List.length_cons,
          h,decide_not,decide_true,decide_false,
          Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,Int.natCast_add,
          Int.natCast_one] at ih ⊢ <;> omega
  refine ⟨l.length, by simpa [l,axes,weight] using cnt (axes d),⟨l.get,?_,?_,?_⟩⟩
  · intro k
    exact of_decide_eq_true (List.mem_filter.mp (l.get_mem k)).2
  · intro i hi
    exact List.mem_iff_get.mp (show i ∈ l by simp [l,axes,hi])
  · intro j k he
    have nd : l.Nodup := (List.nodup_finRange _).filter _
    exact Fin.ext (nd.eq_of_getElem_eq j.isLt k.isLt he)

namespace Chart
variable {Q : Fin d → Prop} {m : Nat} (C : Chart Q m)
variable (g : Stage d) (x z : Site d)

def lift (v : Detour.Point m) (i : Fin d) :=
  if h : Q i then z i else (g.I x i).lo + (v (C.all i h).choose : Int)

def read (y : Site d) (k : Fin m) := (y (C.axis k) - (g.I x (C.axis k)).lo).toNat

theorem stay (v : Detour.Point m) : fixed Q z (C.lift g x z v) := by
  intro i hi; simp [lift,hi]

theorem coord (v : Detour.Point m) (k : Fin m) :
    C.lift g x z v (C.axis k) = (g.I x (C.axis k)).lo + (v k : Int) := by
  have he := C.inj _ k (C.all (C.axis k) (C.off k)).choose_spec
  simp [lift,C.off k,he]

theorem eq_lift {y : Site d} (hy : g.par y = x) (fy : fixed Q z y) :
    C.lift g x z (C.read g x y) = y := by
  funext i
  by_cases h : Q i
  · exact (C.stay g x z _ i h).trans (fy i h).symm
  · obtain ⟨k,rfl⟩ := C.all i h
    rw [coord,read]; have := ((g.child x y).mp hy (C.axis k)).1; omega

theorem inject {v w : Detour.Point m} (eq : C.lift g x z v = C.lift g x z w) : v = w := by
  funext k
  have := congrFun eq (C.axis k)
  rw [coord,coord] at this; omega

theorem len (i : Fin d) : (g.I x i).hi - (g.I x i).lo = g.L - 1 := by
  simp only [Stage.I,Int.mul_add,Int.mul_one]; omega

theorem read_grid {y : Site d} (hy : g.par y = x) :
    Detour.Grid g.L.toNat (C.read g x y) := by
  intro k; unfold read
  have := ((g.child x y).mp hy (C.axis k)).2
  have := len g x (C.axis k)
  have := g.pos
  omega

theorem lift_par (hz : g.par z = x) {v : Detour.Point m} (hv : Detour.Grid g.L.toNat v) :
    g.par (C.lift g x z v) = x := by
  apply (g.child _ _).mpr
  intro i
  by_cases h : Q i
  · rw [C.stay _ _ _ _ i h]; exact (g.child _ _).mp hz i
  · obtain ⟨k,rfl⟩ := C.all i h
    rw [coord]
    unfold Interval.Contains
    have := len g x (C.axis k)
    specialize hv k; omega

theorem edge {v w : Detour.Point m} (e : Detour.Edge v w) :
    ∃ i, ¬Q i ∧ StepOn (C.lift g x z v) (C.lift g x z w) i := by
  obtain ⟨k,delta,same⟩ := e
  refine ⟨_,C.off k,?_,?_⟩
  · rw [coord,coord]; omega
  · intro i hi
    by_cases qi : Q i
    · rw [C.stay _ _ _ _ i qi,C.stay _ _ _ _ i qi]
    · obtain ⟨j,rfl⟩ := C.all i qi
      rw [coord,coord,same j (fun e => hi (e ▸ rfl))]
end Chart
end
end Sandpile.Lattice
