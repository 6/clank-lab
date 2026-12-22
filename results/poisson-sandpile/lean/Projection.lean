import RepairBox
import Endpoints

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Packing
variable {D N R : Nat} {A M : Region d}

theorem net_exists {r : Nat} (fit : Fits r N A) :
    ∃ l : List (Site d), l.length ≤ N ∧ ∀ x, A x → ∃ y ∈ l, Near r x y := by
  suffices ∀ k (l : List (Site d)), N ≤ l.length+k → (∀ x ∈ l, A x) →
      Packing.Separated r l →
      ∃ w : List (Site d), w.length ≤ N ∧ ∀ x, A x → ∃ y ∈ w, Near r x y from
    this N [] (by simp) (by simp) .nil
  intro k
  induction k with
  | _ =>
    intro l hk hl hs
    by_cases good : ∀ x, A x → ∃ y ∈ l, Near r x y
    · exact ⟨l,fit l hl hs,good⟩
    obtain ⟨x,hx⟩ := not_forall.mp good
    have ha : A x := by apply byContradiction; intro h; exact hx fun u => (h u).elim
    have hm : ∀ y ∈ x::l, A y := by
      intro y hy; rcases List.mem_cons.mp hy with rfl|h
      · exact ha
      · exact hl y h
    have sep : Packing.Separated r (x::l) :=
      List.pairwise_cons.mpr ⟨fun y hy near => hx fun _ => ⟨y,hy,near⟩,hs⟩
    first
    | (have := fit _ hm sep; simp only [List.length_cons] at *; omega)
    | (rename_i k ih; exact ih _ (by simp only [List.length_cons]; omega) hm sep)

def band (D : Nat) (i : Fin d) (x : Site d) :=
  (List.range (20*D+1)).map (fun k : Nat => x i - 10*D + (k:Int))
def cells (n : Nat) (z : Int) :=
  (List.range n).map (fun k : Nat => (n:Int)*z+k)

theorem uniform {α β : Type} (l : List α) (f : α → List β)
    (n : Nat) (h : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.length_append,h,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm n]

theorem cells_mem {n : Nat} (hn : 0 < n) (z u : Int) :
    u ∈ cells n z ↔ u / n = z := by
  rw [cells,List.mem_map,parent_coord (by omega)]
  unfold InBlock
  rw [Int.mul_add,Int.mul_one]
  constructor
  · rintro ⟨k,hk,rfl⟩; have := List.mem_range.mp hk; omega
  · rintro ⟨a,b⟩
    exact ⟨(u-n*z).toNat,List.mem_range.mpr (by omega),by omega⟩

def Project (A : Region d) (n : Nat) (i : Fin d) (u : Int) :=
  ∃ x, A x ∧ u/(n:Int) = x i

theorem projection {n : Nat} (hn : 0 < n) (h : Candidate M (10*D) R N A) (i : Fin d) :
    ∃ l : List Int, l.length ≤ (20*D+1)*N*n ∧ ∀ u, u ∈ l ↔ Project A n i u := by
  obtain ⟨w,hw,net⟩ := net_exists h.fits
  let l := (w.flatMap (band D i)).flatMap (cells n)
  refine ⟨l.filter (fun u => decide (Project A n i u)),Nat.le_trans
    (List.length_filter_le _ _) ?_,?_⟩
  · unfold l
    rw [uniform _ _ n (by intro; simp [cells]),uniform _ _ (20*D+1) (by intro; simp [band]),
      Nat.mul_comm w.length]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
  · intro u; simp only [List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun pr => ⟨?_,pr⟩⟩
    obtain ⟨x,hx,eq⟩ := pr
    obtain ⟨y,hy,near⟩ := net _ hx
    refine List.mem_flatMap.mpr ⟨x i,List.mem_flatMap.mpr ⟨y,hy,?_⟩,(cells_mem hn _ _).mpr eq⟩
    have := near i
    exact List.mem_map.mpr ⟨(x i-y i+10*D).toNat,List.mem_range.mpr (by omega),by omega⟩

#print axioms projection
end
end Sandpile.Lattice
