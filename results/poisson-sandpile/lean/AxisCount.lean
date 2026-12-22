import ReturnOrder

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

def weight (P : Fin d → Prop) : Int := total (bit P) (axes d)

theorem weight_mono {P Q : Fin d → Prop} (h : ∀ i, P i → Q i) :
    weight P ≤ weight Q := total_mono _ (fun i _ => bit_mono _ _ _ (h i))

theorem weight_all : weight (fun _ : Fin d => True) = (d:Int) := by
  have aux (l : List (Fin d)) : total (bit (fun _ => True)) l = l.length := by
    induction l with
    | nil => simp [total]
    | cons i l ih =>
      simp only [bit,total,List.map_cons,List.sum_cons,List.length_cons,
        Int.natCast_add, Int.natCast_one,↓reduceIte] at ih ⊢
      omega
  simpa [axes,weight] using aux (axes d)

theorem weight_or (P Q : Fin d → Prop) :
    weight (fun i => P i ∨ Q i) ≤ weight P + weight Q := by
  have h (i : Fin d) : bit (fun i => P i ∨ Q i) i ≤ bit P i + bit Q i := by
    by_cases hp : P i <;> by_cases hq : Q i <;> simp [bit,hp,hq]
  have m := total_mono (axes d) (fun i _ => h i)
  have aux (l : List (Fin d)) : total (fun i => bit P i + bit Q i) l =
      total (bit P) l + total (bit Q) l := by
    induction l with
    | nil => simp [total]
    | cons i l ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; omega
  rw [aux] at m; exact m

theorem weight_once {P : Fin d → Prop} (single : ∀ i j, P i → P j → i = j) :
    weight P ≤ 1 := by
  have none (l : List (Fin d)) (h : ∀ i ∈ l, ¬P i) : total (bit P) l = 0 := by
    induction l with
    | nil => simp [total]
    | cons i l ih =>
      specialize ih (fun j hj => h j (by simp [hj]))
      have hi : bit P i = 0 := by simp [bit, h i (by simp)]
      simp only [total,List.map_cons,List.sum_cons,hi] at ih ⊢
      omega
  have aux (l : List (Fin d)) (nd : l.Nodup) : total (bit P) l ≤ 1 := by
    induction l with
    | nil => simp [total]
    | cons i l ih =>
      obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
      specialize ih rest
      by_cases h : P i
      · have full := none l (fun j hj g => out ((single j i g h) ▸ hj))
        have hi : bit P i = 1 := by simp [bit,h]
        simp only [total,List.map_cons,List.sum_cons,hi] at full ⊢
        omega
      · have hi : bit P i = 0 := by simp [bit,h]
        simp only [total,List.map_cons,List.sum_cons,hi] at ih ⊢
        omega
  exact aux (axes d) (List.nodup_finRange d)

theorem weight_more {P Q : Fin d → Prop} (h : ∀ i, Q i → P i)
    {i : Fin d} (new : ¬Q i) (yes : P i) : weight Q < weight P := by
  have aux (l : List (Fin d)) (hi : i ∈ l) : total (bit Q) l < total (bit P) l := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      have le := total_mono (f := bit Q) (g := bit P) l (fun k _ => bit_mono _ _ _ (h k))
      rcases List.mem_cons.mp hi with rfl|inside
      · simp only [total,List.map_cons,List.sum_cons] at le ⊢
        simp only [bit,new,yes,↓reduceIte] at le ⊢
        omega
      · specialize ih inside
        have := bit_mono Q P j (h j)
        simp only [total,List.map_cons,List.sum_cons] at ih ⊢
        omega
  exact aux (axes d) (List.mem_finRange i)

def served (U : Site d → Prop) (x : Site d) (i : Fin d) :=
  U (move x i false) ∨ U (move x i true)

theorem serves {U : Site d → Prop} {x : Site d} {i : Fin d} {s : Bool}
    (h : U (move x i s)) : served U x i := by
  cases s
  · exact .inl h
  · exact .inr h

end
end Sandpile.Lattice
