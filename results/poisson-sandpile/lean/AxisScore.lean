import Lattice

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

def score (v : Fin d → Nat) := ((axes d).map v).sum

theorem score_step {i : Fin d} {u v : Fin d → Nat}
    (smaller : u i < v i) (same : ∀ j, j ≠ i → u j = v j) : score u < score v := by
  have aux (l : List (Fin d)) :
      (l.map u).sum ≤ (l.map v).sum ∧ (i ∈ l → (l.map u).sum < (l.map v).sum) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons,List.mem_cons]
      by_cases e : j = i
      · subst j; omega
      · rw [same j e]; constructor
        · omega
        · rintro (h|h)
          · exact (e h.symm).elim
          · have := ih.2 h; omega
  exact (aux (axes d)).2 (List.mem_finRange i)

theorem score_cap {D : Nat} {v : Fin d → Nat} (small : ∀ i, v i ≤ D) :
    score v ≤ d * D := by
  have aux (l : List (Fin d)) : (l.map v).sum ≤ l.length * D := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := small j; omega
  simpa [score,axes] using aux (axes d)

theorem total_nonneg (P : Fin d → Prop) (l : List (Fin d)) :
    0 ≤ total (bit P) l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i l ih =>
    simp only [total,List.map_cons,List.sum_cons,bit] at ih ⊢
    split <;> omega

theorem one_loss {P : Fin d → Prop} (single : ∀ i j, ¬P i → ¬P j → i = j) :
    (d:Int) ≤ total (bit P) (axes d) + 1 := by
  have all (l : List (Fin d)) (h : ∀ i ∈ l, P i) : total (bit P) l = l.length := by
    induction l with
    | nil => simp [total]
    | cons i l ih =>
      specialize ih (fun j hj => h j (by simp [hj]))
      have hi : bit P i = 1 := by simp [bit, h i (by simp)]
      simp only [total,List.map_cons,List.sum_cons,hi,List.length_cons,
        Int.natCast_add,Int.natCast_one] at ih ⊢
      omega
  have aux (l : List (Fin d)) (nd : l.Nodup) : (l.length:Int) ≤ total (bit P) l + 1 := by
    induction l with
    | nil => simp [total]
    | cons i l ih =>
      obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
      specialize ih rest
      by_cases h : P i
      · have hi : bit P i = 1 := by simp [bit,h]
        simp only [total,List.map_cons,List.sum_cons,hi,List.length_cons,
          Int.natCast_add,Int.natCast_one] at ih ⊢
        omega
      · have full := all l (by
          intro j hj
          exact byContradiction fun ng => out ((single j i ng h) ▸ hj))
        have hi : bit P i = 0 := by simp [bit,h]
        simp only [total,List.map_cons,List.sum_cons,hi,List.length_cons,
          Int.natCast_add,Int.natCast_one] at full ⊢
        omega
  simpa [axes] using aux (axes d) (List.nodup_finRange d)

variable (L n : Nat → Int) (E : Nat → Site d → Prop) (H : Nat → Int → Prop)
theorem top_order (r : Nat) {gap : Int} (pos : 0 < n r)
    (sp : Spaced (H r) gap) (wide : 2 * n r ≤ gap) :
    ∃ rank : Site d → Nat, ∀ x, Meets (grid L n E H) r r 0 x (fun y => rank y < rank x) := by
  let v := fun (x : Site d) (i : Fin d) => if Hits (n r) (H r) (x i) then 1 else 0
  refine ⟨fun x => score (v x),?_⟩
  intro x
  refine ⟨total_nonneg _ _,?_⟩
  intro i hi s
  change Hits (n r) (H r) (x i) at hi
  obtain ⟨miss,same⟩ := step_incidence pos sp wide (step x i s) hi
  change score (v (move x i s)) < score (v x)
  apply score_step (i := i)
  · simp [v,hi,miss]
  · intro j hj; simp [v,same j hj]

#print axioms top_order
end
end Sandpile.Lattice
