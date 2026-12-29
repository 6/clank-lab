import GridCube
import GridLabels
import GridEdges

/-!
# Pasotti–Pellegrini sufficiency for all odd orders

The statement agrees with the earlier chain theorem with the chain
hypothesis removed. Index 0 is the prescribed hole. The two endpoint
maps take values in Fin (2*n), so adding one to each value labels the
remaining vertices of the cyclic group.
-/

namespace BacherPrimePower

theorem pasotti_pellegrini {v n : ℕ} (hv : v = 2 * n + 1) (L : Fin n → ℕ)
    (hr : ∀ j, 1 ≤ L j ∧ L j ≤ n)
    (ha : ∀ d : ℕ, d ∣ v → (Finset.univ.filter fun j => d ∣ L j).card ≤ (v - d) / 2) :
    ∃ pairs : Fin n → Fin (2*n) × Fin (2*n),
      Function.Injective (fun s : Fin n ⊕ Fin n =>
        Sum.elim (fun i => (pairs i).1) (fun i => (pairs i).2) s) ∧
      ∀ j : Fin n,
        let a : ℕ := (pairs j).1.succ.1
        let b : ℕ := (pairs j).2.succ.1
        let diff : ℕ := if a ≤ b then b - a else a - b
        min diff (v - diff) = L j := by
  subst v
  obtain ⟨x, y, hi, hc⟩ := GridParity.labelled_grid GridParity.Cube.binary L ha
  exact grid_edges L hr x y hi hc

#print axioms pasotti_pellegrini
end BacherPrimePower
