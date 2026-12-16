import Geometry

/- A list covering the lattice ball.
   Multiplicities are harmless in the skip count. -/
namespace Potts
variable {d : Nat}

private def moves (x : V d) : List (V d) :=
  (List.finRange d).flatMap fun i => [step x i 1, step x i (-1)]

private theorem moves_length (x : V d) : (moves x).length = 2*d := by
  simp [moves, List.length_flatMap, List.map_const', Nat.mul_comm]

private theorem predecessor {x y : V d} (h : y ≠ x) :
    ∃ z, dist x z + 1 = dist x y ∧ y ∈ moves z := by
  classical
  have hex : ∃ i, y i ≠ x i := by
    apply Classical.byContradiction
    intro he
    exact h (funext fun i => Classical.byContradiction fun hn => he ⟨i,hn⟩)
  obtain ⟨i, hi⟩ := hex
  let s : Int := if x i < y i then -1 else 1
  let z := step y i s
  have sub : (x i - z i).natAbs + 1 = (x i - y i).natAbs := by
    simp only [z, step, ↓reduceIte, s]
    split <;> omega
  refine ⟨z, ?_, List.mem_flatMap.mpr ⟨i, List.mem_finRange _, ?_⟩⟩
  · have aux (is : List (Fin d)) (hn : is.Nodup) :
        (is.map fun j => (x j - z j).natAbs).sum + (if i ∈ is then 1 else 0) =
          (is.map fun j => (x j - y j).natAbs).sum := by
      induction is with
      | nil => simp
      | cons j js ih =>
        obtain ⟨hj,ht⟩ := List.nodup_cons.mp hn
        specialize ih ht
        by_cases he : i = j
        · subst j
          simp only [hj, ↓reduceIte] at ih
          simp only [List.map_cons, List.sum_cons, List.mem_cons_self, ↓reduceIte]
          omega
        · have hz : z j = y j := by simp [z, step, he]
          simp only [List.map_cons, List.sum_cons, hz, List.mem_cons, he, false_or]
          omega
    simpa [dist] using aux _ (List.nodup_finRange d)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    have back : y = step z i (-s) := by
      funext j
      by_cases hij : i = j <;> simp [z, step, hij] <;> omega
    by_cases hh : x i < y i
    · left
      simpa [s,hh] using back
    · right
      simpa [s,hh] using back

private def balls (x : V d) : Nat → List (V d)
  | 0 => [x]
  | n+1 => x :: (balls x n).flatMap moves

theorem ballList (hd : 0 < d) (x : V d) (n : Nat) :
    ∃ ys : List (V d), ys.length ≤ (2*d)^(n+1) ∧ ∀ y, dist x y ≤ n → y ∈ ys := by
  refine ⟨balls x n, Nat.le_of_lt ?_, ?_⟩
  · induction n with
    | zero => simp [balls]; omega
    | succ n ih =>
      simp only [balls, List.length_cons, List.length_flatMap, moves_length,
        List.map_const', List.sum_replicate_nat, Nat.pow_succ _ (n+1)]
      have he := Nat.mul_le_mul_right (2*d) (show (balls x n).length + 1 ≤ (2*d)^(n+1) from ih)
      rw [Nat.add_mul, Nat.one_mul] at he
      omega
  · induction n with
    | zero =>
      intro y hy
      by_cases he : y = x
      · simp [balls, he]
      obtain ⟨z,hz,_⟩ := predecessor he
      omega
    | succ n ih =>
      intro y hy
      by_cases he : y = x
      · simp [balls, he]
      obtain ⟨z,hz,hm⟩ := predecessor he
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨z,ih z (by omega),hm⟩)
end Potts
