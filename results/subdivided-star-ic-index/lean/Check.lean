import Main
import Star.Loss

/-! Checks of the statement, small examples of the definitions, and the axioms used. -/

namespace SubdividedStar

open Classical in
/-- The statement in full, with no abbreviation except the graph `star n`. -/
example : ∀ n, 4 ≤ n → IsGreatest {s | ∃ f : Option (Fin n × Bool) → ℕ,
    ((∀ v, 0 < f v) ∧ ∀ k, 1 ≤ k → k ≤ ∑ v, f v →
      ∃ H : (star n).Subgraph, H.Connected ∧ ∑ v with v ∈ H.verts, f v = k) ∧
    ∑ v, f v = s} (3 ^ n + 3) := icIndex_eq

/-- The center is adjacent to the inner vertex of every arm and to nothing else. -/
example (n : ℕ) (i : Fin n) : (star n).Adj none (some (i, false)) := adj_center.mpr ⟨i, rfl⟩
example (n : ℕ) (i : Fin n) : ¬ (star n).Adj none (some (i, true)) := by simp [adj_center]

/-- On each arm the inner vertex is adjacent to the far end. Different arms are not joined. -/
example (n : ℕ) (i : Fin n) : (star n).Adj (some (i, true)) (some (i, false)) := adj_far.mpr rfl
example : ¬ (star 2).Adj (some (0, false)) (some (1, true)) := fun h => by simpa using adj_arm h

/-- With one arm the graph is a path with three vertices. The labels 1, 3, 2 in this order
give the sums 1, 3, 2, 4, 5 and 6. -/
example : IsICColoring (star 1) (fun v => v.elim 1 fun p => if p.2 then 2 else 3) := by
  rw [isICColoring_iff]
  have e : arms (n := 1) (fun v => v.elim 1 fun p => if p.2 then 2 else 3) = [(3, 2)] := rfl
  rw [e]
  refine ⟨by decide, by decide, fun x hx h => ?_⟩
  have h : x ≤ 6 := h
  have m : ((3, 2) : Spider.Arm) ∈ [((3, 2) : Spider.Arm)] := by simp
  interval_cases x
  · exact .center (.omitArm _ .none)
  · exact .arm (.outer _ m)
  · exact .arm (.inner _ m)
  · exact .center (.inner _ .none)
  · exact .arm (.both _ m)
  · exact .center (.both _ .none)

/-- info: 'SubdividedStar.icIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms icIndex_eq

/-- info: 'Spider.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spider.steps

/-- info: 'SubdividedStar.lemma_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemma_two

end SubdividedStar
