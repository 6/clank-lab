import Hks.Final

/-! The square of `s` fixes a right-infinite word and has the same language, so the headline
holds for it too. -/

namespace HKS.Proof
open HKS

/-- No image under `s` begins with its own letter, so `s` fixes no right-infinite word. -/
theorem s_no_right_ray : ∀ l : X, (s l).head? ≠ some l := by decide

/-- `s ∘ s` is prolongable on `0`, and `s` ends the image of `0` with `0`. -/
theorem s2_prolongable : (it s 2 .z).head? = some .z ∧ (s .z).getLast? = some .z := by decide

theorem it_it (n : ℕ) (l : X) : it (it s 2) n l = it s (2 * n) l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [iterSucc, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, iterSucc, iterSucc,
      List.flatMap_assoc]
    congr 1; funext l; simp [it]

theorem it_split (a b : ℕ) (l : X) : it s (b + a) l = (it s b l).flatMap (it s a) := by
  induction a generalizing l with
  | zero => simp [it]
  | succ a ih =>
    rw [← Nat.add_assoc, iterSucc, ih, List.flatMap_assoc]
    congr 1; funext l; rw [iterSucc]

theorem s2_language (w : W) : legal (it s 2) w ↔ legal s w := by
  constructor
  · rintro ⟨n, l, r, t, e⟩
    exact ⟨2 * n, l, r, t, by rw [← it_it, e]⟩
  · rintro ⟨n, l, r, t, e⟩
    have up : ∃ b, (b = 0 ∨ b = 3) ∧ ∃ N, b + n = 2 * N := by
      rcases Nat.even_or_odd' n with ⟨N, h | h⟩
      · exact ⟨0, .inl rfl, N, by omega⟩
      · exact ⟨3, .inr rfl, N + 2, by omega⟩
    obtain ⟨b, hb, N, hN⟩ := up
    have mem : l ∈ it s b l := by
      rcases hb with rfl | rfl
      · simp [it]
      · cases l <;> decide
    obtain ⟨p, q, h⟩ := List.append_of_mem mem
    refine ⟨N, l, p.flatMap (it s n) ++ r, t ++ q.flatMap (it s n), ?_⟩
    rw [it_it, ← hN, it_split, h]
    simp [e]

/-- The frozen claim with `s` replaced by the prolongable rule `s ∘ s`. -/
theorem claim_square :
    prim (it s 2) ∧ unboundedPalindromes (it s 2) ∧
      ¬ ∃ f : Rule, prim f ∧ mirror f ∧ ∀ w, legal f w ↔ legal (it s 2) w := by
  obtain ⟨-, h2, h3⟩ := claim
  refine ⟨⟨3, by decide, ?_⟩, fun n => ?_, ?_⟩
  · intro l t
    rw [it_it, show 2 * 3 = 3 + 3 by rfl, it_split, List.mem_flatMap]
    exact ⟨l, by cases l <;> decide, by cases l <;> cases t <;> decide⟩
  · obtain ⟨w, a, b, c⟩ := h2 n
    exact ⟨w, (s2_language w).2 a, b, c⟩
  · rintro ⟨f, a, b, c⟩
    exact h3 ⟨f, a, b, fun w => (c w).trans (s2_language w)⟩

end HKS.Proof
