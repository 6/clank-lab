import ZrhCaterpillar

/-! The family in Theorem 1, expressed in the spine-and-leaf representation.
Leaf indices start at zero and vary independently. -/
namespace Challenge

open ZrhCaterpillar

theorem closedNeighborhood (m r j₀ j₃ : Nat)
    (hm : 2 ≤ m) (h₀ : j₀ < m) (h₃ : j₃ < m) (hr : 5 ≤ r) (hmax : r ≤ 3 * m + 1) :
    (spineDeg (T_m m) 0 = m + 1 ∧
      spineDeg (T_m m) 1 = 2 ∧
      spineDeg (T_m m) 2 = m + 1 ∧
      spineDeg (T_m m) 3 = m + 2 ∧
      spineDeg (T_m m) 4 = m + 1) ∧
    leafStarCount (T_m m) 3 j₃ r < leafStarCount (T_m m) 0 j₀ r ∧
    spineStarCount (T_m m) 2 r < leafStarCount (T_m m) 0 j₀ r ∧
    spineStarCount (T_m m) 3 r < leafStarCount (T_m m) 0 j₀ r ∧
    spineStarCount (T_m m) 4 r < leafStarCount (T_m m) 0 j₀ r := by
  obtain ⟨_, stars⟩ := tm_refutes_all_r m j₀ j₃ r hm h₀ h₃ hr hmax
  exact ⟨tm_degrees m hm, stars⟩

/-- Choosing the parameter from the rank ensures the Holroyd–Talbot bound. -/
theorem holroydTalbotRange (r : Nat) (hr : 5 ≤ r) :
    ∀ S : CatSubset, isMaximalIndep (T_m (2 * r - 3)) S = true → 2 * r ≤ setSize S := by
  have hm : 2 ≤ 2 * r - 3 := by omega
  intro S hS
  have hsize := (tm_mu_eq (2 * r - 3) hm).2 S hS
  omega

end Challenge
