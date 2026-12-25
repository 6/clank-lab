import GridGonality.Grid

/-!
The statements of the paper, using only the definitions in `GridGonality/Defs.lean`.
-/

namespace Challenge
open GridGonality Finset

/-- Theorem 1: for `d ≥ 1` and side lengths `mᵢ ≥ 1`, the grid has divisorial gonality
`(∏ mᵢ) / max mᵢ`. -/
theorem grid_gonality {d : ℕ} (hd : 0 < d) (m : Fin d → ℕ) (hm : ∀ i, 0 < m i) :
    gonality (grid m) = (∏ i, m i) / univ.sup m :=
  GridGonality.grid_gonality hd m hm

/-- The minimum is attained and is a lower bound for every divisor of positive rank,
divisors with negative entries included. -/
theorem grid_gonality_explicit {d : ℕ} (m : Fin d → ℕ) (hm : ∀ i, 0 < m i) (i₀ : Fin d)
    (hmax : ∀ i, m i ≤ m i₀) :
    (∃ D : (∀ i, Fin (m i)) → ℤ, (∀ v, D v = 0 ∨ D v = 1) ∧ PosRank (grid m) D ∧
      ∑ v, D v = ((∏ i, m i) / m i₀ : ℕ)) ∧
    ∀ D : (∀ i, Fin (m i)) → ℤ, PosRank (grid m) D → ((∏ i, m i) / m i₀ : ℕ) ≤ ∑ v, D v :=
  ⟨⟨endLayer m i₀, fun v => by unfold endLayer; split_ifs <;> simp, endLayer_posRank m i₀,
    endLayer_deg m hm i₀⟩, fun D hD => grid_lower m hm hmax i₀ rfl D hD⟩

/-- Lemma 2: `L |∂S| ≥ min(4|S|, N, 4(N - |S|))` if all sides are at most `L`, where `bd` counts
the edges leaving `S`. In particular `|S| < N/4` or `|S| > 3N/4` if `L |∂S| < N`. -/
theorem edge_isoperimetry {d L : ℕ} (m : Fin d → ℕ) (hm : ∀ i, 0 < m i) (hL : ∀ i, m i ≤ L)
    (S : Finset (∀ i, Fin (m i))) :
    min (4 * S.card) (min (∏ i, m i) (4 * (∏ i, m i - S.card))) ≤ L * bd (grid m) S ∧
      (L * bd (grid m) S < ∏ i, m i → 4 * S.card < ∏ i, m i ∨ 3 * ∏ i, m i < 4 * S.card) :=
  ⟨GridGonality.edge_isoperimetry m hm hL S, cut_dichotomy m hm hL S⟩

/-- Lemma 3: with fewer than `N / L` chips, where `L` is the longest side, the burning closure of
some empty vertex `q` has more than `3N/4` vertices. -/
theorem burning {d L : ℕ} (m : Fin d → ℕ) (hm : ∀ i, 0 < m i) (hL : ∀ i, m i ≤ L)
    (i₀ : Fin d) (hi₀ : m i₀ = L) (c : (∀ i, Fin (m i)) → ℕ) (hc : L * ∑ v, c v < ∏ i, m i) :
    ∃ q, c q = 0 ∧ 3 * ∏ i, m i < 4 * (burnt (grid m) c q).card := by
  obtain ⟨q, h0, h⟩ := GridGonality.burning i₀ _ m rfl hm hL hi₀ c hc
  exact ⟨q, h0, h _ (mem_burnt _ c q) (burnt_closed _ c q)⟩

end Challenge

/-- info: 'Challenge.grid_gonality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.grid_gonality

/-- info: 'Challenge.grid_gonality_explicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.grid_gonality_explicit

/-- info: 'Challenge.edge_isoperimetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.edge_isoperimetry

/-- info: 'Challenge.burning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.burning
