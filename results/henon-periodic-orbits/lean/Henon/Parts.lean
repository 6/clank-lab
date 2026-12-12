import Henon.Transfer

/-!
# Parts: the sets `I(K, N)`, the corollary, and the endpoint with the search in parts
-/

namespace Henon

theorem partIdx_union' (L N : ℕ) (hN : 1 ≤ N) :
    (Finset.Icc 1 N).biUnion (fun K => partIdx L K N) = Finset.range L := by
  have hNL : N * L / N = L := Nat.mul_div_cancel_left L (by omega)
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_Icc, partIdx, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨K, ⟨hK1, hKN⟩, h1, h2⟩
    calc i < K * L / N := h2
      _ ≤ N * L / N := Nat.div_le_div_right (Nat.mul_le_mul_right L hKN)
      _ = L := hNL
  · intro hi
    have hex : ∃ K, i < K * L / N := ⟨N, by rw [hNL]; exact hi⟩
    have hK : i < Nat.find hex * L / N := Nat.find_spec hex
    have hK0 : Nat.find hex ≠ 0 := by
      intro h0; rw [h0, zero_mul, Nat.zero_div] at hK; omega
    have hKmin : ¬ (i < (Nat.find hex - 1) * L / N) := Nat.find_min hex (by omega)
    have hKN : Nat.find hex ≤ N := Nat.find_min' hex (by rw [hNL]; exact hi)
    exact ⟨Nat.find hex, ⟨by omega, hKN⟩, by omega, hK⟩

theorem partIdx_disjoint' (L N : ℕ) {K K' : ℕ} (hK : 1 ≤ K) (hKK' : K < K') :
    Disjoint (partIdx L K N) (partIdx L K' N) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [partIdx, Finset.mem_Ico] at h1 h2
  have : K * L / N ≤ (K' - 1) * L / N :=
    Nat.div_le_div_right (Nat.mul_le_mul_right L (by omega))
  omega

theorem partIdx_halve' (L N : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    partIdx L K N = partIdx L (2 * K - 1) (2 * N) ∪ partIdx L (2 * K) (2 * N) ∧
      Disjoint (partIdx L (2 * K - 1) (2 * N)) (partIdx L (2 * K) (2 * N)) := by
  have e1 : (2 * K - 1 - 1) * L / (2 * N) = (K - 1) * L / N := by
    rw [show (2 * K - 1 - 1) * L = 2 * ((K - 1) * L) by
      rw [show 2 * K - 1 - 1 = 2 * (K - 1) by omega]; ring]
    exact Nat.mul_div_mul_left _ _ (by norm_num)
  have e2 : 2 * K * L / (2 * N) = K * L / N := by
    rw [mul_assoc]; exact Nat.mul_div_mul_left _ _ (by norm_num)
  have le1 : (K - 1) * L / N ≤ (2 * K - 1) * L / (2 * N) := by
    rw [← e1]; exact Nat.div_le_div_right (Nat.mul_le_mul_right L (by omega))
  have le2 : (2 * K - 1) * L / (2 * N) ≤ K * L / N := by
    rw [← e2]; exact Nat.div_le_div_right (Nat.mul_le_mul_right L (by omega))
  simp only [partIdx]
  rw [e1, e2]
  exact ⟨(Finset.Ico_union_Ico_eq_Ico le1 le2).symm, Finset.Ico_disjoint_Ico_consecutive _ _ _⟩

theorem searched_of_parts' {a b : ℝ} {p L : ℕ} {leaf : ℕ → Set (ℝ × ℝ)} {r : ℕ}
    (I : Fin r → Finset ℕ) (hcover : ∀ i : ℕ, i < L → (leaf i).Nonempty → ∃ j : Fin r, i ∈ I j)
    (hs : ∀ j : Fin r, Searched a b (CoreOn leaf (I j)) p) :
    Searched a b (CoreOn leaf (Finset.range L)) p := by
  intro x hx hper hpt
  simp only [CoreOn, Set.mem_iUnion, Finset.mem_range] at hpt
  obtain ⟨i, hi, hmem⟩ := hpt
  obtain ⟨j, hj⟩ := hcover i hi ⟨_, hmem⟩
  exact hs j x hx hper (by simp only [CoreOn, Set.mem_iUnion]; exact ⟨i, hj, hmem⟩)

theorem main_of_parts' {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {N L : ℕ} {E : Set (ℝ × ℝ)}
    {leaf : ℕ → Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E (CoreOn leaf (Finset.range L)) B)
    (parts : ∀ p : ℕ, 1 ≤ p → p ≤ N → ∃ (r : ℕ) (I : Fin r → Finset ℕ),
      (∀ i : ℕ, i < L → (leaf i).Nonempty → ∃ j : Fin r, i ∈ I j) ∧
        ∀ j : Fin r, Searched a b (CoreOn leaf (I j)) p) :
    Claim a b N :=
  main_of_inputs' ha hb0 hb1 hg hσ0 hσ1 ⟨cert, fun p hp hpN => by
    obtain ⟨r, I, hcov, hs⟩ := parts p hp hpN
    exact searched_of_parts' I hcov hs⟩

end Henon
