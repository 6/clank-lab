import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

namespace Exclusions

theorem no_exclusion {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (hsymm : ∀ u v, E u v → E v u)
    (r : V) (a : V → ℕ) (hpos : ∀ v, 0 < a v)
    (hasc : ∀ v, v ≠ r → ∃ u, E u v ∧ a v < a u)
    (hprop : ∀ i j, E i j → a i ≠ a j)
    (hroot : 2 * a r < ∑ v, if E r v then a v else 0) :
    ¬ ∃ K : Finset V, ∃ j k, j ∉ K ∧ k ∈ K ∧ E j k ∧ a j = 1 ∧ 2 ≤ a k ∧
      (∀ x y, x ∉ K → y ∈ K → E x y → x = j ∧ y = k) ∧
      (∀ y ∈ K, a k ∣ a y) ∧
      (∀ y ∈ K, 2 * a y = ∑ v, if E y v ∧ v ∈ K then a v else 0) := by
  rintro ⟨K, j, k, hj, hk, hjk, haj, hak, hcross, hdvd, hharm⟩
  -- The largest value on K occurs only at r (ascent and the single crossing).
  obtain ⟨m, hmK, hmax⟩ := Finset.exists_max_image K a ⟨k, hk⟩
  have hmr : m = r := by
    by_contra hne
    obtain ⟨u, hum, hlt⟩ := hasc m hne
    by_cases huK : u ∈ K
    · exact absurd (hmax u huK) (not_le.mpr hlt)
    · obtain ⟨rfl, rfl⟩ := hcross u m huK hmK hum
      omega
  rw [hmr] at hmK hmax
  by_cases hkr : k = r
  · -- k = r: every other vertex is strictly below r, so no neighbour of r in K
    -- is divisible by a r; the harmonic sum at r is 0.
    rw [hkr] at hdvd
    obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ a ⟨r, Finset.mem_univ _⟩
    have hglob : ∀ v, a v ≤ a r := by
      intro v
      by_cases hwr : w = r
      · rw [← hwr]; exact hw v (Finset.mem_univ _)
      · obtain ⟨u, -, hlt⟩ := hasc w hwr
        exact absurd (hw u (Finset.mem_univ _)) (not_le.mpr hlt)
    have hzero : (∑ v, if E r v ∧ v ∈ K then a v else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      split_ifs with hc
      · exfalso
        obtain ⟨hrv, hvK⟩ := hc
        have hvr : v ≠ r := fun h => hprop r v hrv (by rw [h])
        obtain ⟨u, -, hlt⟩ := hasc v hvr
        have h1 := hglob u
        have h2 := Nat.le_of_dvd (hpos v) (hdvd v hvK)
        omega
      · rfl
    have h3 := hharm r hmK
    have h4 := hpos r
    omega
  · -- k ≠ r: every neighbour of r lies in K, so the root sum equals 2 a r.
    have heq : (∑ v, if E r v then a v else 0) =
        ∑ v, if E r v ∧ v ∈ K then a v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hrv : E r v
      · have hvK : v ∈ K := by
          by_contra hvK
          exact hkr (hcross v r hvK hmK (hsymm _ _ hrv)).2.symm
        simp [hrv, hvK]
      · simp [hrv]
    have h3 := hharm r hmK
    omega

end Exclusions

#print axioms Exclusions.no_exclusion
