import LocalArc
import Busy

/-! Join the local rules for one road and bound its mass increments in each clock. -/
namespace Traffic.LocalArc
open Set PhaseRank

variable {m : ℕ} {c d : ℝ} {U V X : ℝ → ℝ}

private theorem join_phases (hm : 0 < m) {P : ℝ → ℝ → Prop}
    (join : ∀ {a b f}, P a b → P b f → P a f)
    (single : ∀ i : Fin m, P (time m i.val) (time m (i.val + 1))) : P 0 1 := by
  have prefix_ok (n : ℕ) (hn : n < m) : P (time m 0) (time m (n + 1)) := by
    induction n with
    | zero => exact single ⟨0, hn⟩
    | succ n ih => exact join (ih (Nat.lt_of_succ_lt hn)) (single ⟨n + 1, hn⟩)
  have h := prefix_ok (m - 1) (by omega)
  rw [Nat.sub_add_cancel hm, time_end hm, show time m 0 = 0 by simp [time]] at h
  exact h

theorem pieces (hm : 0 < m) (h : Local m c d U V X) :
    PointQueue.Pieces c d U V X 0 1 := by
  refine join_phases hm PointQueue.Pieces.join ?_
  intro i
  apply PointQueue.Pieces.single (time_mono m (Nat.le_succ i.val))
  exact (h i).imp_right And.left

/-- A common bound on the slopes gives a bound across arbitrarily many joins. -/
private theorem bound_of_slopes {W : ℝ → ℝ} {k : ℝ} (hm : 0 < m)
    (hw : MonotoneOn W (Icc 0 1))
    (hs : ∀ i : Fin m, ∃ s : ℝ, 0 ≤ s ∧ s ≤ k ∧
      ∀ z ∈ Icc (time m i.val) (time m (i.val + 1)),
        X z - s * W z = X (time m i.val) - s * W (time m i.val)) :
    ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      0 ≤ X b - X a ∧ X b - X a ≤ k * (W b - W a) := by
  let P := fun l r : ℝ => ∀ a b : ℝ, a ∈ Icc l r → b ∈ Icc l r → a ≤ b →
    0 ≤ X b - X a ∧ X b - X a ≤ k * (W b - W a)
  refine join_phases (P := P) hm ?_ ?_
  · intro l t r left right a b ha hb hab
    rcases le_total b t with hbt | htb
    · exact left a b ⟨ha.1, hab.trans hbt⟩ ⟨hb.1, hbt⟩ hab
    rcases le_total t a with hta | hat
    · exact right a b ⟨hta, ha.2⟩ ⟨htb, hb.2⟩ hab
    obtain ⟨l₁, l₂⟩ := left a t ⟨ha.1, hat⟩ ⟨ha.1.trans hat, le_rfl⟩ hat
    obtain ⟨r₁, r₂⟩ := right t b ⟨le_rfl, htb.trans hb.2⟩ ⟨htb, hb.2⟩ htb
    constructor
    · linarith only [l₁, r₁]
    · linarith only [l₂, r₂]
  · intro i a b ha hb hab
    obtain ⟨s, hs₀, hsk, eq⟩ := hs i
    have sub : Icc (time m i.val) (time m (i.val + 1)) ⊆ Icc (0 : ℝ) 1 := by
      apply Icc_subset_Icc
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · rw [← time_end hm]
        exact time_mono m i.isLt
    have dw := sub_nonneg.mpr (hw (sub ha) (sub hb) hab)
    have dx : X b - X a = s * (W b - W a) := by
      linarith only [eq a ha, eq b hb]
    rw [dx]
    exact ⟨mul_nonneg hs₀ dw, mul_le_mul_of_nonneg_right hsk dw⟩

/-- A finite sum dominates every nonnegative entry slope, counting idle phases as zero. -/
theorem boundU (hm : 0 < m) (hu : MonotoneOn U (Icc 0 1)) (h : Local m c d U V X) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      0 ≤ X b - X a ∧ X b - X a ≤ k * (U b - U a) := by
  have slopes (i : Fin m) : ∃ s : ℝ, 0 ≤ s ∧
      ∀ z ∈ Icc (time m i.val) (time m (i.val + 1)),
        X z - s * U z = X (time m i.val) - s * U (time m i.val) := by
    rcases h i with idle | busy
    · refine ⟨0, le_rfl, fun z hz => ?_⟩
      simpa only [zero_mul, sub_zero] using (idle z hz).2
    · exact busy.2
  choose s hs eq using slopes
  refine ⟨∑ i, s i, Finset.sum_nonneg (fun i _ => hs i), bound_of_slopes hm hu ?_⟩
  intro i
  exact ⟨s i, hs i, Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i), eq i⟩

/-- In the exit clock the capacity itself suffices, including across idle phases. -/
theorem rateV (hm : 0 < m) (hc : 0 ≤ c) (hv : MonotoneOn V (Icc 0 1))
    (h : Local m c d U V X) :
    ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      0 ≤ X b - X a ∧ X b - X a ≤ c * (V b - V a) := by
  refine bound_of_slopes hm hv ?_
  intro i
  rcases h i with idle | busy
  · refine ⟨0, le_rfl, hc, fun z hz => ?_⟩
    simpa only [zero_mul, sub_zero] using (idle z hz).2
  · exact ⟨c, hc, le_rfl, fun z hz => (busy.1 z hz).2⟩

theorem boundV (hm : 0 < m) (hc : 0 ≤ c) (hv : MonotoneOn V (Icc 0 1))
    (h : Local m c d U V X) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      0 ≤ X b - X a ∧ X b - X a ≤ k * (V b - V a) :=
  ⟨c, hc, rateV hm hc hv h⟩

end Traffic.LocalArc

#print axioms Traffic.LocalArc.pieces
#print axioms Traffic.LocalArc.boundU
#print axioms Traffic.LocalArc.rateV
#print axioms Traffic.LocalArc.boundV
