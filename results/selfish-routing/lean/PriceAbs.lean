import WalkBudget
import ExRoads
import Flags

/-! From the two price envelopes in excursion (1) to the absolute payment
bound (2). The exceptional sites may be dependent. -/
namespace Traffic.PriceAbs
noncomputable section
open Finset

variable {g : Grid} {Φ : Prices g.m} {p : Profile g.m}

/-- The road from the bottom profile serves every site at zero delay.
The price on its tail is zero by normalization. -/
theorem signed_nonneg (h : Tests g Φ) (hp : g.has p) :
    0 ≤ ∑ i, p i * Φ.price p i := by
  have hb : g.has (flat g.m g.s) := fun _ => g.botMem
  have hs := WalkBudget.full_service h hb hp
    (Ordered.stamp_mono fun i => g.least _ (hp i))
  simpa [WalkBudget.total, WalkBudget.value, h.2.1, flat] using hs

/-- A nonnegative upper envelope for each signed payment suffices. -/
lemma weighted_of_upper (h : Tests g Φ) (hp : g.has p)
    {A : Profile g.m} {T : ℝ} (hn : ∀ i, 0 ≤ A i)
    (hu : ∀ i, p i * Φ.price p i ≤ A i) (ht : ∑ i, A i ≤ T) :
    WalkBudget.Weighted Φ (2 * T) p := by
  have aux : (∑ i, |p i * Φ.price p i|) ≤ ∑ i, (2 * A i - p i * Φ.price p i) := by
    apply sum_le_sum
    intro i _
    exact abs_le.mpr ⟨by linarith only [hn i], by linarith only [hu i]⟩
  rw [sum_sub_distrib, ← mul_sum] at aux
  unfold WalkBudget.Weighted
  linarith only [aux, signed_nonneg h hp, ht]

variable {b B U : ℝ} {W C : Profile g.m}

/-- Deterministic allowance for an exceptional set S. -/
theorem weighted (h : Tests g Φ) (hp : g.has p) (S : Finset (Fin g.m))
    (hb : 0 ≤ b) (hbU : b ≤ U) (hw : ∀ i, 0 ≤ W i) (hc : ∀ i, 0 ≤ C i)
    (hB : ∑ i, W i ≤ B)
    (ordinary : ∀ i ∉ S, p i ≤ b ∧ Φ.price p i ≤ W i)
    (exceptional : ∀ i ∈ S, p i ≤ U ∧ Φ.price p i ≤ C i) :
    WalkBudget.Weighted Φ (2 * (b * B + U * ∑ i ∈ S, C i)) p := by
  have hU := hb.trans hbU
  refine weighted_of_upper h hp
    (A := fun i => b * W i + U * (if i ∈ S then C i else 0)) ?_ ?_ ?_
  · intro i
    exact add_nonneg (mul_nonneg hb (hw i))
      (mul_nonneg hU (by
        split
        · exact hc i
        · exact le_rfl))
  · intro i
    have hi := g.pos.le.trans (g.least _ (hp i))
    by_cases hs : i ∈ S
    · rw [ite_eq_left hs]
      obtain ⟨hiU, hiC⟩ := exceptional i hs
      exact (mul_le_mul_of_nonneg_left hiC hi).trans
        ((mul_le_mul_of_nonneg_right hiU (hc i)).trans (le_add_of_nonneg_left (mul_nonneg hb (hw i))))
    · rw [ite_eq_right hs, mul_zero, add_zero]
      obtain ⟨hib, hiW⟩ := ordinary i hs
      exact (mul_le_mul_of_nonneg_left hiW hi).trans (mul_le_mul_of_nonneg_right hib (hw i))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
    simpa [filter_mem_eq_inter] using
      add_le_add (mul_le_mul_of_nonneg_left hB hb) (le_refl (U * ∑ i ∈ S, C i))

variable {m : ℕ} {α : Type} (P : V2.Law α) (S : α → Finset (Fin m))
    {r : ℝ}

/-- The weights are fixed across draws, so only marginal probabilities enter. -/
theorem avg_exceptional {C : Profile m} (hc : ∀ i, 0 ≤ C i)
    (hr : ∀ i, P.chance (fun a => i ∈ S a) ≤ r) :
    P.avg (fun a => ∑ i ∈ S a, C i) ≤ r * ∑ i, C i := by
  have he (a : α) : (∑ i ∈ S a, C i) =
      ∑ i, C i * V2.Law.flag (i ∈ S a) := by
    classical
    simp [V2.Law.flag, mul_ite]
  simp_rw [he]
  rw [P.linear univ (fun i a => C i * V2.Law.flag (i ∈ S a)), mul_sum]
  apply sum_le_sum
  intro i _
  rw [P.scale, mul_comm r]
  exact mul_le_mul_of_nonneg_left (hr i) (hc i)

/-- Mean of the numerical allowance in the deterministic bound. -/
theorem avg_allowance {C : Profile m} (hU : 0 ≤ U) (hc : ∀ i, 0 ≤ C i)
    (hr : ∀ i, P.chance (fun a => i ∈ S a) ≤ r) :
    P.avg (fun a => 2 * (b * B + U * ∑ i ∈ S a, C i)) ≤
      2 * (b * B + U * r * ∑ i, C i) := by
  rw [P.scale, P.add, P.const, P.scale, mul_assoc U r]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (avg_exceptional P S hc hr) hU)) zero_le_two

/-- Each exceptional site has a witness in its own fixed window. The windows
may overlap and may be clipped at the beginning of the profile. -/
theorem avg_window {C : Profile m} {K : ℕ} (hU : 0 ≤ U) (hc : ∀ i, 0 ≤ C i)
    (windows : Fin m → Finset (Fin m)) (short : ∀ i, (windows i).card ≤ K + 1)
    (high : Fin m → α → Prop) (hr : 0 ≤ r) (rare : ∀ j, P.chance (high j) ≤ r)
    (witness : ∀ a ∈ P.S, ∀ i ∈ S a, ∃ j ∈ windows i, high j a) :
    P.avg (fun a => 2 * (b * B + U * ∑ i ∈ S a, C i)) ≤
      2 * (b * B + U * (((K : ℝ) + 1) * r) * ∑ i, C i) := by
  apply avg_allowance P S hU hc
  intro i
  refine (P.sub (q := fun a => ∃ j ∈ windows i, high j a)
    (fun a ha => witness a ha i)).trans ((P.union (windows i) high).trans ?_)
  calc
    _ ≤ ∑ _j ∈ windows i, r := sum_le_sum fun j _ => rare j
    _ = ((windows i).card : ℝ) * r := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast short i) hr

/-- Excursion (2) for profiles in the support of the law. -/
theorem avg_weighted_window (X : α → Profile g.m) (E : α → Finset (Fin g.m))
    (h : Tests g Φ) (hp : ∀ a ∈ P.S, g.has (X a))
    (hb : 0 ≤ b) (hbU : b ≤ U) (hw : ∀ i, 0 ≤ W i) (hc : ∀ i, 0 ≤ C i)
    (hB : ∑ i, W i ≤ B)
    (ordinary : ∀ a ∈ P.S, ∀ i ∉ E a, X a i ≤ b ∧ Φ.price (X a) i ≤ W i)
    (exceptional : ∀ a ∈ P.S, ∀ i ∈ E a, X a i ≤ U ∧ Φ.price (X a) i ≤ C i)
    {K : ℕ} (windows : Fin g.m → Finset (Fin g.m))
    (short : ∀ i, (windows i).card ≤ K + 1)
    (hr : 0 ≤ r) (rare : ∀ j, P.chance (fun a => b < X a j) ≤ r)
    (witness : ∀ a ∈ P.S, ∀ i ∈ E a, ∃ j ∈ windows i, b < X a j) :
    P.avg (fun a => ∑ i, |X a i * Φ.price (X a) i|) ≤
      2 * (b * B + U * (((K : ℝ) + 1) * r) * ∑ i, C i) := by
  refine le_trans (P.mono ?_) (avg_window P E (hb.trans hbU) hc windows short
    (fun j a => b < X a j) hr rare witness)
  intro a ha
  exact weighted h (hp a ha) (E a) hb hbU hw hc hB (ordinary a ha) (exceptional a ha)

end
end Traffic.PriceAbs

#print axioms Traffic.PriceAbs.signed_nonneg
#print axioms Traffic.PriceAbs.weighted_of_upper
#print axioms Traffic.PriceAbs.weighted
#print axioms Traffic.PriceAbs.avg_exceptional
#print axioms Traffic.PriceAbs.avg_allowance
#print axioms Traffic.PriceAbs.avg_window
#print axioms Traffic.PriceAbs.avg_weighted_window
