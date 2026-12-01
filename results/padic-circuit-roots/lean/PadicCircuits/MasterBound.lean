import PadicCircuits.MasterLocations
import PadicCircuits.MasterWronskian

/-! Count all phase-constrained roots of a one-variable circuit master equation. -/

noncomputable section
open scoped Classical

namespace LocalFewnomial

open Gauss Polynomial
variable {p m : ℕ} [Fact p.Prime]

private theorem masterDenominator_eval₂_ne {K : Type*} [Field K] (f : ℚ_[p] →+* K)
    (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (u : K) (hu : ∀ i, u ≠ f (A i)) :
    (masterDenominator A e).eval₂ f u ≠ 0 := by
  change (∏ i, (X - C (A i)) ^ (-e i).toNat).eval₂ f u ≠ 0
  simp only [eval₂_finsetProd, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hu i))

/-- Charge the rational roots in one phase disk to the critical roots in its enlargement. -/
theorem phase_master_disk_count (A : Fin m → ℚ_[p]) (e : Fin m → ℤ)
    (hA : Function.Injective A) (he : ∃ i, e i ≠ 0) (c : ℚ_[p]) (hc : c ≠ 0)
    (d : Fin m → ℚ_[p]) (V : Finset ℚ_[p]) (b : ℚ_[p]) (j : Fin m)
    (hb : PhaseOne (d j * (b - A j))) (hnear : ∀ i, ‖b - A j‖ ≤ ‖b - A i‖)
    (hphase : ∀ x ∈ V, ∀ i, PhaseOne (d i * (x - A i)))
    (hroot : ∀ x ∈ V, c * ∏ i, (x - A i) ^ e i = 1)
    (hnorm : ∀ x ∈ V, ‖x - A j‖ = ‖b - A j‖) :
    V.card ≤ 16 + 2 * diskRootCountAt (criticalNumerator A e) b
      (‖(p : ℚ_[p]) * (b - A j)‖ * Real.sqrt (p : ℝ)) := by
  let P := masterNumerator A e c
  let Q := masterDenominator A e
  let h := (p : ℚ_[p]) * (b - A j)
  let r := ‖h‖ * Real.sqrt (p : ℝ)
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  let s : Set (PadicAlgCl p) := {z | ‖z - f b‖ ≤ r}
  have hb' := (mul_ne_zero_iff.mp hb.1).2
  have hh : h ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hb'
  have hr : r < ‖b - A j‖ := phase_disk_enlarged_lt (sub_ne_zero.mp hb')
  have hs : ∀ z ∈ s, ∀ i, z ≠ f (A i) := by
    intro z hz i hzi
    change ‖z - f b‖ ≤ r at hz
    rw [hzi, ← dist_eq_norm, dist_comm, padicClosure_dist] at hz
    exact (not_lt_of_ge ((hnear i).trans hz)) hr
  have hW : P.derivative * Q - P * Q.derivative ≠ 0 := masterWronskian_ne_zero A e hc hA he
  have hPQ : P - Q ≠ 0 := by
    intro hzero
    have heq := sub_eq_zero.mp hzero
    apply hW
    rw [heq, mul_comm Q.derivative Q, sub_self]
  have hrat (x : ℚ_[p]) (hx : x ∈ V) : ∀ i, x ≠ A i := fun i =>
    sub_ne_zero.mp ((mul_ne_zero_iff.mp (hphase x hx i).1).2)
  have hcount := card_le_diskRootCountAt V (P - Q) hPQ b ‖h‖ (by
    intro x hx
    have hq : Q.eval x ≠ 0 := by
      simpa only [eval₂_id] using masterDenominator_eval₂_ne (RingHom.id _) A e x (hrat x hx)
    have hval := (eval_masterNumerator_div_masterDenominator A e c x (hrat x hx)).trans (hroot x hx)
    rw [eval_sub]
    exact sub_eq_zero.mpr ((div_eq_one_iff_eq hq).mp hval)) (by
    intro x hx
    simpa only [h, norm_mul, sub_sub_sub_cancel_right] using
      norm_sub_le_of_same_phase (hphase x hx j) hb (hnorm x hx))
  have hdisk := diskRootCountAt_le_of_wronskian P Q b h hh hW (by
    intro z hz
    rw [eval_map]
    exact masterDenominator_eval₂_ne f A e z (hs z hz))
  have hw := masterWronskian_roots_filter_eq_criticalNumerator A e hc hA he s hs
  have hcards : diskRootCountAt (P.derivative * Q - P * Q.derivative) b r =
      diskRootCountAt (criticalNumerator A e) b r := congrArg Multiset.card hw
  exact (hcount.trans hdisk).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hcards.le) 16)

/-- The bound is uniform in the signed exponents, rational centers and prescribed phases. -/
theorem phase_master_bound (hp : 2 < p) (A : Fin m → ℚ_[p]) (e : Fin m → ℤ)
    (hm : 0 < m) (hA : Function.Injective A) (he : ∀ i, e i ≠ 0)
    (c : ℚ_[p]) (hc : c ≠ 0) (d : Fin m → ℚ_[p]) (S : Finset ℚ_[p])
    (hphase : ∀ x ∈ S, ∀ i, PhaseOne (d i * (x - A i)))
    (hroot : ∀ x ∈ S, c * ∏ i, (x - A i) ^ e i = 1) :
    S.card ≤ 256 * m * (1 + Nat.log p (2 * m)) := by
  let M := (exists_centerAssignment A e hm).some
  let B := S.image M.location
  let T := centerTraces (circuitMarks A e) (rationalCenters A)
  let rep (k : Finset (PadicAlgCl p) × ℤ) : ℚ_[p] :=
    if hk : k ∈ B then (Finset.mem_image.mp hk).choose else 0
  have rep_spec (k) (hk : k ∈ B) : rep k ∈ S ∧ M.location (rep k) = k := by
    simp only [rep, dite_eq_left hk]
    exact (Finset.mem_image.mp hk).choose_spec
  let j (k) := M.anchor (M.trace (rep k))
  let rad (k) := ‖(p : ℚ_[p]) * (rep k - A (j k))‖ * Real.sqrt (p : ℝ)
  let inside (k) (z : PadicAlgCl p) := ‖z - (rep k : PadicAlgCl p)‖ ≤ rad k
  have hoff (x) (hx : x ∈ S) (i) := (mul_ne_zero_iff.mp (hphase x hx i).1).2
  have hbound := circuitMarks_card A e hm
  apply marked_trace_budget S B T M.location Prod.fst (fun x hx => Finset.mem_image_of_mem _ hx) (by
    intro k hk
    exact ((congrArg Prod.fst (rep_spec k hk).2) ▸ M.trace_mem (rep k)))
    (closureRoots (criticalNumerator A e)) inside m (Nat.log p (2*m)) hbound.1 hbound.2
  · intro t _
    exact M.card_at_trace hp hA hm he S c hoff hroot t
  · intro k hk
    obtain ⟨hbS, hbloc⟩ := rep_spec k hk
    apply phase_master_disk_count A e hA ⟨⟨0, hm⟩, he _⟩ c hc d _ (rep k) (j k)
      (hphase _ hbS _) (M.nearest _)
    · intro x hx
      exact hphase x (Finset.mem_filter.mp hx).1
    · intro x hx
      exact hroot x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxS, hxloc⟩ := Finset.mem_filter.mp hx
      exact (M.radius_eq_of_location_eq (hbloc.trans hxloc.symm) (hoff _ hbS _) (hoff _ hxS _)).symm
  · intro k hk l hl z hz hz'
    by_contra hkl
    have hb := rep_spec k hk
    have hc' := rep_spec l hl
    have hdiff : M.location (rep k) ≠ M.location (rep l) := by rwa [hb.2, hc'.2]
    have hsep := M.separated hdiff (hoff _ hb.1 _) (hoff _ hc'.1 _)
    have hdis := smaller_disks_disjoint (phase_disk_enlarged_lt (sub_ne_zero.mp (hoff _ hb.1 (j k))))
      (phase_disk_enlarged_lt (sub_ne_zero.mp (hoff _ hc'.1 (j l)))) hsep
    exact Set.disjoint_left.mp hdis (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hz))
      (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hz'))

end LocalFewnomial
