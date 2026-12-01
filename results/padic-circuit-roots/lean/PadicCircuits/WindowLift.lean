import PadicCircuits.WindowTrace
import PadicCircuits.WindowChain
import PadicCircuits.CircuitBound

/-! The window per-trace count lifted through the logarithmic counting chain.

Each theorem here repeats the proof of its logarithmic counterpart
(`CenterAssignment.card_at_trace`, `phase_master_bound`,
`GaleFactors.phase_affine_bound`, `uniformOddCircuitBound`) with the per-trace
constant `2 * (L + 1) + 3`, `L = ⌊log_p(2m)⌋`, replaced by `2 * (C + 1) + 3`,
`C = chainCount p L 1`. -/

noncomputable section
open scoped Classical

namespace LocalFewnomial

open Gauss Polynomial

section Master

variable {p m : ℕ} [Fact p.Prime]

namespace CenterAssignment
variable {A : Fin m → ℚ_[p]} {e : Fin m → ℤ} (M : CenterAssignment A e)

theorem card_at_trace_window (hp : 2 < p) (hA : Function.Injective A) (hm : 0 < m)
    (he : ∀ i, e i ≠ 0)
    (S : Finset ℚ_[p]) (c : ℚ_[p]) (hoff : ∀ x ∈ S, ∀ i, x - A i ≠ 0)
    (hroot : ∀ x ∈ S, c * ∏ i, (x - A i) ^ e i = 1) (T : Finset (PadicAlgCl p)) :
    ((S.image M.location).filter fun k => k.1 = T).card ≤
      2 * Window.chainCount p (Nat.log p (2 * m)) 1 + 5 := by
  let B := (S.image M.location).filter fun k => k.1 = T
  let a := A (M.anchor T)
  have hinj : Set.InjOn Prod.snd (B : Set (Finset (PadicAlgCl p) × ℤ)) := by
    intro k hk l hl hkl
    apply Prod.ext ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm) hkl
  change B.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  apply master_depths_at_trace_window hp A e hA hm he a c T
  intro t ht
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hB, hT⟩ := Finset.mem_filter.mp hk
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
  change M.trace x = T at hT
  have ha : a = A (M.anchor (M.trace x)) := by rw [hT]
  refine ⟨x - a, hoff x hx _, ?_, ?_, ?_⟩
  · rw [ha]; rfl
  · rw [ha, M.marked x, hT]
  · simpa only [add_sub_cancel] using hroot x hx

end CenterAssignment

/-- `phase_master_bound` with the window constant. -/
theorem phase_master_bound_window (hp : 2 < p) (A : Fin m → ℚ_[p]) (e : Fin m → ℤ)
    (hm : 0 < m) (hA : Function.Injective A) (he : ∀ i, e i ≠ 0)
    (c : ℚ_[p]) (hc : c ≠ 0) (d : Fin m → ℚ_[p]) (S : Finset ℚ_[p])
    (hphase : ∀ x ∈ S, ∀ i, PhaseOne (d i * (x - A i)))
    (hroot : ∀ x ∈ S, c * ∏ i, (x - A i) ^ e i = 1) :
    S.card ≤ 256 * m * (1 + Window.chainCount p (Nat.log p (2 * m)) 1) := by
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
    (closureRoots (criticalNumerator A e)) inside m (Window.chainCount p (Nat.log p (2 * m)) 1)
    hbound.1 hbound.2
  · intro t _
    have := M.card_at_trace_window hp hA hm he S c hoff hroot t
    omega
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

end Master

namespace GaleFactors

variable {p k : ℕ} [Fact p.Prime]
variable (q d : Fin k → ℚ_[p]) (β : Fin k → ℤ)

/-- `phase_affine_bound` with the window constant. -/
theorem phase_affine_bound_window (hp : 2 < p) (u₀ : ℚ_[p])
    (hnz : ∀ i, q i + d i * u₀ ≠ 0)
    (hlog : ∑ i, (β i : ℚ_[p]) * d i / (q i + d i * u₀) ≠ 0)
    (S : Finset ℚ_[p]) (hphase : ∀ u ∈ S, ∀ i, PhaseOne (q i + d i * u))
    (hprod : ∀ u ∈ S, ∏ i, (q i + d i * u) ^ β i = 1) :
    S.card ≤ 256 * k * (1 + Window.chainCount p (Nat.log p (2 * k)) 1) := by
  let U := active q d β
  have hne : U ≠ ∅ := by
    intro h
    have heq := log_sum_eq q d β u₀ hnz
    change _ = ∑ a ∈ U, _ at heq
    rw [h, Finset.sum_empty] at heq
    exact hlog heq
  have hm := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  let E := U.equivFin.symm
  let A (t : Fin U.card) : ℚ_[p] := (E t).val
  let e (t : Fin U.card) := weight q d β (A t)
  have hA : Function.Injective A := Subtype.val_injective.comp E.injective
  have hmem (t) : A t ∈ active q d β := (E t).property
  have he (t) : e t ≠ 0 := (Finset.mem_filter.mp (hmem t)).2
  have hindex (t) : ∃ i ∈ moving d, center q d i = A t :=
    Finset.mem_image.mp (Finset.mem_filter.mp (hmem t)).1
  let index (t) := (hindex t).choose
  have hi (t) : index t ∈ moving d ∧ center q d (index t) = A t := (hindex t).choose_spec
  have H := phase_master_bound_window hp A e hm hA he (scalar q d β) (scalar_ne_zero q d β u₀ hnz)
    (fun t => d (index t)) S (by
      intro u hu t
      have hr := hphase u hu (index t)
      rwa [factor q d u _ (Finset.mem_filter.mp (hi t).1).2, (hi t).2] at hr) (by
      intro u hu
      have hpr := prod_eq q d β u (fun i => (hphase u hu i).1)
      have ht : ∏ t, (u - A t) ^ e t = ∏ a ∈ U, (u - a) ^ weight q d β a := by
        rw [Finset.prod_subtype U (fun _ => Iff.rfl)]
        exact E.prod_comp (fun a => (u - a.val) ^ weight q d β a.val)
      rw [ht, ← hpr, hprod u hu])
  have hcard : U.card ≤ k := by
    calc
      U.card ≤ ((moving d).image (center q d)).card := Finset.card_filter_le _ _
      _ ≤ (moving d).card := Finset.card_image_le
      _ ≤ k := by simpa using Finset.card_le_univ (moving d)
  exact H.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcard)
    (Nat.add_le_add_left (Window.chainCount_mono p
      (Nat.log_mono_right (Nat.mul_le_mul_left 2 hcard)) 1) 1))

end GaleFactors

/-- The window form of `UniformOddCircuitBound`. -/
def UniformOddCircuitBoundWindow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : Odd p) (n : ℕ) (_ : 1 ≤ n)
    (F : CircuitSystem p n) (roots : Finset (Fin n → ℚ_[p])),
    (∀ x ∈ roots, F.eligible x) →
    roots.card ≤ 256 * (n + 1) * (1 + Window.chainCount p (Nat.log p (2 * n + 2)) 1)

open Matrix in
theorem uniformOddCircuitBound_window : UniformOddCircuitBoundWindow := by
  intro p _ hp n _ F S hS
  obtain hS0 | ⟨x₀, hx₀⟩ := S.eq_empty_or_nonempty
  · simp [hS0]
  obtain ⟨hphase₀, hroot₀, hdet₀⟩ := hS x₀ hx₀
  have hnz₀ (j) := (hphase₀ j).1
  obtain ⟨t, hC, hE⟩ := F.exists_commonMinor_pivot hnz₀ hroot₀ hdet₀
  obtain ⟨β, ht, hrel⟩ := exists_circuit_relation F.exponentDiff t hE
  let Y := F.normalizedPoint
  let u (x) := Y x t
  obtain ⟨q, d, hd, hCd, hline⟩ := exists_coefficient_line F.normalizedCoefficient t hC (Y x₀)
  have hy (x) (hx : x ∈ S) (i) : Y x i = q i + d i * u x := by
    apply hline
    funext j
    apply add_left_cancel (a := F.coefficient j 0)
    exact (F.normalized_eq_zero (hS x hx).1 (hS x hx).2.1 j).trans
      (F.normalized_eq_zero hphase₀ hroot₀ j).symm
  have hphas (x) (hx : x ∈ S) (i) : PhaseOne (q i + d i * u x) := by
    rw [← hy x hx i]
    exact F.phaseOne_normalizedPoint (hS x hx).1 i
  have hprod (x) (hx : x ∈ S) : ∏ i, (q i + d i * u x) ^ β i = 1 := by
    simp_rw [← hy x hx]
    exact product_of_circuit_relation _ _ hrel x (fun j => ((hS x hx).1 j).1)
  have hlog : ∑ i, (β i : ℚ_[p]) * d i / (q i + d i * u x₀) ≠ 0 := by
    simp_rw [← hy x₀ hx₀]
    exact circuit_log_ne_zero F.normalizedCoefficient F.exponentDiff t hE β ht hrel (Y x₀) d
      (fun i => (F.phaseOne_normalizedPoint hphase₀ i).1) hd hCd
      (F.det_normalizedJacobian_ne_zero hnz₀ hroot₀ hdet₀)
  have hinj : Set.InjOn u (S : Set (Fin n → ℚ_[p])) := by
    intro x hx y hy' hxy
    apply eq_of_monomial_rows_eq_of_minor hp F.exponentDiff t.succAbove hE (hS x hx).1 (hS y hy').1
    intro i
    exact (hy x hx i).trans ((congrArg (fun z => q i + d i * z) hxy).trans (hy y hy' i).symm)
  have hp' : 2 < p := by
    have h₂ := (Fact.out : p.Prime).two_le
    obtain ⟨a, ha⟩ := hp
    omega
  have hbound := GaleFactors.phase_affine_bound_window q d β hp' (u x₀)
    (fun i => (hphas x₀ hx₀ i).1) hlog
    (S.image u) (by rintro v hv; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv; exact hphas x hx)
    (by rintro v hv; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv; exact hprod x hx)
  rw [Finset.card_image_of_injOn hinj] at hbound
  simpa only [Nat.mul_add, Nat.mul_one] using hbound

end LocalFewnomial
