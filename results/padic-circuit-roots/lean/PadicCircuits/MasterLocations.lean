import PadicCircuits.MasterDepth
import PadicCircuits.ScaledDisk
import PadicCircuits.TraceCount

/-! Assign each rational parameter one marked trace, one depth, and one canonical center. -/

noncomputable section
open scoped Classical

namespace LocalFewnomial

open Gauss
variable {p m : ℕ} [Fact p.Prime]

/-- A trace uses the same rational center for every parameter that yields it. -/
structure CenterAssignment (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) where
  trace : ℚ_[p] → Finset (PadicAlgCl p)
  anchor : Finset (PadicAlgCl p) → Fin m
  nearest : ∀ u i, ‖u - A (anchor (trace u))‖ ≤ ‖u - A i‖
  marked : ∀ u, ballTrace (circuitMarks A e) (A (anchor (trace u)) : PadicAlgCl p)
    ‖u - A (anchor (trace u))‖ = trace u

theorem exists_centerAssignment (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (hm : 0 < m) :
    Nonempty (CenterAssignment A e) := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  let U := circuitMarks A e
  let C := rationalCenters A
  let i₀ : Fin m := ⟨0,hm⟩
  have hex (u : ℚ_[p]) : ∃ j : Fin m, ∀ i, ‖u - A j‖ ≤ ‖u - A i‖ := by
    obtain ⟨j, _, hj⟩ := (Finset.univ : Finset (Fin m)).exists_min_image (fun i => ‖u - A i‖)
      ⟨i₀, Finset.mem_univ _⟩
    exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩
  let j (u : ℚ_[p]) := (hex u).choose
  let T (u : ℚ_[p]) := ballTrace U (f (A (j u))) (dist (f u) (f (A (j u))))
  let b (t : Finset (PadicAlgCl p)) := if h : ∃ i, f (A i) ∈ t then h.choose else i₀
  have hmark (u : ℚ_[p]) : ∃ i, f (A i) ∈ T u := by
    refine ⟨j u, (mem_ballTrace _ _ _ _).mpr ⟨Finset.mem_union_left _ (mem_rationalCenters A _), ?_⟩⟩
    simp [dist_nonneg]
  have hb (u : ℚ_[p]) : f (A (b (T u))) ∈ T u := by
    change f (A (if h : ∃ i, f (A i) ∈ T u then h.choose else i₀)) ∈ T u
    split
    next h => exact h.choose_spec
    next h => exact (h (hmark u)).elim
  have hmin (u : ℚ_[p]) (x : PadicAlgCl p) (hx : x ∈ C) :
      dist (f u) (f (A (j u))) ≤ dist (f u) x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simpa only [f, padicClosure_dist] using (hex u).choose_spec i
  have hr (u : ℚ_[p]) := nearest_trace_reanchor U C (f u) (f (A (j u))) (f (A (b (T u))))
    (hmin u) (mem_rationalCenters A _) (hb u)
  refine ⟨⟨T, b, ?_, ?_⟩⟩
  · intro u i
    have h := (hr u).1.le.trans (hmin u _ (mem_rationalCenters A i))
    simpa only [f, padicClosure_dist] using h
  · intro u
    rw [← padicClosure_dist]
    exact (hr u).2

namespace CenterAssignment
variable {A : Fin m → ℚ_[p]} {e : Fin m → ℤ} (M : CenterAssignment A e)

def location (u : ℚ_[p]) : Finset (PadicAlgCl p) × ℤ :=
  (M.trace u, (u - A (M.anchor (M.trace u))).valuation)

theorem trace_mem (u : ℚ_[p]) : M.trace u ∈ centerTraces (circuitMarks A e) (rationalCenters A) := by
  rw [← M.marked u]
  exact ballTrace_mem_centerTraces _ _ (mem_rationalCenters A _) (Finset.mem_union_left _ (mem_rationalCenters A _)) (norm_nonneg _)

theorem card_at_trace (hp : 2 < p) (hA : Function.Injective A) (hm : 0 < m) (he : ∀ i, e i ≠ 0)
    (S : Finset ℚ_[p]) (c : ℚ_[p]) (hoff : ∀ x ∈ S, ∀ i, x - A i ≠ 0)
    (hroot : ∀ x ∈ S, c * ∏ i, (x - A i) ^ e i = 1) (T : Finset (PadicAlgCl p)) :
    ((S.image M.location).filter fun k => k.1 = T).card ≤ 2 * (Nat.log p (2 * m) + 1) + 3 := by
  let B := (S.image M.location).filter fun k => k.1 = T
  let a := A (M.anchor T)
  have hinj : Set.InjOn Prod.snd (B : Set (Finset (PadicAlgCl p) × ℤ)) := by
    intro k hk l hl hkl
    apply Prod.ext ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm) hkl
  change B.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  apply master_depths_at_trace hp A e hA hm he a c T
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

theorem radius_eq_of_location_eq {x y : ℚ_[p]} (h : M.location x = M.location y)
    (hx : x - A (M.anchor (M.trace x)) ≠ 0) (hy : y - A (M.anchor (M.trace x)) ≠ 0) :
    ‖x - A (M.anchor (M.trace x))‖ = ‖y - A (M.anchor (M.trace x))‖ := by
  have ht : M.trace x = M.trace y := congrArg Prod.fst h
  have hv : (x - A (M.anchor (M.trace x))).valuation = (y - A (M.anchor (M.trace y))).valuation :=
    congrArg Prod.snd h
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy, hv, ht]

theorem separated {x y : ℚ_[p]} (h : M.location x ≠ M.location y)
    (hx : x - A (M.anchor (M.trace x)) ≠ 0) (hy : y - A (M.anchor (M.trace y)) ≠ 0) :
    max ‖x - A (M.anchor (M.trace x))‖ ‖y - A (M.anchor (M.trace y))‖ ≤
      dist (x : PadicAlgCl p) (y : PadicAlgCl p) := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  let j (u : ℚ_[p]) := M.anchor (M.trace u)
  have hmin (u : ℚ_[p]) (z : PadicAlgCl p) (hz : z ∈ rationalCenters A) :
      dist (f u) (f (A (j u))) ≤ dist (f u) z := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    simpa only [f, padicClosure_dist] using M.nearest u i
  have hd : M.trace x ≠ M.trace y ∨ ‖x - A (j x)‖ ≠ ‖y - A (j y)‖ := by
    by_contra! hh
    apply h
    apply Prod.ext hh.1
    have hv := hh.2
    rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy] at hv
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact neg_inj.mp ((zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne').mp hv)
  have hb := distinct_locations_separated (circuitMarks A e) (rationalCenters A) (f x) (f y)
    (f (A (j x))) (f (A (j y))) (mem_rationalCenters A _) (mem_rationalCenters A _)
    (hmin x) (hmin y)
  simp only [f, j, padicClosure_dist, M.marked] at hb
  simpa only [padicClosure_dist] using hb hd

end CenterAssignment
end LocalFewnomial
