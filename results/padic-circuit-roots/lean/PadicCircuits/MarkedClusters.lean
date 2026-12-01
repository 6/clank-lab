import PadicCircuits.Laminar
import PadicCircuits.AffineGauss

/-! Closed disks on the union of centers and critical roots. Only traces
containing a center can arise from an occupied parameter. -/

noncomputable section

namespace LocalFewnomial

variable {K : Type*} [MetricSpace K] [IsUltrametricDist K]

/-- Intersection of a closed disk with a finite set. -/
def ballTrace (U : Finset K) (a : K) (r : ℝ) : Finset K :=
  U.filter fun x => dist x a ≤ r

omit [IsUltrametricDist K] in
@[simp] theorem mem_ballTrace (U : Finset K) (a : K) (r : ℝ) (x : K) :
    x ∈ ballTrace U a r ↔ x ∈ U ∧ dist x a ≤ r := Finset.mem_filter

/-- All full traces on the marked points which contain a center. -/
def centerTraces (U A : Finset K) : Finset (Finset K) := by
  classical
  exact (closedBallClusters U).filter fun T => ∃ x ∈ T, x ∈ A

/-- Every marked point outside the center set provides a singleton cluster
which cannot be counted. In particular an extra critical point costs at most
one trace per point beyond the original twice-the-center-count bound. -/
theorem centerTraces_card (U A : Finset K) (hA : A.Nonempty) (hAU : A ⊆ U) :
    (centerTraces U A).card + 1 ≤ U.card + A.card := by
  classical
  let S := (U \ A).image fun x => ({x} : Finset K)
  have hsingle : S ⊆ closedBallClusters U := by
    intro T hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
    have hxU := (Finset.mem_sdiff.mp hx).1
    simp only [closedBallClusters, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.singleton_subset_iff.mpr hxU, Finset.singleton_nonempty x, x, 0, ?_⟩
    intro y
    simp only [Metric.closedBall_zero, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun h => ⟨h ▸ hxU, h⟩, And.right⟩
  have hf : centerTraces U A ⊆ closedBallClusters U := Finset.filter_subset _ _
  have hd : Disjoint (centerTraces U A) S := by
    apply Finset.disjoint_left.mpr
    intro T hT hS
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨_, y, hy, hyA⟩ := Finset.mem_filter.mp hT
    exact (Finset.mem_sdiff.mp hx).2 ((Finset.mem_singleton.mp hy) ▸ hyA)
  have hj := Finset.card_le_card (Finset.union_subset hf hsingle)
  rw [Finset.card_union_of_disjoint hd] at hj
  have hsize : S.card = (U \ A).card :=
    Finset.card_image_of_injective _ (fun _ _ he => Finset.singleton_inj.mp he)
  have hab := Finset.card_sdiff_add_card_eq_card hAU
  have hbound := closedBall_clusters_card U (hA.mono hAU)
  omega

omit [IsUltrametricDist K] in
theorem ballTrace_mem_centerTraces (U A : Finset K) {a : K} (ha : a ∈ A)
    (haU : a ∈ U) {r : ℝ} (hr : 0 ≤ r) :
    ballTrace U a r ∈ centerTraces U A := by
  classical
  have haT : a ∈ ballTrace U a r := (mem_ballTrace _ _ _ _).mpr ⟨haU, by simpa using hr⟩
  refine Finset.mem_filter.mpr ⟨?_, a, haT, ha⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
    ⟨a, haT⟩, a, r, ?_⟩
  intro x
  exact mem_ballTrace U a r x

/-- Moving the anchor inside a closed disk preserves the entire trace. -/
theorem ballTrace_recenter (U : Finset K) {a b : K} {r : ℝ} (hab : dist a b ≤ r) :
    ballTrace U a r = ballTrace U b r := by
  ext x
  simp only [mem_ballTrace]
  refine and_congr_right fun _ => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (IsUltrametricDist.dist_triangle_max x a b).trans (max_le hx hab)
  · exact (IsUltrametricDist.dist_triangle_max x b a).trans (max_le hx (dist_comm a b ▸ hab))

/-- Any chosen center in a nearest-center trace remains a nearest center.
This permits one anchor for all parameters assigned to the same trace. -/
theorem nearest_trace_reanchor (U A : Finset K) (u a b : K)
    (hmin : ∀ x ∈ A, dist u a ≤ dist u x) (hb : b ∈ A)
    (hT : b ∈ ballTrace U a (dist u a)) :
    dist u b = dist u a ∧ ballTrace U b (dist u b) = ballTrace U a (dist u a) := by
  have hab : dist a b ≤ dist u a := by simpa only [dist_comm a b] using (mem_ballTrace _ _ _ _).mp hT |>.2
  have hub : dist u b = dist u a := le_antisymm
    ((IsUltrametricDist.dist_triangle_max u a b).trans (max_le le_rfl hab)) (hmin b hb)
  exact ⟨hub, by rw [hub, ballTrace_recenter U hab]⟩

omit [IsUltrametricDist K] in
/-- With a fixed anchor, a trace can have at most one radius equal to the
distance to one of the centers. Critical roots on the boundary are allowed. -/
theorem exceptional_radius_unique (U A : Finset K) (hAU : A ⊆ U) (a : K) (r s : ℝ)
    (hT : ballTrace U a r = ballTrace U a s)
    (hr : ∃ x ∈ A, dist x a = r) (hs : ∃ x ∈ A, dist x a = s) : r = s := by
  obtain ⟨x, hx, hxr⟩ := hr
  obtain ⟨y, hy, hys⟩ := hs
  have hxt : x ∈ ballTrace U a r := Finset.mem_filter.mpr ⟨hAU hx, hxr.le⟩
  have hyt : y ∈ ballTrace U a s := Finset.mem_filter.mpr ⟨hAU hy, hys.le⟩
  have h₁ := ((mem_ballTrace _ _ _ _).mp (hT ▸ hxt)).2
  have h₂ := ((mem_ballTrace _ _ _ _).mp (hT.symm ▸ hyt)).2
  exact le_antisymm (hxr ▸ h₁) (hys ▸ h₂)

open Gauss Polynomial
open scoped NNReal Classical

variable {p : ℕ} [Fact p.Prime]

/-- Add the distinct critical roots to the marked set. Multiplicities in
the Gauss valuation never increase the number of distinct traces. -/
theorem centerTraces_with_roots_card (A : Finset (PadicAlgCl p)) (hA : A.Nonempty)
    (P : ℚ_[p][X]) :
    (centerTraces (A ∪ (closureRoots P).toFinset) A).card + 1 ≤ 2 * A.card + P.natDegree := by
  classical
  have h := centerTraces_card (A ∪ (closureRoots P).toFinset) A hA Finset.subset_union_left
  have hu := Finset.card_union_le A (closureRoots P).toFinset
  have hz := (closureRoots P).toFinset_card_le
  have hp := card_roots' (P.map (algebraMap ℚ_[p] (PadicAlgCl p)))
  rw [natDegree_map_eq_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective] at hp
  change (closureRoots P).card ≤ P.natDegree at hp
  omega

theorem closureRoots_translate (P : ℚ_[p][X]) (a : ℚ_[p]) :
    closureRoots (P.comp (X + C a)) =
      (closureRoots P).map (fun z => z - (a : PadicAlgCl p)) := by
  unfold closureRoots
  rw [map_comp, Polynomial.map_add, map_X, map_C]
  simpa only [map_one, one_mul, Ring.inverse_one] using
    roots_comp_C_mul_X_add_C (P.map (algebraMap ℚ_[p] (PadicAlgCl p))) 1
      (a : PadicAlgCl p) isUnit_one

/-- Equality of marked traces implies equality of all the root membership
tests used for the translated Gauss norm, including boundary roots. -/
theorem root_flags_of_trace (U : Finset (PadicAlgCl p)) (P : ℚ_[p][X])
    (hP : ∀ z ∈ closureRoots P, z ∈ U) (a w w₀ : ℚ_[p])
    (hT : ballTrace U (a : PadicAlgCl p) ‖w‖ = ballTrace U (a : PadicAlgCl p) ‖w₀‖) :
    ∀ z ∈ closureRoots (P.comp (X + C a)), ‖z‖₊ ≤ ‖w‖₊ ↔ ‖z‖₊ ≤ ‖w₀‖₊ := by
  rw [closureRoots_translate]
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
  have hmem : y ∈ ballTrace U (a : PadicAlgCl p) ‖w‖ ↔ y ∈ ballTrace U (a : PadicAlgCl p) ‖w₀‖ :=
    hT ▸ Iff.rfl
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa only [mem_ballTrace, hP y hy, true_and, dist_eq_norm, coe_nnnorm] using hmem

/-- Occupied depths of a flat center cluster counted directly from one trace
on the centers and critical roots. No proposed affine function is an input. -/
theorem segment_depth_card_of_trace {m : ℕ} (hp : 2 < p)
    (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) (hne : (activeMoments v e).Nonempty)
    (C₀ : ℚ_[p]) (s : Finset ℤ) (P Q : ℚ_[p][X]) (a : ℚ_[p])
    (hP : P.comp (X + C a) ≠ 0) (hQ : Q.comp (X + C a) ≠ 0)
    (hD : annularLogDerivative v e =
      RatFunc.X * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (P.comp (X + C a)) /
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Q.comp (X + C a)))
    (U : Finset (PadicAlgCl p)) (hnum : ∀ z ∈ closureRoots P, z ∈ U)
    (hden : ∀ z ∈ closureRoots Q, z ∈ U) (w₀ : ℚ_[p]) (hw₀ : w₀ ≠ 0)
    (htrace : ∀ (w : ℚ_[p]), w ≠ 0 → w.valuation ∈ s →
      ballTrace U (a : PadicAlgCl p) ‖w‖ = ballTrace U (a : PadicAlgCl p) ‖w₀‖)
    (hroots : ∀ t ∈ s, ∃ w : ℚ_[p], w ≠ 0 ∧ w.valuation = t ∧
      (∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖) ∧
      C₀ * (∏ i, (1 + annularIncrements v w i) ^ e i) = 1) :
    s.card ≤ 2 * (Nat.log p (2 * m) + 1) + 2 := by
  apply segment_depth_card_of_root_flags hp v e hne C₀ s _ _ hP hQ hD w₀ hw₀ _ hroots
  intro w hw ht
  exact ⟨root_flags_of_trace U P hnum a w w₀ (htrace w hw ht),
    root_flags_of_trace U Q hden a w w₀ (htrace w hw ht)⟩

/-- Two parameters with different traces or different nearest-center radii
are separated by at least the larger nearest-center radius. -/
theorem distinct_locations_separated (U A : Finset K) (u v a b : K)
    (ha : a ∈ A) (hb : b ∈ A) (hminu : ∀ x ∈ A, dist u a ≤ dist u x)
    (hminv : ∀ x ∈ A, dist v b ≤ dist v x)
    (hdiff : ballTrace U a (dist u a) ≠ ballTrace U b (dist v b) ∨ dist u a ≠ dist v b) :
    max (dist u a) (dist v b) ≤ dist u v := by
  have stable (x y c d : K) (hc : c ∈ A) (hd : d ∈ A)
      (hx : ∀ z ∈ A, dist x c ≤ dist x z) (hy : ∀ z ∈ A, dist y d ≤ dist y z)
      (h : dist x y < dist x c) :
      dist x c = dist y d ∧ ballTrace U c (dist x c) = ballTrace U d (dist y d) := by
    have he (z : K) (hz : z ∈ A) : dist y z = dist x z := by
      have hz' : dist y x < dist x z := by simpa only [dist_comm x y] using h.trans_le (hx z hz)
      rw [IsUltrametricDist.dist_eq_max_of_dist_ne_dist y x z hz'.ne, max_eq_right hz'.le]
    have hdist : dist x c = dist y d := le_antisymm
      (by simpa only [he d hd] using hx d hd) (by simpa only [he c hc] using hy c hc)
    have hcd : dist c d ≤ dist x c := by
      refine (IsUltrametricDist.dist_triangle_max c x d).trans (max_le ?_ ?_)
      · exact (dist_comm c x).le
      · rw [← he d hd, ← hdist]
    exact ⟨hdist, by rw [← hdist, ballTrace_recenter U hcd]⟩
  apply max_le
  · by_contra! h
    obtain ⟨he, ht⟩ := stable u v a b ha hb hminu hminv h
    exact hdiff.elim (fun h => h ht) (fun h => h he)
  · by_contra! h
    obtain ⟨he, ht⟩ := stable v u b a hb ha hminv hminu (by simpa only [dist_comm v u] using h)
    exact hdiff.elim (fun h => h ht.symm) (fun h => h he.symm)

/-- Shrinking each separating radius by any factor strictly less than one
gives disjoint closed disks, including after an isometric field extension. -/
theorem smaller_disks_disjoint {b c : K} {r s R S : ℝ} (hr : r < R) (hs : s < S)
    (hsep : max R S ≤ dist b c) :
    Disjoint (Metric.closedBall b r) (Metric.closedBall c s) := by
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  have hb : dist b z < R := (dist_comm b z) ▸ (Metric.mem_closedBall.mp hz).trans_lt hr
  have hc : dist z c < S := (Metric.mem_closedBall.mp hz').trans_lt hs
  have hbc := IsUltrametricDist.dist_triangle_max b z c
  exact (lt_irrefl (dist b c)) (hbc.trans_lt ((max_lt_max hb hc).trans_le hsep))

end LocalFewnomial
