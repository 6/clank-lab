/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Dehn's lemma for essential simple closed curves that are only continuous. A smooth curve bounds a neat
disk, and the disk has a product neighborhood. An ambient isotopy of the
boundary takes a smooth curve to the given one. It extends to the 3-manifold by a collar, and moves
the disk and its neighborhood along.
-/
import Surface
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic

open Set Metric Topology
open scoped Manifold ContDiff

namespace DiskGraphs

open Loop

universe u

variable {S M : Type u} [TopologicalSpace S] [TopologicalSpace M]

/-- The collar parameter `r` is moved by the isotopy at time `1 - 2r`, and not at all from
`r = 1/2` on. -/
noncomputable def time (r : Ico (0 : ℝ) 1) : unitInterval :=
  ⟨max (1 - 2 * (r : ℝ)) 0, le_max_right _ _, max_le (by linarith [r.2.1]) zero_le_one⟩

theorem time_cont : Continuous time :=
  Continuous.subtype_mk (by fun_prop) _

/-- The isotopy on the collar. -/
noncomputable def push (G : S × unitInterval → S × unitInterval) (q : S × Ico (0 : ℝ) 1) :
    S × Ico (0 : ℝ) 1 := ((G (q.1, time q.2)).1, q.2)

open Classical in
/-- The isotopy on `M`: on the collar as above, and the identity elsewhere. -/
noncomputable def extend (c : S × Ico (0 : ℝ) 1 → M) (G : S × unitInterval → S × unitInterval)
    (m : M) : M := if h : m ∈ range c then c (push G h.choose) else m

theorem extend_collar {c : S × Ico (0 : ℝ) 1 → M} (hc : Function.Injective c)
    (G : S × unitInterval → S × unitInterval) (q) : extend c G (c q) = c (push G q) := by
  have h : c q ∈ range c := ⟨q, rfl⟩
  rw [extend, dif_pos h, hc h.choose_spec]

theorem extend_off {c : S × Ico (0 : ℝ) 1 → M} (G : S × unitInterval → S × unitInterval) {m : M}
    (h : m ∉ range c) : extend c G m = m := by rw [extend, dif_neg h]

theorem extend_cont [CompactSpace S] [T2Space M] {c : S × Ico (0 : ℝ) 1 → M}
    (hc : IsOpenEmbedding c) {G : S × unitInterval → S × unitInterval} (Gc : Continuous G)
    (G0 : ∀ s, G (s, 0) = (s, 0)) : Continuous (extend c G) := by
  have pc : Continuous (push G) := by
    unfold push
    exact ((Gc.comp (continuous_fst.prodMk (time_cont.comp continuous_snd))).fst).prodMk
      continuous_snd
  rw [continuous_iff_continuousAt]
  intro m
  by_cases h : m ∈ range c
  · obtain ⟨q, rfl⟩ := h
    rw [← hc.continuousAt_iff]
    have : extend c G ∘ c = c ∘ push G := funext fun q => extend_collar hc.injective G q
    rw [this]
    exact (hc.continuous.comp pc).continuousAt
  · -- away from the compact set of all points with parameter at most `1/2`
    let k : S × Icc (0 : ℝ) (1 / 2) → M := fun q => c (q.1, ⟨q.2, q.2.2.1, by
      have := q.2.2.2; norm_num at this ⊢; linarith⟩)
    have kc : Continuous k := hc.continuous.comp
      (continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _))
    have cl : IsClosed (range k) := (isCompact_range kc).isClosed
    have mk : m ∈ (range k)ᶜ := by
      rintro ⟨q, rfl⟩
      exact h ⟨_, rfl⟩
    refine continuousAt_id.congr ?_
    filter_upwards [cl.isOpen_compl.mem_nhds mk] with n hn
    by_cases h' : n ∈ range c
    · obtain ⟨⟨s, r⟩, rfl⟩ := h'
      have hr : 1 / 2 < (r : ℝ) := by
        by_contra l
        exact hn ⟨(s, ⟨r, r.2.1, not_lt.1 l⟩), rfl⟩
      have t0 : time r = 0 := Subtype.ext (max_eq_right (by linarith))
      rw [extend_collar hc.injective, push]
      simp only [t0, G0, id]
    · rw [extend_off G h', id]

theorem extend_inv {c : S × Ico (0 : ℝ) 1 → M} (hc : Function.Injective c)
    {G G' : S × unitInterval → S × unitInterval} (l : ∀ q, (G q).2 = q.2)
    (inv : ∀ q, G' (G q) = q) (m : M) : extend c G' (extend c G m) = m := by
  by_cases h : m ∈ range c
  · obtain ⟨q, rfl⟩ := h
    rw [extend_collar hc, extend_collar hc]
    have : ((G (q.1, time q.2)).1, time q.2) = G (q.1, time q.2) := Prod.ext rfl (l (q.1, time q.2)).symm
    simp only [push, this, inv]
  · rw [extend_off G h, extend_off G' h]

/-- An ambient isotopy of the boundary extends to `M`. -/
theorem extend_isotopy [CompactSpace S] [T2Space M] {i : C(S, M)} {c : S × Ico (0 : ℝ) 1 → M}
    (hc : IsOpenEmbedding c) (c0 : ∀ s, c (s, ⟨0, by norm_num, by norm_num⟩) = i s)
    (G : (S × unitInterval) ≃ₜ (S × unitInterval)) (l : ∀ q, (G q).2 = q.2)
    (G0 : ∀ s, G (s, 0) = (s, 0)) :
    ∃ H : M ≃ₜ M, (∀ s, H (i s) = i (G (s, 1)).1) ∧ ∀ m, H m ∈ range i ↔ m ∈ range i := by
  have l' : ∀ q, (G.symm q).2 = q.2 := fun q => by
    have := l (G.symm q)
    rwa [G.apply_symm_apply, eq_comm] at this
  have G0' : ∀ s, G.symm (s, 0) = (s, 0) := fun s => by rw [G.symm_apply_eq, G0]
  have t1 : time ⟨0, by norm_num, by norm_num⟩ = 1 := Subtype.ext (by simp [time])
  have on : ∀ (F : S × unitInterval → S × unitInterval) (s : S),
      extend c F (i s) = i (F (s, 1)).1 := fun F s => by
    rw [← c0, extend_collar hc.injective, push, ← c0]
    simp only [t1]
  let H : M ≃ₜ M :=
    { toFun := extend c G
      invFun := extend c G.symm
      left_inv := extend_inv hc.injective l G.symm_apply_apply
      right_inv := extend_inv hc.injective l' G.apply_symm_apply
      continuous_toFun := extend_cont hc G.continuous G0
      continuous_invFun := extend_cont hc G.symm.continuous G0' }
  refine ⟨H, on G, fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs⟩
    refine ⟨(G.symm (s, 1)).1, ?_⟩
    rw [← on G.symm, hs]
    exact H.symm_apply_apply m
  · rintro ⟨s, rfl⟩
    exact ⟨_, (on G s).symm⟩

/-- A homeomorphism of `M` that preserves the boundary surface moves disks to disks. -/
theorem Bounds.move {i : C(S, M)} {f g : Loop S} (b : Bounds i f) (H : M ≃ₜ M)
    (hr : ∀ m, H m ∈ range i ↔ m ∈ range i) (h : ∀ t, H (i (f t)) = i (g t)) : Bounds i g := by
  obtain ⟨B, hB, h1, h2⟩ := b
  refine ⟨H ∘ B, H.isOpenEmbedding.comp hB, fun z t => (hr _).trans (h1 z t), ?_⟩
  have : range (i.comp g) = H '' range (i.comp f) := by
    rw [← range_comp]
    exact congrArg range (funext fun t => (h t).symm)
  rw [this, ← h2, image_image]
  rfl

/-- The collar of the whole boundary gives a collar of a part `S` that is open in it. -/
theorem collar_part {B : Set M} (h : HasCollar B) {i : C(S, M)} (hi : IsEmbedding i)
    (hb : range i ⊆ B) (ho : IsOpen {b : B | (b : M) ∈ range i}) :
    ∃ c : S × Ico (0 : ℝ) 1 → M, IsOpenEmbedding c ∧
      ∀ s, c (s, ⟨0, by norm_num, by norm_num⟩) = i s := by
  obtain ⟨c, hc, c0⟩ := h
  let j : S → B := fun s => ⟨i s, hb ⟨s, rfl⟩⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk i.continuous _) continuous_subtype_val hi, ?_⟩
    convert ho using 1
    ext b
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, rfl⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, Subtype.ext hs⟩
  exact ⟨c ∘ Prod.map j id, hc.comp (hj.prodMap .id), fun s => c0 (j s)⟩

/-- A smooth embedded circle on `S` is one in `M`. -/
theorem SmoothCircle.comp [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [ChartedSpace (EuclideanHalfSpace 3) M] {i : C(S, M)} (hi : IsEmbedding i)
    (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s)) {f : Loop S}
    (sf : SmoothCircle (𝓡 2) f) : SmoothCircle (𝓡∂ 3) (i.comp f) := by
  obtain ⟨inj, sm, vel⟩ := sf
  refine ⟨hi.injective.comp inj, hs.comp sm, fun t h => vel t ?_⟩
  have k : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (i ∘ fun t : ℝ => f t) t = 0 := h
  rw [mfderiv_comp t (hs.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))] at k
  exact ContinuousLinearMap.ext fun x =>
    hd (f t) ((DFunLike.congr_fun k x).trans (map_zero (mfderiv (𝓡 2) (𝓡∂ 3) i (f t))).symm)

/-- A neat disk whose boundary is a curve on `S` has a product neighborhood that meets `S` in the
part over the boundary circle, since `S` is open and closed in the boundary of `M`. -/
theorem bounds_of_neat [CompactSpace S] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {i : C(S, M)} (hb : range i ⊆ (𝓡∂ 3).boundary M)
    (ho : IsOpen {b : (𝓡∂ 3).boundary M | (b : M) ∈ range i}) (tn : TubularNeighborhood M)
    {f : Loop S} {e : ℂ → M} (he : NeatDisk e) (ef : e '' sphere 0 1 = range (i.comp f)) :
    Bounds i f := by
  obtain ⟨B, hB, h1, h2⟩ := tn e he
  have im : (fun z : Disk2 => B (z, ⟨0, by norm_num, by norm_num⟩)) '' {z | ‖(z : ℂ)‖ = 1} =
      range (i.comp f) := by
    rw [← ef]
    ext m
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, by simpa using hz, (h2 z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      have hz : ‖z‖ = 1 := by simpa using hz
      exact ⟨⟨z, by simp [hz]⟩, hz, h2 _⟩
  refine ⟨B, hB, fun z t => ⟨fun h => (h1 z t).1 (hb h), fun hz => ?_⟩, im⟩
  -- the part over the boundary circle is connected
  have : PreconnectedSpace (sphere (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 1)
  have : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  let k : sphere (0 : ℂ) 1 × Ioo (-1 : ℝ) 1 → (𝓡∂ 3).boundary M := fun q =>
    ⟨B (⟨q.1, sphere_subset_closedBall q.1.2⟩, q.2), (h1 _ _).2 (by simp)⟩
  have kc : Continuous k := Continuous.subtype_mk (hB.continuous.comp (by fun_prop)) _
  have cl : IsClopen (k ⁻¹' {b | (b : M) ∈ range i}) :=
    ⟨((isCompact_range i.continuous).isClosed.preimage continuous_subtype_val).preimage kc,
      ho.preimage kc⟩
  have ne : (k ⁻¹' {b | (b : M) ∈ range i}).Nonempty := by
    refine ⟨(⟨1, by simp⟩, ⟨0, by norm_num, by norm_num⟩), ?_⟩
    have : B (⟨1, by simp⟩, ⟨0, by norm_num, by norm_num⟩) ∈ range (i.comp f) :=
      im ▸ ⟨⟨1, by simp⟩, by simp, rfl⟩
    obtain ⟨t, ht⟩ := this
    exact ⟨f t, ht⟩
  let q : sphere (0 : ℂ) 1 × Ioo (-1 : ℝ) 1 := (⟨z, by simpa using hz⟩, t)
  have : q ∈ k ⁻¹' {b | (b : M) ∈ range i} := cl.eq_univ ne ▸ mem_univ q
  exact this

/-- **Dehn's lemma for essential continuous curves.** -/
theorem essential_bounds [CompactSpace S] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [ChartedSpace (EuclideanHalfSpace 3) M] {i : C(S, M)} (hi : IsEmbedding i)
    (hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hd : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) i s))
    (hb : range i ⊆ (𝓡∂ 3).boundary M)
    (ho : IsOpen {b : (𝓡∂ 3).boundary M | (b : M) ∈ range i}) (sr : SmoothRepresentative S)
    (ai : AmbientIsotopy S) (co : HasCollar ((𝓡∂ 3).boundary M)) (dehn : DehnLemma M)
    (tn : TubularNeighborhood M) : EssentialBounds i := by
  intro f sf ef nf
  obtain ⟨g, sg, fg⟩ := sr f sf ef
  have eg : ¬ g.Nullhomotopic := fun ⟨y, h⟩ => ef ⟨y, fg.trans h⟩
  have ng : (i.comp g).Nullhomotopic := by
    obtain ⟨y, h⟩ := nf
    exact ⟨y, ((ContinuousMap.Homotopic.refl i).comp fg.symm).trans h⟩
  obtain ⟨e, he, eg'⟩ := dehn (i.comp g) (sg.comp hi hs hd)
    (by rintro _ ⟨t, rfl⟩; exact hb ⟨g t, rfl⟩) ng
  obtain ⟨G, l, G0, G1⟩ := ai g f sg.1 sf eg fg.symm
  obtain ⟨c, hc, c0⟩ := collar_part co hi hb ho
  obtain ⟨H, h1, h2⟩ := extend_isotopy hc c0 G l G0
  exact (bounds_of_neat hb ho tn he eg').move H h2 fun t => by rw [h1, G1]

end DiskGraphs
