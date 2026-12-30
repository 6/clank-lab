/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Finitely many essential simple closed curves that are null-homotopic in the 3-manifold have
representatives that are simple, locally straight and pairwise in minimal position, with no point
on three of them.
-/
import Shift
import Class

open Set Topology

namespace DiskGraphs

open Loop

universe u

variable {S M : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M] {i : C(S, M)}

/-- Curves that bound a disk are locally straight. -/
theorem flat_of_bounds (hi : IsEmbedding i) {g : Loop S} (h : Bounds i g) (t : UnitAddCircle) :
    FlatAt (range g) (g t) := by
  obtain ⟨G, hG, r⟩ := exists_band hi h
  obtain ⟨θ, hθ⟩ : g t ∈ range fun θ => G (θ, mid) := by rw [r]; exact ⟨t, rfl⟩
  obtain ⟨φ, h1, h2, h3⟩ := band_chart hG θ
  have hθ : G (θ, mid) = g t := hθ
  rw [hθ] at h1 h2
  refine ⟨φ, h1, h2, fun Q hQ => ?_⟩
  obtain ⟨q, hq, e⟩ := h3 Q hQ
  rw [← r, e]
  constructor
  · rintro ⟨θ', h'⟩
    have h' : G (θ', mid) = Q := h'
    rw [← hG.injective (h'.trans hq.symm)]; rfl
  · intro z
    exact ⟨q.1, by rw [← hq]; exact congrArg G (Prod.ext rfl (Subtype.ext z.symm))⟩

/-- A regular system of simple closed curves that bound disks is in general position. -/
theorem RegularSystem.regular {n : ℕ} {g : Fin n → Loop S} (R : RegularSystem g)
    (hi : IsEmbedding i) (sg : ∀ k, (g k).Simple) (b : ∀ k, Bounds i (g k)) : Regular g where
  simple := sg
  flat k t := flat_of_bounds hi (b k) t
  cross k l kl := by
    refine ⟨?_, ?_⟩
    · refine Finite.of_finite_image (f := fun q : UnitAddCircle × UnitAddCircle =>
        (((k, q.1), (l, q.2)) : (Fin n × UnitAddCircle) × (Fin n × UnitAddCircle)))
        (R.finite.subset ?_) ?_
      · rintro _ ⟨q, hq, rfl⟩
        exact ⟨fun e => kl (congrArg Prod.fst e), hq⟩
      · rintro ⟨a, b⟩ - ⟨c, d⟩ - e
        simp only [Prod.mk.injEq, true_and] at e
        exact Prod.ext e.1 e.2
    · rintro P ⟨s, rfl⟩ ⟨t, ht⟩
      obtain ⟨φ, I, J, h1, h2, -, -, -, -, h3, h4⟩ := R.crossing (k, s) (l, t)
        (fun e => kl (congrArg Prod.fst e)) ht.symm
      refine ⟨φ, h1, h2, fun Q hQ => ?_⟩
      rw [← (h3 Q hQ).1, ← (h3 Q hQ).2]
      constructor
      · refine ⟨?_, fun h => image_subset_range _ _ h⟩
        rintro ⟨r, rfl⟩
        rcases h4 (k, r) hQ with h | h
        · exact ⟨r, h.2, rfl⟩
        · exact absurd h.1 kl
      · refine ⟨?_, fun h => image_subset_range _ _ h⟩
        rintro ⟨r, rfl⟩
        rcases h4 (l, r) hQ with h | h
        · exact absurd h.1 kl.symm
        · exact ⟨r, h.2, rfl⟩
  triple j k l jk kl jl P := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    exact R.twice (j, a) (k, b) (l, c) (fun e => jk (congrArg Prod.fst e))
      (fun e => kl (congrArg Prod.fst e)) (fun e => jl (congrArg Prod.fst e))
      ⟨ha.trans hb.symm, hb.trans hc.symm⟩

/-- Representatives in minimal position. -/
theorem minimal_position (gp : GeneralPosition S) (mc : MinimalCrossing S) (dehn : DiskTheorems i)
    (hi : IsEmbedding i) {n : ℕ} (f : Fin n → Loop S) (sf : ∀ k, (f k).Simple)
    (ef : ∀ k, ¬ (f k).Nullhomotopic) (nf : ∀ k, (i.comp (f k)).Nullhomotopic) :
    ∃ g : Fin n → Loop S, Regular g ∧ (∀ k, (f k).Homotopic (g k)) ∧
      ∀ k l, k ≠ l → MinPos (g k) (g l) := by
  obtain ⟨a, Ra, ha⟩ := gp n f
  obtain ⟨g, Rg, hg, self, pair⟩ := mc n a Ra fun k ⟨y, h⟩ => ef k ⟨y, (ha k).trans h⟩
  have fg : ∀ k, (f k).Homotopic (g k) := fun k => (ha k).trans (hg k)
  have sg : ∀ k, (g k).Simple := by
    intro k
    have e : selfMeet (f k) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro q ⟨h1, h2⟩
      exact h2 (sf k h1)
    have := self k (f k) (fg k).symm
    rw [e, encard_empty, nonpos_iff_eq_zero, encard_eq_zero] at this
    intro s t h
    by_contra st
    exact (eq_empty_iff_forall_notMem.1 this) (s, t) ⟨h, st⟩
  have ng : ∀ k, (i.comp (g k)).Nullhomotopic := fun k => by
    obtain ⟨y, h⟩ := nf k
    exact ⟨y, ((ContinuousMap.Homotopic.refl i).comp (fg k).symm).trans h⟩
  have eg : ∀ k, ¬ (g k).Nullhomotopic := fun k ⟨y, h⟩ => ef k ⟨y, (fg k).trans h⟩
  exact ⟨g, Rg.regular hi sg fun k => dehn.1 _ (sg k) (eg k) (ng k), fg, pair⟩

end DiskGraphs
