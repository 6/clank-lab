/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The vertex of the disk graph that belongs to a curve of a cut system.
-/
import Exists
import Arc

open Set Topology

namespace DiskGraphs

universe u

section Vertex

variable {S M : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M] {i : C(S, M)}

theorem Loop.Same.refl (f : Loop S) : f.Same f := Or.inl (ContinuousMap.Homotopic.refl f)

theorem Loop.Same.trans {f g h : Loop S} (a : f.Same g) (b : g.Same h) : f.Same h := by
  rcases a with a | a <;> rcases b with b | b
  · exact Or.inl (a.trans b)
  · exact Or.inr ((Loop.Homotopic.rev a).trans b)
  · exact Or.inr (a.trans b)
  · refine Or.inl ?_
    have := (Loop.Homotopic.rev a).trans b
    rwa [Loop.rev_rev] at this

theorem mk_eq {a b : Meridian i} : (Quot.mk _ a : DiskVertex i) = Quot.mk _ b ↔
    a.curve.Same b.curve := by
  have eq : Equivalence (Meridian.Rel i) :=
    ⟨fun _ => Loop.Same.refl _, fun h => Loop.Same.symm h, fun h k => Loop.Same.trans h k⟩
  exact ⟨fun h => (eq.eqvGen_iff).1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- A curve that bounds a disk is null-homotopic. -/
theorem null_of_bounds {g : Loop S} (hi : IsEmbedding i) (hg : g.Simple) (h : Bounds i g) :
    (i.comp g).Nullhomotopic := by
  obtain ⟨B, hB, h1, h2⟩ := h
  -- the boundary circle of the disk as a closed curve on the surface
  have inS : ∀ θ : UnitAddCircle, ∃ s, i s = B (rim θ, mid) := fun θ => (h1 _ _).2 (rim_norm θ)
  choose y hy using inS
  have cy : Continuous y := hi.continuous_iff.2 (by
    have : (i : S → M) ∘ y = fun θ => B (rim θ, mid) := funext hy
    rw [this]; exact hB.continuous.comp (rim_embedding.continuous.prodMk continuous_const))
  let Y : Loop S := ⟨y, cy⟩
  have sY : Y.Simple := fun a b e => by
    have : B (rim a, mid) = B (rim b, mid) := by rw [← hy, ← hy]; exact congrArg i e
    exact rim_embedding.injective (congrArg Prod.fst (hB.injective this))
  have rY : range Y = range g := by
    ext s
    constructor
    · rintro ⟨θ, rfl⟩
      have : B (rim θ, mid) ∈ range (i.comp g) := by rw [← h2]; exact ⟨rim θ, rim_norm θ, rfl⟩
      obtain ⟨c, hc⟩ := this
      exact ⟨c, hi.injective (hc.trans (hy θ).symm)⟩
    · rintro ⟨c, rfl⟩
      have : i (g c) ∈ range (i.comp g) := ⟨c, rfl⟩
      rw [← h2] at this
      obtain ⟨z, hz, e⟩ := this
      obtain ⟨θ, rfl⟩ := rim_surj hz
      exact ⟨θ, hi.injective ((hy θ).trans e)⟩
  refine Loop.Same.null i (Loop.Same.symm (same_of_range sY hg rY)) ?_
  let b : C(Disk2, M) := ⟨fun z => B (z, mid), hB.continuous.comp (by fun_prop)⟩
  have e : i.comp Y = b.comp ⟨rim, rim_embedding.continuous⟩ := by ext θ; exact hy θ
  haveI : ContractibleSpace Disk2 :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  rw [e]
  obtain ⟨z, hz⟩ := id_nullhomotopic Disk2
  exact ⟨b z, by
    have := (ContinuousMap.Homotopic.refl b).comp
      (hz.comp (ContinuousMap.Homotopic.refl ⟨rim, rim_embedding.continuous⟩))
    exact this⟩

open Classical in
/-- The vertex given by a set of points, if it is the set of points of a meridian. -/
noncomputable def classOf (i : C(S, M)) (K : Set S) : Option (DiskVertex i) :=
  if h : ∃ m : Meridian i, range m.curve = K then some (Quot.mk _ h.choose) else none

theorem classOf_some {K : Set S} {a : DiskVertex i} :
    classOf i K = some a ↔ ∃ m : Meridian i, range m.curve = K ∧ Quot.mk _ m = a := by
  unfold classOf
  constructor
  · intro h
    split_ifs at h with k
    exact ⟨k.choose, k.choose_spec, Option.some_injective _ h⟩
  · rintro ⟨m, h, rfl⟩
    have k : ∃ m : Meridian i, range m.curve = K := ⟨m, h⟩
    rw [dif_pos k]
    congr 1
    exact mk_eq.2 (same_of_range k.choose.simple m.simple (k.choose_spec.trans h.symm))

theorem classOf_none {K : Set S} :
    classOf i K = none ↔ ∀ m : Meridian i, range m.curve ≠ K := by
  unfold classOf
  constructor
  · intro h m k
    rw [dif_pos ⟨m, k⟩] at h; cases h
  · intro h
    exact dif_neg fun ⟨m, k⟩ => h m k

theorem near_of_disjoint {K K' : Set S} {a b : DiskVertex i} (ha : classOf i K = some a)
    (hb : classOf i K' = some b) (h : Disjoint K K') : Near (diskGraph i) a b := by
  obtain ⟨m, rfl, ma⟩ := classOf_some.1 ha
  obtain ⟨n, rfl, nb⟩ := classOf_some.1 hb
  by_cases e : a = b
  · exact Or.inl e
  · exact Or.inr ⟨e, m, n, ma, nb, h⟩

end Vertex

end DiskGraphs
