/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Closed curves on the boundary of a 3-manifold, the disk graph, and the facts about curves,
surfaces and disks that the main result assumes. Curves are continuous, unless they are called
smooth.
-/
import ThinTriangles
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

open Set Metric
open scoped Manifold ContDiff

namespace DiskGraphs

universe u

variable (S : Type u) [TopologicalSpace S]

/-- A closed curve: a continuous map from the circle `ℝ/ℤ`. -/
abbrev Loop := C(UnitAddCircle, S)

variable {S}

namespace Loop

/-- A closed curve is simple if it is injective. -/
def Simple (f : Loop S) : Prop := Function.Injective f

/-- The same curve in the other direction. -/
def rev (f : Loop S) : Loop S := ⟨fun t => f (-t), f.continuous.comp continuous_neg⟩

/-- Free homotopy, in either direction. -/
def Same (f g : Loop S) : Prop := f.Homotopic g ∨ f.rev.Homotopic g

/-- The points where two curves meet, counted with multiplicities. -/
def meet (f g : Loop S) : Set (UnitAddCircle × UnitAddCircle) := {p | f p.1 = g p.2}

/-- The points where a curve meets itself, counted with multiplicities. -/
def selfMeet (f : Loop S) : Set (UnitAddCircle × UnitAddCircle) :=
  {p | f p.1 = f p.2 ∧ p.1 ≠ p.2}

end Loop

open Loop

/-- The two curves are in minimal position: no two curves freely homotopic to them have fewer
points in common. -/
def MinPos (f g : Loop S) : Prop :=
  ∀ f' g' : Loop S, f.Homotopic f' → g.Homotopic g' → (meet f g).encard ≤ (meet f' g').encard

/-- `P` has a disk neighborhood in which the set `K` is a straight line. -/
def FlatAt (K : Set S) (P : S) : Prop :=
  ∃ φ : OpenPartialHomeomorph S (ℝ × ℝ), P ∈ φ.source ∧ φ P = 0 ∧
    ∀ Q ∈ φ.source, Q ∈ K ↔ (φ Q).2 = 0

/-- `P` has a disk neighborhood in which the sets `K` and `K'` are two crossing straight
lines. -/
def CrossAt (K K' : Set S) (P : S) : Prop :=
  ∃ φ : OpenPartialHomeomorph S (ℝ × ℝ), P ∈ φ.source ∧ φ P = 0 ∧
    ∀ Q ∈ φ.source, (Q ∈ K ↔ (φ Q).2 = 0) ∧ (Q ∈ K' ↔ (φ Q).1 = 0)

/-- Two curves are transverse: they meet finitely often, and cross wherever they meet. -/
def Transverse (f g : Loop S) : Prop :=
  (meet f g).Finite ∧ ∀ P, P ∈ range f → P ∈ range g → CrossAt (range f) (range g) P

/-- A finite family of simple closed curves in general position: each curve is locally a
straight line, any two of them are transverse, and no point lies on three. -/
structure Regular {ι : Type*} (γ : ι → Loop S) : Prop where
  simple : ∀ i, (γ i).Simple
  flat : ∀ i t, FlatAt (range (γ i)) (γ i t)
  cross : ∀ i j, i ≠ j → Transverse (γ i) (γ j)
  triple : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ P, ¬ (P ∈ range (γ i) ∧ P ∈ range (γ j) ∧
    P ∈ range (γ k))

/-- The closed unit disk. -/
abbrev Disk2 := closedBall (0 : ℂ) 1

/-- The curve `f` on a surface bounds a disk there: a closed disk whose interior is open in the
surface and whose boundary is `f`. -/
def BoundsHere (f : Loop S) : Prop :=
  ∃ e : C(Disk2, S), Function.Injective e ∧ IsOpen (e '' {z | ‖(z : ℂ)‖ < 1}) ∧
    e '' {z | ‖(z : ℂ)‖ = 1} = range f ∧ frontier (range e) = range f

/-- The two curves form a bigon: an embedded closed disk whose interior misses both curves, and
whose boundary circle consists of an arc of `f` and an arc of `g` that meet in exactly their two
ends. Farb and Margalit do not ask that the interior misses the curves. Every such disk is a bigon
in their sense (giving the forward direction of Proposition 1.7), and the disk in their proof of
Lemma 1.8 is innermost and has this property (giving Lemma 1.8). -/
def Bigon (f g : Loop S) : Prop :=
  ∃ e : C(Disk2, S), Function.Injective e ∧ IsOpen (e '' {z | ‖(z : ℂ)‖ < 1}) ∧
    (∀ z : Disk2, ‖(z : ℂ)‖ < 1 → e z ∉ range f ∧ e z ∉ range g) ∧
    (∀ z : Disk2, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).im → e z ∈ range f) ∧
    (∀ z : Disk2, ‖(z : ℂ)‖ = 1 → (z : ℂ).im ≤ 0 → e z ∈ range g) ∧
    (∀ z : Disk2, ‖(z : ℂ)‖ = 1 → e z ∈ range f → e z ∈ range g → (z : ℂ).im = 0)

section Boundary

variable {M : Type u} [TopologicalSpace M] (i : C(S, M))

/-- The curve `f` on the boundary `S` of `M` bounds a disk in `M`: a disk that meets the boundary
exactly in its boundary circle, and has a neighborhood that is its product with an interval. -/
def Bounds (f : Loop S) : Prop :=
  ∃ B : Disk2 × Ioo (-1 : ℝ) 1 → M, Topology.IsOpenEmbedding B ∧
    (∀ z t, B (z, t) ∈ range i ↔ ‖(z : ℂ)‖ = 1) ∧
    (fun z => B (z, ⟨0, by norm_num, by norm_num⟩)) '' {z | ‖(z : ℂ)‖ = 1} = range (i.comp f)

/-- A meridian: an essential simple closed curve on `S` that bounds a disk in `M`. -/
structure Meridian where
  curve : Loop S
  simple : curve.Simple
  essential : ¬ curve.Nullhomotopic
  bounds : Bounds i curve

/-- Meridians that are freely homotopic, in either direction. -/
def Meridian.Rel (a b : Meridian i) : Prop := Same a.curve b.curve

/-- The vertices of the disk graph: classes of meridians. -/
def DiskVertex := Quot (Meridian.Rel i)

/-- **The disk graph.** Two different classes are joined when they have disjoint
representatives. -/
def diskGraph : SimpleGraph (DiskVertex i) where
  Adj a b := a ≠ b ∧ ∃ f g : Meridian i, Quot.mk _ f = a ∧ Quot.mk _ g = b ∧
    Disjoint (range f.curve) (range g.curve)
  symm := ⟨fun _ _ ⟨n, f, g, hf, hg, h⟩ => ⟨n.symm, g, f, hg, hf, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Boundary

/-! ### The facts that the main theorem assumes -/

/-! Each statement below is a published theorem about `S` or `M`. They hold if `M` is a compact
connected orientable smooth 3-manifold and `S` is one component of its boundary, of genus at least
two. -/

/-- A regular system of closed curves, as in de Graaf and Schrijver, Section 1: "only a finite
number of intersections (including self-intersections), each being a crossing of only two curve
parts. That is, no point on `S` is traversed more than twice by the curves, and each point of `S`
traversed twice has a disk-neighborhood on which the curve parts are topologically two crossing
straight lines." A curve part is a curve with a parameter, `(i, s)`. -/
structure RegularSystem {n : ℕ} (γ : Fin n → Loop S) : Prop where
  finite : {q : (Fin n × UnitAddCircle) × (Fin n × UnitAddCircle) |
    q.1 ≠ q.2 ∧ γ q.1.1 q.1.2 = γ q.2.1 q.2.2}.Finite
  twice : ∀ a b c : Fin n × UnitAddCircle, a ≠ b → b ≠ c → a ≠ c →
    ¬ (γ a.1 a.2 = γ b.1 b.2 ∧ γ b.1 b.2 = γ c.1 c.2)
  crossing : ∀ a b : Fin n × UnitAddCircle, a ≠ b → γ a.1 a.2 = γ b.1 b.2 →
    ∃ (φ : OpenPartialHomeomorph S (ℝ × ℝ)) (I J : Set UnitAddCircle),
      γ a.1 a.2 ∈ φ.source ∧ φ (γ a.1 a.2) = 0 ∧ IsOpen I ∧ a.2 ∈ I ∧ IsOpen J ∧ b.2 ∈ J ∧
      (∀ Q ∈ φ.source, (Q ∈ γ a.1 '' I ↔ (φ Q).2 = 0) ∧ (Q ∈ γ b.1 '' J ↔ (φ Q).1 = 0)) ∧
      ∀ c : Fin n × UnitAddCircle, γ c.1 c.2 ∈ φ.source →
        (c.1 = a.1 ∧ c.2 ∈ I) ∨ (c.1 = b.1 ∧ c.2 ∈ J)

/-- General position, for a finite family of closed curves. This is not an assumption: it is proved
in `Generic.lean` from the two theorems that follow. -/
def GeneralPosition (S : Type u) [TopologicalSpace S] : Prop :=
  ∀ (n : ℕ) (f : Fin n → Loop S), ∃ g : Fin n → Loop S, RegularSystem g ∧
    ∀ i, (f i).Homotopic (g i)

section Smooth

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A closed curve on a surface is smooth. -/
def Loop.Smooth (f : Loop S) : Prop := ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => f t)

/-- The velocity of a closed curve, in the preferred chart at the point. Two curves that pass
through the same point have their velocities there in the same chart. -/
noncomputable def Loop.velocity (f : Loop S) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => f t) t (1 : ℝ)

/-- A generic map from a disjoint union of `n` circles, as in Goldman, *Invariant functions on Lie
groups and Hamiltonian flows of surface group representations*, Section 5.5: a smooth "immersion
whose only self-intersections are transverse double points". -/
structure GenericSystem {n : ℕ} (γ : Fin n → Loop S) : Prop where
  smooth : ∀ i, (γ i).Smooth
  immersion : ∀ i t, (γ i).velocity t ≠ 0
  double : ∀ a b c : Fin n × UnitAddCircle, a ≠ b → b ≠ c → a ≠ c →
    ¬ (γ a.1 a.2 = γ b.1 b.2 ∧ γ b.1 b.2 = γ c.1 c.2)
  transverse : ∀ (i j : Fin n) (s t : ℝ), (i, (s : UnitAddCircle)) ≠ (j, (t : UnitAddCircle)) →
    γ i s = γ j t → LinearIndependent ℝ ![(γ i).velocity s, (γ j).velocity t]

variable (S) in
/-- Goldman, Section 5.5, for a disjoint union of `n` circles: the generic maps to an oriented
surface are dense in the space of all smooth maps. Here a neighborhood is one in the compact-open
topology. Goldman has the finer smooth topology, so his statement gives this one. -/
def GenericDense : Prop :=
  ∀ (n : ℕ) (f : Fin n → Loop S) (U : Fin n → Set (Loop S)), (∀ i, (f i).Smooth) →
    (∀ i, IsOpen (U i) ∧ f i ∈ U i) → ∃ g : Fin n → Loop S, GenericSystem g ∧ ∀ i, g i ∈ U i

variable (S) in
/-- Farb and Margalit, *A Primer on Mapping Class Groups*, Section 1.2.2: every closed curve can be
approximated by a smooth closed curve, and a close enough approximation is homotopic to it. -/
def SmoothApproximation : Prop :=
  ∀ f : Loop S, (∀ U : Set (Loop S), IsOpen U → f ∈ U → ∃ g ∈ U, g.Smooth) ∧
    ∃ V : Set (Loop S), IsOpen V ∧ f ∈ V ∧ ∀ g ∈ V, g.Smooth → f.Homotopic g

end Smooth

variable (S) in
/-- De Graaf and Schrijver, *Making curves minimally crossing by Reidemeister moves*,
Theorem 1. A regular system can be changed by Reidemeister moves, which are homotopies, to a
regular system that is minimally crossing: each curve has as few self-crossings, and any two
curves have as few crossings, as possible in their homotopy classes. Here this is used only for
curves that are not null-homotopic. -/
def MinimalCrossing : Prop :=
  ∀ (n : ℕ) (f : Fin n → Loop S), RegularSystem f → (∀ i, ¬ (f i).Nullhomotopic) →
    ∃ g : Fin n → Loop S, RegularSystem g ∧ (∀ i, (f i).Homotopic (g i)) ∧
      (∀ i, ∀ h : Loop S, (g i).Homotopic h → (selfMeet (g i)).encard ≤ (selfMeet h).encard) ∧
      ∀ i j, i ≠ j → MinPos (g i) (g j)

variable (S) in
/-- Farb and Margalit, *A Primer on Mapping Class Groups*, Proposition 1.7 (forward direction):
transverse simple closed curves in minimal position do not form a bigon. -/
def BigonCriterion : Prop :=
  ∀ f g : Loop S, f.Simple → g.Simple → Transverse f g → MinPos f g → ¬ Bigon f g

variable (S) in
/-- The same, Lemma 1.8. In the universal cover, lifts of the two curves meet at most once. -/
def BigonLift : Prop :=
  ∀ f g : Loop S, f.Simple → g.Simple → Transverse f g → ¬ Bigon f g →
    ∀ (E : Type u) [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → S),
      IsCoveringMap p → ∀ a b : C(ℝ, E), (∀ t : ℝ, p (a t) = f t) → (∀ t : ℝ, p (b t) = g t) →
        (range a ∩ range b).Subsingleton

variable (S) in
/-- Epstein, *Curves on 2-manifolds and isotopies*, Theorem 1.7. -/
def TrivialBounds : Prop := ∀ f : Loop S, f.Simple → f.Nullhomotopic → BoundsHere f

/-- A smooth embedded circle in a manifold with model `I`: a simple closed curve that is smooth and
has nonzero velocity. -/
def SmoothCircle {n : ℕ} {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (f : Loop X) : Prop :=
  f.Simple ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => f t) ∧
    ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => f t) t ≠ 0

variable (S) in
/-- Farb and Margalit, *A Primer on Mapping Class Groups*, Theorem 1.2 and Propositions 1.3 and 1.6.
A closed surface of genus at least two has a hyperbolic metric. A closed curve, which is there any
continuous map from the circle, is homotopic to a geodesic if it is not null-homotopic, and this
geodesic is simple if the curve is. A geodesic is smooth and has constant nonzero speed. -/
def SmoothRepresentative [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] : Prop :=
  ∀ f : Loop S, f.Simple → ¬ f.Nullhomotopic → ∃ g : Loop S, SmoothCircle (𝓡 2) g ∧ f.Homotopic g

variable (S) in
/-- Epstein, *Curves on 2-manifolds and isotopies*, Theorem 2.1: homotopic simple closed curves
are ambient isotopic if the first is two-sided and does not bound a disk. Here all curves are
two-sided, and the curves are not null-homotopic, so they bound no disk. As in that paper, an
ambient isotopy is a level-preserving homeomorphism of `S × [0, 1]` that is the identity at `0`. -/
def AmbientIsotopy : Prop :=
  ∀ f g : Loop S, f.Simple → g.Simple → ¬ f.Nullhomotopic → f.Homotopic g →
    ∃ G : (S × unitInterval) ≃ₜ (S × unitInterval), (∀ q, (G q).2 = q.2) ∧
      (∀ s, G (s, 0) = (s, 0)) ∧ ∀ t, (G (f t, 1)).1 = g t

/-- Hatcher, *Algebraic Topology*, Proposition 3.42: the boundary of a compact manifold `M` has a
collar neighborhood, that is, an open neighborhood homeomorphic to `∂M × [0, 1)` by a
homeomorphism that takes `∂M` to `∂M × {0}`. Here `B` is the boundary. -/
def HasCollar {M : Type u} [TopologicalSpace M] (B : Set M) : Prop :=
  ∃ c : B × Ico (0 : ℝ) 1 → M, Topology.IsOpenEmbedding c ∧
    ∀ b, c (b, ⟨0, by norm_num, by norm_num⟩) = b

/-- The map `e` embeds the closed unit disk smoothly and neatly in the 3-manifold `M`. It is smooth
and injective with injective derivative, exactly the boundary circle goes to the boundary of `M`,
and there the disk is not tangent to the boundary: some tangent vector of the disk has a nonzero
coordinate `0`, the coordinate that vanishes on the boundary of the half-space. Neat submanifolds
are defined in Hirsch, *Differential Topology*, Section 1.4. -/
def NeatDisk {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (e : ℂ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e (closedBall 0 1) ∧ InjOn e (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 3) e (closedBall 0 1) z)) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ (𝓡∂ 3).boundary M ↔ ‖z‖ = 1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∃ v : ℂ,
      (show EuclideanSpace ℝ (Fin 3) from
        mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 3) e (closedBall 0 1) z v) 0 ≠ 0

/-- Dehn's lemma with a neat disk: a smooth embedded circle in the boundary of `M` that is
null-homotopic in `M` bounds a neatly embedded disk. Meier and Scott, *An equivariant
Laudenbach-Poénaru theorem*, Theorem 3.4 (arXiv version), for the trivial group. They credit the
theorem to Meeks and Yau and quote it in the wording of Edmonds, *A topological proof of the
equivariant Dehn lemma*, who proves it for piecewise linear manifolds and disks. -/
def DehnLemma (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] : Prop :=
  ∀ c : Loop M, SmoothCircle (𝓡∂ 3) c → range c ⊆ (𝓡∂ 3).boundary M → c.Nullhomotopic →
    ∃ e : ℂ → M, NeatDisk e ∧ e '' sphere 0 1 = range c

/-- Hirsch, *Differential Topology*, Theorem 4.6.3 and Corollary 4.2.5: a neat submanifold has a
tubular neighborhood, and every vector bundle over a contractible paracompact space is trivial. So
a neat disk has an open neighborhood that is its product with an interval, by a diffeomorphism,
which takes exactly the boundary to the boundary. -/
def TubularNeighborhood (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] :
    Prop :=
  ∀ e : ℂ → M, NeatDisk e → ∃ B : Disk2 × Ioo (-1 : ℝ) 1 → M, Topology.IsOpenEmbedding B ∧
    (∀ z t, B (z, t) ∈ (𝓡∂ 3).boundary M ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ z, B (z, ⟨0, by norm_num, by norm_num⟩) = e z

/-- Dehn's lemma for the curves used here, which are essential and only continuous. This is not an
assumption: it is proved in `Collar.lean` from the theorems above. -/
def EssentialBounds {M : Type u} [TopologicalSpace M] (i : C(S, M)) : Prop :=
  ∀ f : Loop S, f.Simple → ¬ f.Nullhomotopic → (i.comp f).Nullhomotopic → Bounds i f

/-- What the proof uses about disks: the statement above, and Epstein's theorem for curves that are
null-homotopic on the surface. -/
def DiskTheorems {M : Type u} [TopologicalSpace M] (i : C(S, M)) : Prop :=
  EssentialBounds i ∧ TrivialBounds S

variable (S) in
/-- Hatcher, *Algebraic Topology*, Section 1.3: a simply connected covering space exists. Lean
does not have this theorem in Mathlib yet. -/
def HasUniversalCover : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → S), SimplyConnectedSpace E ∧
    IsCoveringMap p ∧ Function.Surjective p

end DiskGraphs
