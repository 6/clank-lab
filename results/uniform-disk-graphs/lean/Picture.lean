/-
Copyright (c) 2026. Released under the Apache 2.0 license.

A finite family of meridians drawn against a guide curve, and the facts about such a
drawing that are taken from published theorems on surfaces and 3-manifolds.
-/
import ThinTriangles

namespace DiskGraphs

variable {V : Type*} {Λ : Type*}

/-- The combinatorial record of a drawn family. The guide `x` is cut open at a point and its
points of intersection with the family are numbered from left to right: these are the *hits*
`0, …, N - 1`. Every curve is cut open too, and its points are numbered by *places*. Hits
have places divisible by four and crossings of two curves have places that leave remainder
two. -/
structure Drawing (V : Type*) (Λ : Type*) where
  /-- number of hits -/
  N : ℕ
  /-- the curve through a hit -/
  own : ℕ → V
  /-- the place of a hit on its curve -/
  pl : ℕ → ℕ
  /-- whether the curve crosses the guide upwards at a hit -/
  up : ℕ → Prop
  /-- the element of the fundamental group of the handlebody given by the path along the guide
  to the first hit of the curve and then along the curve to the place. For a hit the path is
  closed up along the guide. Over every crossing one point of the universal cover is chosen,
  and the element compares it with the end of the lifted path -/
  H : V → ℕ → Λ
  /-- `Cr v w s t`: the curves `v` and `w` cross at place `s` of `v` and place `t` of `w` -/
  Cr : V → V → ℕ → ℕ → Prop
  /-- the vertex given by a curve of a cut system, or `none` if it is trivial on the
  surface -/
  cls : V → Finset (ℕ × ℕ) → ℕ → Option V

namespace Drawing

variable (d : Drawing V Λ)

/-- `u` is a hit of the curve `w`. -/
def Hit (w : V) (u : ℕ) : Prop := u < d.N ∧ d.own u = w

/-- The place `z` lies between the two ends of the chord `c` on the curve. -/
def Ins (c : ℕ × ℕ) (z : ℕ) : Prop :=
  (d.pl c.1 < z ∧ z < d.pl c.2) ∨ (d.pl c.2 < z ∧ z < d.pl c.1)

/-- The hit `u` lies under the chord `c`, that is, inside its interval of the guide. -/
def Und (c : ℕ × ℕ) (u : ℕ) : Prop := c.1 < u ∧ u < c.2

/-- The hit `u` has not been used by a cut of its curve. -/
def Surv (C : Finset (ℕ × ℕ)) (u : ℕ) : Prop :=
  ∀ c ∈ C, d.own c.1 = d.own u → u ≠ c.1 ∧ u ≠ c.2

/-- Two places of `v` lie on the same curve of the cut system. -/
def Same (C : Finset (ℕ × ℕ)) (v : V) (z z' : ℕ) : Prop :=
  ∀ c ∈ C, d.own c.1 = v → (d.Ins c z ↔ d.Ins c z')

/-- The curve through the place `z` of `v` has a cap along the chord `c`. -/
def Cap (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) (c : ℕ × ℕ) : Prop :=
  c ∈ C ∧ d.own c.1 = v ∧
    ∀ c' ∈ C, d.own c'.1 = v → c' ≠ c → (d.Ins c' z ↔ d.Ins c' (d.pl c.1))

/-- The cap along `c` of the curve through `z` lies above the guide. -/
def Above (c : ℕ × ℕ) (z : ℕ) : Prop :=
  (d.up (if d.pl c.1 < d.pl c.2 then c.1 else c.2)) ↔ d.Ins c z

/-- The intervals of two chords alternate on the guide. -/
def Link (c c' : ℕ × ℕ) : Prop :=
  (Und c c'.1 ∧ ¬ Und c c'.2) ∨ (¬ Und c c'.1 ∧ Und c c'.2)

/-- The chords of `C` on the curve `v` describe a sequence of cuts, made in order of
increasing length of their intervals. -/
structure Ok (C : Finset (ℕ × ℕ)) (v : V) : Prop where
  chord : ∀ c ∈ C, d.own c.1 = v →
    c.1 < c.2 ∧ d.Hit v c.1 ∧ d.Hit v c.2 ∧ d.H v (d.pl c.1) = d.H v (d.pl c.2)
  ends : ∀ c ∈ C, ∀ c' ∈ C, d.own c.1 = v → d.own c'.1 = v → c ≠ c' →
    c.1 ≠ c'.1 ∧ c.1 ≠ c'.2 ∧ c.2 ≠ c'.1 ∧ c.2 ≠ c'.2
  place : ∀ c ∈ C, ∀ c' ∈ C, d.own c.1 = v → d.own c'.1 = v →
    (d.Ins c (d.pl c'.1) ↔ d.Ins c (d.pl c'.2))
  pos : ∀ c ∈ C, ∀ c' ∈ C, d.own c.1 = v → d.own c'.1 = v → ¬ Link c c'
  clear : ∀ c ∈ C, ∀ u, d.own c.1 = v → d.Hit v u → Und c u → ¬ d.Surv C u

/-- The curves through the place `z` of `v` and the place `z'` of `w` are disjoint in the
drawing: no crossing away from the guide, no strand of one under a cap of the other, and no
alternating caps on one side. -/
structure Dj (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) (w : V) (z' : ℕ) : Prop where
  arcs : ∀ s t, d.Cr v w s t → d.Same C v z s → ¬ d.Same C w z' t
  left : ∀ c u, d.Cap C v z c → d.Hit w u → d.Surv C u → d.Same C w z' (d.pl u) → ¬ Und c u
  right : ∀ c u, d.Cap C w z' c → d.Hit v u → d.Surv C u → d.Same C v z (d.pl u) → ¬ Und c u
  caps : ∀ c c', d.Cap C v z c → d.Cap C w z' c' → Link c c' →
    ¬ (d.Above c z ↔ d.Above c' z')

/-- The crossings of two curves of cut systems: a crossing of the original curves, or a
crossing of two caps. -/
def IsX (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) (w : V) (z' : ℕ) :
    (ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ)) → Prop
  | .inl q => d.Cr v w q.1 q.2 ∧ d.Same C v z q.1 ∧ d.Same C w z' q.2
  | .inr q => d.Cap C v z q.1 ∧ d.Cap C w z' q.2 ∧ Link q.1 q.2 ∧
      (d.Above q.1 z ↔ d.Above q.2 z')

/-- The pair of lifts to which a crossing belongs. -/
def val [Group Λ] (v w : V) : (ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ)) → Λ
  | .inl q => d.H v q.1 * (d.H w q.2)⁻¹
  | .inr q => d.H v (d.pl q.1.1) * (d.H w (d.pl q.2.1))⁻¹

/-- The place `t` lies strictly between `s` and `s'`. -/
def Mid (s t s' : ℕ) : Prop := (s < t ∧ t < s') ∨ (s' < t ∧ t < s)

/-- A side for every point off a trivial curve: the disk it bounds, or the rest. `X u` says
that the guide at the hit `u` is in the disk, and `W w t` says that the place `t` of `w` is
in the disk. -/
structure Disk (C : Finset (ℕ × ℕ)) (v : V) (z : ℕ) (X : ℕ → Prop) (W : V → ℕ → Prop) :
    Prop where
  /-- the guide changes side only at strands of the curve -/
  guide : ∀ u u', u < d.N → u' < d.N → d.own u ≠ v → d.own u' ≠ v → u < u' →
    (∀ y, u < y → y < u' → d.Hit v y → d.Surv C y → ¬ d.Same C v z (d.pl y)) → (X u ↔ X u')
  /-- another curve changes side only at crossings -/
  move : ∀ w t, w ≠ v → t % 2 = 1 → (∀ u, d.Hit w u → d.pl u ≠ t + 1) →
    (∀ s, d.Cr v w s (t + 1) → ¬ d.Same C v z s) → (W w t ↔ W w (t + 2))
  /-- no cap above `u`: the strand stays on one side up to the edge of the strip -/
  free_up : ∀ w u, w ≠ v → d.Hit w u →
    (∀ c, d.Cap C v z c → Und c u → ¬ d.Above c z) →
    ((d.up u → (W w (d.pl u + 1) ↔ X u)) ∧ (¬ d.up u → (W w (d.pl u - 1) ↔ X u)))
  free_down : ∀ w u, w ≠ v → d.Hit w u →
    (∀ c, d.Cap C v z c → Und c u → d.Above c z) →
    ((d.up u → (W w (d.pl u - 1) ↔ X u)) ∧ (¬ d.up u → (W w (d.pl u + 1) ↔ X u)))
  /-- exactly one cap above `u`: the strand changes side once -/
  one_up : ∀ w u c, w ≠ v → d.Hit w u → d.Cap C v z c → Und c u → d.Above c z →
    (∀ c', d.Cap C v z c' → Und c' u → d.Above c' z → c' = c) →
    ((d.up u → (W w (d.pl u + 1) ↔ ¬ X u)) ∧ (¬ d.up u → (W w (d.pl u - 1) ↔ ¬ X u)))
  one_down : ∀ w u c, w ≠ v → d.Hit w u → d.Cap C v z c → Und c u → ¬ d.Above c z →
    (∀ c', d.Cap C v z c' → Und c' u → ¬ d.Above c' z → c' = c) →
    ((d.up u → (W w (d.pl u - 1) ↔ ¬ X u)) ∧ (¬ d.up u → (W w (d.pl u + 1) ↔ ¬ X u)))
  /-- A piece of `w` between two hits lies in the disk, and so does the part of the guide
  between them. Then the two are homotopic, which minimal position excludes. -/
  noGuide : ∀ w p q, w ≠ v → d.Hit w p → d.Hit w q → d.pl p < d.pl q →
    (∀ t, d.pl p < t → t < d.pl q → t % 2 = 1 → W w t) →
    (∀ u, d.Hit w u → d.pl p < d.pl u → d.pl u < d.pl q → ∀ c, d.Cap C v z c → ¬ Und c u) →
    (∀ s t, d.Cr v w s t → d.pl p < t → t < d.pl q → ¬ d.Same C v z s) →
    (∀ c, d.Cap C v z c → Und c p → ¬ (d.Above c z ↔ d.up p)) →
    (∀ c, d.Cap C v z c → Und c q → (d.Above c z ↔ d.up q)) →
    X p → X q →
    (∀ y, Mid p y q → d.Hit v y → d.Surv C y → ¬ d.Same C v z (d.pl y)) → False
  /-- The same with a part of one cap in place of a part of the guide. -/
  noCap : ∀ w p q c, w ≠ v → d.Hit w p → d.Hit w q → d.pl p < d.pl q →
    (∀ t, d.pl p < t → t < d.pl q → t % 2 = 1 → W w t) →
    (∀ u, d.Hit w u → d.pl p < d.pl u → d.pl u < d.pl q → ∀ c, d.Cap C v z c → ¬ Und c u) →
    (∀ s t, d.Cr v w s t → d.pl p < t → t < d.pl q → ¬ d.Same C v z s) →
    d.Cap C v z c → Und c p → Und c q → (d.Above c z ↔ d.up p) → ¬ (d.Above c z ↔ d.up q) →
    (∀ c', d.Cap C v z c' → Und c' p → (d.Above c' z ↔ d.up p) → c' = c) →
    (∀ c', d.Cap C v z c' → Und c' q → ¬ (d.Above c' z ↔ d.up q) → c' = c) → False

end Drawing

open Drawing

/-- Equal or joined by an edge: the relation given by disjoint representatives. -/
def Near (G : SimpleGraph V) (a b : V) : Prop := a = b ∨ G.Adj a b

/-- The conditions on a drawing of the finite family `A` against the guide `x`. The combinatorial
part of the proof uses nothing else. `Handlebody.lean` proves that the curves on the boundary of
a 3-manifold have such a drawing. The number at each field is its number in the paper, and the
names are the published theorems used:

* Minimal position: de Graaf and Schrijver, *Making curves minimally crossing by Reidemeister
  moves*, Theorem 1.
* Bigon criterion: Farb and Margalit, *A Primer on Mapping Class Groups*, Proposition 1.7 and
  Lemma 1.8.
* Dehn's lemma: Hatcher, *Notes on Basic 3-Manifold Topology*, Corollary 3.2.
* Epstein: *Curves on 2-manifolds and isotopies*, Theorem 1.7. -/
structure Picture (G : SimpleGraph V) (x : V) (A : Finset V) [Group Λ]
    (d : Drawing V Λ) : Prop where
  /-- 1. By definition of the hits -/
  own_mem : ∀ u < d.N, d.own u ∈ A
  /-- 2. By definition of the hits -/
  guide_free : ∀ u < d.N, d.own u ≠ x
  /-- 3. By definition of the places -/
  pl_inj : ∀ u u', u < d.N → u' < d.N → d.own u = d.own u' → d.pl u = d.pl u' → u = u'
  /-- 4. By definition of the places -/
  pl_mod : ∀ u < d.N, d.pl u % 4 = 0 ∧ 0 < d.pl u
  /-- 5. By definition of the places; no three curves pass through one point -/
  cr_mod : ∀ v w s t, d.Cr v w s t → s % 4 = 2 ∧ t % 4 = 2
  /-- 6. By definition of `Cr` -/
  cr_symm : ∀ v w s t, d.Cr v w s t → d.Cr w v t s
  /-- 7. By definition of `Cr` -/
  cr_inj : ∀ v w s t s' t', d.Cr v w s t → d.Cr v w s' t' → (s = s' ↔ t = t')
  /-- 8. Adjacent vertices have disjoint curves (Minimal position) -/
  cr_adj : ∀ v w, G.Adj v w → ∀ s t, ¬ d.Cr v w s t
  /-- 9. The same for the guide (Minimal position) -/
  guide_adj : ∀ u < d.N, ¬ G.Adj x (d.own u)
  /-- 10. A curve of a cut system is determined by its caps -/
  congr : ∀ v C C' z z', d.Ok C v → d.Ok C' v → z % 4 ≠ 0 → z' % 4 ≠ 0 →
    (∀ c, d.Cap C v z c ↔ d.Cap C' v z' c) →
    (∀ c, d.Cap C v z c → (d.Ins c z ↔ d.Ins c z')) → d.cls v C z = d.cls v C' z'
  /-- 11. A curve without cuts is the original curve -/
  whole : ∀ v ∈ A, ∀ C z, (∀ c ∈ C, d.own c.1 ≠ v) → d.cls v C z = some v
  /-- 12. A curve with one cap is essential (Bigon criterion) -/
  leaf : ∀ v C z c, d.Ok C v → z % 4 ≠ 0 → (∀ c', d.Cap C v z c' ↔ c' = c) →
    d.cls v C z ≠ none
  /-- 13. A cut writes a loop as a product of two loops (Dehn's lemma) -/
  cut : ∀ v C c z z', c ∉ C → d.own c.1 = v → d.Ok C v → d.Ok (insert c C) v →
    z % 4 ≠ 0 → z' % 4 ≠ 0 → d.Same C v z (d.pl c.1) → d.Same C v z' (d.pl c.1) →
    (d.Ins c z ↔ ¬ d.Ins c z') →
    d.cls v (insert c C) z = none → d.cls v (insert c C) z' = d.cls v C z'
  /-- 14. Curves of one system are disjoint (Dehn's lemma) -/
  system : ∀ v C z z' a b, d.Ok C v → z % 4 ≠ 0 → z' % 4 ≠ 0 →
    d.cls v C z = some a → d.cls v C z' = some b → Near G a b
  /-- 15. A curve and the curves after one more cut have disjoint representatives (Dehn's lemma) -/
  parent : ∀ v C c z z' a b, d.own c.1 = v → d.Ok C v → d.Ok (insert c C) v → z % 4 ≠ 0 →
    z' % 4 ≠ 0 → d.cls v C z = some a → d.cls v (insert c C) z' = some b → Near G a b
  /-- 16. Curves that are disjoint in the drawing. Crossings with the guide are hits and are not
  part of `Dj`, so the guide is left out here (Dehn's lemma) -/
  disjoint : ∀ v ∈ A, ∀ w ∈ A, ∀ C z z' a b, v ≠ x → w ≠ x → v ≠ w → d.Ok C v → d.Ok C w →
    z % 4 ≠ 0 → z' % 4 ≠ 0 → d.Dj C v z w z' → d.cls v C z = some a →
    d.cls w C z' = some b → Near G a b
  /-- 17. A curve that no longer meets the guide (Dehn's lemma) -/
  off : ∀ v ∈ A, ∀ C z a, d.Ok C v → z % 4 ≠ 0 →
    (∀ u, d.Hit v u → d.Surv C u → ¬ d.Same C v z (d.pl u)) → d.cls v C z = some a → Near G x a
  /-- 18. Parity for the guide (Dehn's lemma) -/
  guide_pair : ∀ v C u, d.Ok C v → d.Hit v u → d.Surv C u →
    ∃ u', u' ≠ u ∧ d.Hit v u' ∧ d.Surv C u' ∧ d.Same C v (d.pl u) (d.pl u') ∧
      d.H v (d.pl u) = d.H v (d.pl u')
  /-- 19. Parity for a part of the guide with both ends on one lift (Dehn's lemma) -/
  guide_between : ∀ v w C p q u, d.Ok C v → d.Ok C w → d.Hit v p → d.Hit v q → d.Hit w u →
    d.Surv C p → d.Surv C q → d.Surv C u → d.Same C v (d.pl p) (d.pl q) →
    d.H v (d.pl p) = d.H v (d.pl q) → p < u → u < q →
    ((v = w ∧ (d.Same C v (d.pl p) (d.pl u) → d.H v (d.pl u) ≠ d.H v (d.pl p))) ∨
      (v ≠ w ∧ d.Dj C v (d.pl p) w (d.pl u))) →
    ∃ u', u' ≠ u ∧ p < u' ∧ u' < q ∧ d.Hit w u' ∧ d.Surv C u' ∧
      d.Same C w (d.pl u) (d.pl u') ∧ d.H w (d.pl u) = d.H w (d.pl u')
  /-- 20. Parity for two curves of cut systems (Dehn's lemma) -/
  cross_pair : ∀ v w C z z' q, v ≠ w → d.Ok C v → d.Ok C w → z % 4 ≠ 0 → z' % 4 ≠ 0 →
    (∀ c u, d.Cap C v z c → d.Hit w u → d.Surv C u → d.Same C w z' (d.pl u) → ¬ Und c u) →
    (∀ c u, d.Cap C w z' c → d.Hit v u → d.Surv C u → d.Same C v z (d.pl u) → ¬ Und c u) →
    d.IsX C v z w z' q → ∃ q', q' ≠ q ∧ d.IsX C v z w z' q' ∧ d.val v w q' = d.val v w q
  /-- 21. Parity for an arc of an original curve with both ends on one lift of a curve with one
  cap (Dehn's lemma) -/
  arc_between : ∀ v w C z' k s t s' t' s₁ t₁, v ≠ w → d.Ok C w → z' % 4 ≠ 0 →
    (∀ c', d.Cap C w z' c' ↔ c' = k) →
    (∀ u, d.Hit v u → Mid s (d.pl u) s' → ¬ Und k u) →
    d.Cr v w s t → d.Cr v w s' t' → d.Cr v w s₁ t₁ →
    d.Same C w z' t → d.Same C w z' t' → d.Same C w z' t₁ → Mid s s₁ s' →
    d.H v s * (d.H w t)⁻¹ = d.H v s' * (d.H w t')⁻¹ →
    d.H v s₁ * (d.H w t₁)⁻¹ ≠ d.H v s * (d.H w t)⁻¹ →
    ∃ s₂ t₂, (s₂ ≠ s₁) ∧ d.Cr v w s₂ t₂ ∧ d.Same C w z' t₂ ∧ Mid s s₂ s' ∧
      d.H v s₂ * (d.H w t₂)⁻¹ = d.H v s₁ * (d.H w t₁)⁻¹
  /-- 22. The loop made of one arc of each of two original curves (Dehn's lemma, Bigon criterion) -/
  dehn : ∀ v w s t s' t', v ≠ w → d.Cr v w s t → d.Cr v w s' t' → s ≠ s' →
    d.H v s * (d.H w t)⁻¹ = d.H v s' * (d.H w t')⁻¹ →
    (∀ s₁ t₁, d.Cr v w s₁ t₁ → Mid s s₁ s' → ¬ Mid t t₁ t') →
    ∃ y : V, ∀ m ∈ A, ∀ C z a, m ≠ x → m ≠ v → m ≠ w → d.Ok C m → z % 4 ≠ 0 →
      (∀ s₁ t₁, d.Cr m v s₁ t₁ → ¬ d.Same C m z s₁) →
      (∀ s₁ t₁, d.Cr m w s₁ t₁ → ¬ d.Same C m z s₁) →
      (∀ c u, d.Cap C m z c → d.Hit v u → Mid s (d.pl u) s' → ¬ Und c u) →
      (∀ c u, d.Cap C m z c → d.Hit w u → Mid t (d.pl u) t' → ¬ Und c u) →
      d.cls m C z = some a → Near G y a
  /-- 23. A trivial curve bounds a disk on the surface (Epstein, Bigon criterion) -/
  disk : ∀ v C z, d.Ok C v → z % 4 ≠ 0 → d.cls v C z = none → ∃ X W, d.Disk C v z X W

end DiskGraphs
