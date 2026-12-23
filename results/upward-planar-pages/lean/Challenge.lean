import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Topology.Path
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Upward planar digraphs and upward book embeddings

The definitions below are those of the paper. The theorem proved in `Main.lean`
is `UpwardBooks.upwardPlanar_pages_unbounded : UpwardBooks.Statement`.
-/

namespace UpwardBooks

variable {V : Type}

/-- An upward planar drawing of a digraph `G` in the plane `ℝ × ℝ`. Vertices are
distinct points. An arc from `u` to `v` is a continuous curve from the point of `u`
to the point of `v` whose height (the second coordinate) strictly increases. A curve
passes through no vertices other than its ends, and the curves of two different arcs
meet only at points that represent vertices. -/
structure UpwardDrawing (G : Digraph V) where
  point : V → ℝ × ℝ
  point_injective : Function.Injective point
  curve : ∀ u v, G.Adj u v → Path (point u) (point v)
  rising : ∀ u v (h : G.Adj u v), StrictMono fun t => (curve u v h t).2
  avoids : ∀ u v (h : G.Adj u v) t w, curve u v h t = point w → w = u ∨ w = v
  planar : ∀ u v (h : G.Adj u v) u' v' (h' : G.Adj u' v') s t,
    (u, v) ≠ (u', v') → curve u v h s = curve u' v' h' t → ∃ w, curve u v h s = point w

/-- A digraph is upward planar if it has an upward planar drawing. -/
def UpwardPlanar (G : Digraph V) : Prop := Nonempty (UpwardDrawing G)

/-- An upward book embedding of `G` with `p` pages. The vertices have distinct
positions on the spine, every arc goes from a smaller to a larger position, and
arcs with alternating ends are on different pages. -/
structure UpwardBook (G : Digraph V) (p : ℕ) where
  position : V → ℕ
  position_injective : Function.Injective position
  forward : ∀ u v, G.Adj u v → position u < position v
  page : ∀ u v, G.Adj u v → Fin p
  noncrossing : ∀ u v (h : G.Adj u v) w z (h' : G.Adj w z),
    position u < position w → position w < position v → position v < position z →
      page u v h ≠ page w z h'

/-- No number of pages suffices for all finite upward planar digraphs. -/
def Statement : Prop :=
  ∀ p : ℕ, ∃ (n : ℕ) (G : Digraph (Fin n)), UpwardPlanar G ∧ IsEmpty (UpwardBook G p)

end UpwardBooks
