import Fiber

namespace PegProduct

theorem mixed_on_star {s fiber : V → Prop} {adj : V → V → Prop} {center : V}
    (hc : fiber center)
    (centerEdge : ∀ v, fiber v → v ≠ center → adj v center ∧ adj center v)
    (mixed : Mixed s fiber) :
    ∃ a b, fiber a ∧ fiber b ∧ s a ∧ ¬s b ∧ adj a b ∧ adj b a := by
  classical
  by_cases h : s center
  · obtain ⟨v, hv, he⟩ := mixed.2
    have ne : v ≠ center := fun e => he (e ▸ h)
    exact ⟨center, v, hc, hv, h, he, (centerEdge v hv ne).2, (centerEdge v hv ne).1⟩
  · obtain ⟨v, hv, ho⟩ := mixed.1
    have ne : v ≠ center := fun e => h (e ▸ ho)
    exact ⟨v, center, hv, hc, ho, h, (centerEdge v hv ne).1, (centerEdge v hv ne).2⟩

abbrev Sites (m n : Nat) := Fin (m+1) × Fin (n+1)
abbrev FiberId (m n : Nat) := Fin (m+1) ⊕ Fin (n+1)

def siteFiber (tag : FiberId m n) (v : Sites m n) : Prop :=
  match tag with
  | .inl i => v.1 = i
  | .inr j => v.2 = j

theorem mixed_cover_edge {m n : Nat} {s : Sites m n → Prop} (tag : FiberId m n)
    (mixed : Mixed s (siteFiber tag)) :
    ∃ a b, siteFiber tag a ∧ siteFiber tag b ∧ s a ∧ ¬s b ∧
      (product (star m) (star n)).adj a b ∧ (product (star m) (star n)).adj b a := by
  cases tag with
  | inl i =>
    apply mixed_on_star (fiber := siteFiber (Sum.inl i : FiberId m n)) (center := (i, 0)) rfl _ mixed
    intro ⟨r,c⟩ hr ne
    change r = i at hr
    subst r
    have nc : c ≠ 0 := fun e => ne (Prod.ext rfl e)
    exact ⟨.inl ⟨rfl, nc, .inr rfl⟩, .inl ⟨rfl, Ne.symm nc, .inl rfl⟩⟩
  | inr j =>
    apply mixed_on_star (fiber := siteFiber (Sum.inr j : FiberId m n)) (center := (0, j)) rfl _ mixed
    intro ⟨r,c⟩ hc ne
    change c = j at hc
    subst c
    have nr : r ≠ 0 := fun e => ne (Prod.ext e rfl)
    exact ⟨.inr ⟨rfl, nr, .inr rfl⟩, .inr ⟨rfl, Ne.symm nr, .inl rfl⟩⟩

structure TileEmbedding (H : Board W) where
  m : Nat
  n : Nat
  m_pos : 0 < m
  n_pos : 0 < n
  site : Sites m n → W
  injective : Function.Injective site
  edge : ∀ {v w}, (product (star m) (star n)).adj v w → H.adj (site v) (site w)

structure TileLink (H : Board W) (parent : TileEmbedding H) where
  child : TileEmbedding H
  tag : FiberId parent.m parent.n
  matchSite : Sites parent.m parent.n → Sites child.m child.n
  bridge : ∀ v, siteFiber tag v → H.adj (child.site (matchSite v)) (parent.site v)
  childEdge : ∀ v w, siteFiber tag v → siteFiber tag w →
    (product (star parent.m) (star parent.n)).adj v w →
    (product (star child.m) (star child.n)).adj (matchSite v) (matchSite w)

def TileClears (H : Board W) (tile : TileEmbedding H) (region : W → Prop) : Prop :=
  ∀ x y, (product (star tile.m) (star tile.n)).adj x y →
    Clears H region (tile.site x) (tile.site y)

def TileLink.job {H : Board W} {parent : TileEmbedding H} (link : TileLink H parent)
    {region : W → Prop} (inside : ∀ v, region (link.child.site v))
    (separate : ∀ v, ¬region (parent.site v)) (childSolves : TileClears H link.child region) :
    Job H parent.site where
  region := region
  ready := fun s => Mixed s (siteFiber link.tag)
  separate := separate
  clear := by
    intro s q mixed parentState
    obtain ⟨a,b,fa,fb,occupied,vacant,ab,ba⟩ := mixed_cover_edge link.tag mixed
    exact region_attachment (separate a) (separate b)
      (inside (link.matchSite a)) (inside (link.matchSite b))
      ((parentState a).mpr occupied) (fun h => vacant ((parentState b).mp h))
      (link.bridge a fa) (parent.edge ab) (link.bridge b fb) (parent.edge ba)
      (childSolves _ _ (link.childEdge a b fa fb ab))

theorem TileEmbedding.mixed_at {H : Board W} (tile : TileEmbedding H)
    {states : List (Sites tile.m tile.n → Prop)}
    (rows : ∀ i, ∃ s ∈ states, Mixed s (fun v => v.1 = i))
    (cols : ∀ j, ∃ s ∈ states, Mixed s (fun v => v.2 = j))
    (tag : FiberId tile.m tile.n) : ∃ s ∈ states, Mixed s (siteFiber tag) := by
  cases tag with
  | inl i => exact rows i
  | inr j => exact cols j

end PegProduct
