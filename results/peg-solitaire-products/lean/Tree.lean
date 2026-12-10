import Gluing

namespace PegProduct

def AllTiles : Prop := ∀ m n, 0 < m → 0 < n → Tile m n

abbrev Subtree (H : Board W) (parent : TileEmbedding H) := TileLink H parent × (W → Prop)

/-- A tree of embedded tiles. The parent tile and the child regions partition the region. -/
inductive TileTree (H : Board W) : TileEmbedding H → (W → Prop) → Prop where
  | node {tile : TileEmbedding H} {region : W → Prop} (children : List (Subtree H tile))
      (partition : ∀ w, region w ↔ (∃ v, tile.site v = w) ∨
        ∃ c ∈ children, c.2 w)
      (separate : ∀ c ∈ children, ∀ v, ¬ c.2 (tile.site v))
      (siblings : children.Pairwise (fun c d => disjoint c.2 d.2))
      (descend : ∀ c ∈ children, TileTree H c.1.child c.2) : TileTree H tile region

theorem TileTree.contains {H : Board W} {tile : TileEmbedding H} {region : W → Prop}
    (tree : TileTree H tile region) (v) : region (tile.site v) := by
  cases tree with
  | node _ partition _ _ _ => exact (partition _).mpr (.inl ⟨v, rfl⟩)

theorem TileTree.clears {H : Board W} {tile : TileEmbedding H} {region : W → Prop}
    (tree : TileTree H tile region) (tiles : AllTiles) : TileClears H tile region := by
  classical
  induction tree with
  | @node tile region children partition separate siblings descend ih =>
    intro x y e frame
    obtain ⟨states, trace, rows, cols⟩ := tiles tile.m tile.n tile.m_pos tile.n_pos x y e
    let job (c : {c // c ∈ children}) : Job H tile.site :=
      c.val.1.job ((descend c.val c.property).contains) (separate c.val c.property)
        (ih c.val c.property)
    let jobs := children.attach.map job
    let outside : W → Prop := fun w => ¬region w ∧ frame w
    have pairwise : jobs.Pairwise (fun a b => disjoint a.region b.region) := by
      apply List.pairwise_map.mpr
      have h : (children.attach.map Subtype.val).Pairwise (fun c d => disjoint c.2 d.2) := by
        rw [List.attach_map_subtype_val]
        exact siblings
      exact (List.pairwise_map (f := Subtype.val)).mp h
    have room : ∀ j ∈ jobs, disjoint j.region outside := by
      intro j hj w hw ext
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hj
      exact ext.1 ((partition w).mpr (.inr ⟨c.val, c.property, hw⟩))
    have times : ∀ j ∈ jobs, ∃ s ∈ states, j.ready s := by
      intro j hj
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hj
      exact tile.mixed_at rows cols c.val.1.tag
    have schedule := trace.schedule tile.injective tile.edge jobs outside pairwise room times
    have start : framed tile.site (pending jobs outside) (oneHole x) =
        overlay region frame (oneHole (tile.site x)) := by
      funext w
      apply propext
      by_cases image : ∃ v, tile.site v = w
      · obtain ⟨v, rfl⟩ := image
        have hv := (partition _).mpr (.inl ⟨v, rfl⟩)
        simp only [framed_inside tile.injective, overlayOn hv, oneHole, ne_eq]
        exact not_congr ⟨congrArg tile.site, fun h => tile.injective h⟩
      · rw [framed_outside image]
        have childrenCover : (∃ j ∈ jobs, j.region w) ↔ region w := by
          constructor
          · rintro ⟨j, hj, hr⟩
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hj
            exact (partition w).mpr (.inr ⟨c.val, c.property, hr⟩)
          · intro hw
            rcases (partition w).mp hw with hi | ⟨c, hc, hcw⟩
            · exact False.elim (image hi)
            · exact ⟨job ⟨c,hc⟩, List.mem_map.mpr ⟨⟨c,hc⟩, by simp, rfl⟩, hcw⟩
        have notEndpoint : w ≠ tile.site x := fun h => image ⟨x, h.symm⟩
        by_cases rw : region w <;> simp [pending, outside, childrenCover, overlay, rw, oneHole, notEndpoint]
    have finish : framed tile.site outside (singleton y) =
        overlay region frame (singleton (tile.site y)) := by
      funext w
      apply propext
      by_cases image : ∃ v, tile.site v = w
      · obtain ⟨v, rfl⟩ := image
        have hv := (partition _).mpr (.inl ⟨v, rfl⟩)
        simp only [framed_inside tile.injective, overlayOn hv, singleton]
        exact ⟨congrArg tile.site, fun h => tile.injective h⟩
      · rw [framed_outside image]
        have notEndpoint : w ≠ tile.site y := fun h => image ⟨y, h.symm⟩
        by_cases rw : region w <;> simp [outside, overlay, rw, singleton, notEndpoint]
    change Reach H (framed tile.site (pending jobs outside) (oneHole x))
      (framed tile.site outside (singleton y)) at schedule
    rw [start, finish] at schedule
    exact schedule

theorem TileTree.solves {H : Board W} {tile : TileEmbedding H}
    (tree : TileTree H tile full) (tiles : AllTiles) (x : Sites tile.m tile.n) :
    ∃ y states, Trace H (oneHole (tile.site x)) states (singleton y) := by
  obtain ⟨y, edge⟩ : ∃ y, (product (star tile.m) (star tile.n)).adj x y := by
    let leaf : Fin (tile.m+1) := ⟨1, by have := tile.m_pos; omega⟩
    by_cases h : x.1.val = 0
    · refine ⟨(leaf, x.2), .inr ⟨rfl, ?_, .inl h⟩⟩
      intro eq
      have hv := congrArg Fin.val eq
      simp [leaf, h] at hv
    · exact ⟨(0, x.2), .inr ⟨rfl, fun e => h (congrArg Fin.val e), .inr rfl⟩⟩
  obtain ⟨states, trace⟩ := (tree.clears tiles x y edge empty).trace
  have whole (inside : W → Prop) : overlay full empty inside = inside := by
    funext w
    exact propext (overlayOn (show full w from trivial))
  exact ⟨tile.site y, states, by simpa only [whole] using trace⟩

end PegProduct
