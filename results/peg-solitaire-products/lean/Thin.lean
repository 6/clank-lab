import Extensions

namespace PegProduct

theorem Trace.marked_split {G : Board V} {s t q : V → Prop} {states}
    (trail : Trace G s states t) (event : q ∈ states) :
    ∃ before after, Trace G s before q ∧ Trace G q after t ∧
      ∀ w ∈ states, w ∈ before ∨ w ∈ after := by
  induction trail with
  | nil s =>
    have e : q = s := by simpa using event
    subst q
    exact ⟨_, _, .nil _, .nil _, fun _ h => .inl h⟩
  | @cons s p states t step tail ih =>
    rcases List.mem_cons.mp event with eq | later
    · subst q
      exact ⟨[s], s :: states, .nil _, .cons step tail, fun _ h => .inr h⟩
    · obtain ⟨before, after, lower, upper, mem⟩ := ih later
      refine ⟨s :: before, after, .cons step lower, upper, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with e | h
      · exact .inl (List.mem_cons.mpr (.inl e))
      · exact (mem w h).imp (List.mem_cons_of_mem _) id

theorem Trace.first_mem {G : Board V} {s t : V → Prop} {states}
    (trail : Trace G s states t) : s ∈ states := by
  cases trail <;> simp

theorem Trace.join {G : Board V} {s q t : V → Prop} {before after}
    (lower : Trace G s before q) (upper : Trace G q after t) :
    ∃ both, Trace G s both t ∧ ∀ w, w ∈ before ∨ w ∈ after → w ∈ both := by
  induction lower with
  | nil =>
    exact ⟨after, upper, fun w h => h.elim
      (fun hm => (List.mem_singleton.mp hm).symm ▸ upper.first_mem) id⟩
  | @cons s p before q step lower ih =>
    obtain ⟨both, final, keep⟩ := ih upper
    refine ⟨s :: both, .cons step final, ?_⟩
    intro w h
    rcases h with h | h
    · rcases List.mem_cons.mp h with e | h
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons_of_mem _ (keep w (.inl h))
    · exact List.mem_cons_of_mem _ (keep w (.inr h))

structure RungStep (H : Board W) (rung : W → Prop) (s t : W → Prop) : Prop where
  sites : ∃ (frame : W → Prop) (a b ap bp : W),
    rung = (fun v => v = ap ∨ v = bp) ∧ a ≠ ap ∧ a ≠ bp ∧ b ≠ ap ∧ b ≠ bp ∧ ap ≠ bp ∧
    frame a ∧ ¬frame b ∧ H.adj ap a ∧ H.adj a b ∧ H.adj bp b ∧ H.adj b a ∧
    s = overlay rung frame full ∧ t = overlay rung frame empty

theorem RungStep.trace {H : Board W} {rung s t : W → Prop} (step : RungStep H rung s t) :
    ∃ states, Trace H s states t ∧ ∃ mixed ∈ states, Mixed mixed rung := by
  obtain ⟨frame,a,b,ap,bp,rfl,aa,ab,ba,bb,apart,ha,hb,inA,abEdge,inB,baEdge,rfl,rfl⟩ := step.sites
  exact rung_attachment ⟨aa,ab⟩ ⟨ba,bb⟩ apart ha hb inA abEdge inB baEdge

inductive RungChain (H : Board W) (fibers : I → W → Prop) :
    List I → (W → Prop) → (W → Prop) → Prop where
  | nil (state) : RungChain H fibers [] state state
  | cons : RungStep H (fibers i) s q → RungChain H fibers more q t →
      RungChain H fibers (i :: more) s t

theorem RungChain.trace {H : Board W} {fibers : I → W → Prop} {rungs s t}
    (chain : RungChain H fibers rungs s t) :
    ∃ states, Trace H s states t ∧
      ∀ i ∈ rungs, ∃ mixed ∈ states, Mixed mixed (fibers i) := by
  induction chain with
  | nil => exact ⟨_, .nil _, by simp⟩
  | @cons i s q more t next rest ih =>
    obtain ⟨_, one, witness, atOne, mixed⟩ := next.trace
    obtain ⟨_, remaining, otherEvents⟩ := ih
    obtain ⟨states, plays, retains⟩ := one.join remaining
    refine ⟨states, plays, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with e | later
    · subst j
      exact ⟨witness, retains witness (.inl atOne), mixed⟩
    · obtain ⟨w, hw, hm⟩ := otherEvents j later
      exact ⟨w, retains w (.inr hw), hm⟩

def rowFiber (i : Fin (m+1)) (v : Sites m n) : Prop := v.1 = i

structure ThinSquare (m : Nat) (x y : Sites m 1) where
  embedding : Embedding (starProduct 1 1) (starProduct m 1)
  hole : Sites 1 1
  last : Sites 1 1
  edge : (starProduct 1 1).adj hole last
  oldRow : Fin 2 → Fin (m+1)
  rowCoordinates : ∀ v, (embedding.site v).1 = oldRow v.1
  fresh : List (Fin (m+1))
  cover : ∀ i, (∃ j, oldRow j = i) ∨ i ∈ fresh
  before : Sites m 1 → Prop
  after : Sites m 1 → Prop
  first : framed embedding.site before (oneHole hole) = oneHole x
  final : framed embedding.site after (singleton last) = singleton y
  patch : ∀ state, Mixed state (rowFiber (0 : Fin 2)) →
    RungChain (starProduct m 1) rowFiber fresh
      (framed embedding.site before state) (framed embedding.site after state)

def ThinGeometry : Prop := ∀ m, 2 ≤ m → ∀ x y, (starProduct m 1).adj x y →
  Nonempty (ThinSquare m x y)

theorem thin_of_geometry (geometry : ThinGeometry) (m : Nat) (positive : 0 < m) :
    Tile 1 m := by
  by_cases e : m = 1
  · subst m
    exact tile11
  have big : 2 ≤ m := by omega
  apply tile_transpose m 1
  intro x y edge
  obtain ⟨square⟩ := geometry m big x y edge
  obtain ⟨states, path, oldRows, _⟩ := tile11 square.hole square.last square.edge
  obtain ⟨central, event, mixed⟩ := oldRows 0
  obtain ⟨before, after, lower, upper, retainsEvent⟩ := path.marked_split event
  let f := square.embedding.site
  have lower' := lower.frame f square.embedding.injective square.embedding.edge square.before
  have upper' := upper.frame f square.embedding.injective square.embedding.edge square.after
  obtain ⟨_, moves, newEvents⟩ := (square.patch central mixed).trace
  obtain ⟨_, beforeAndRungs, retainsLower⟩ := lower'.join moves
  obtain ⟨all, play, retainsAll⟩ := beforeAndRungs.join upper'
  change Trace (starProduct m 1) (framed f square.before (oneHole square.hole)) all
    (framed f square.after (singleton square.last)) at play
  rw [show f = square.embedding.site from rfl, square.first, square.final] at play
  refine ⟨all, play, ?_, ?_⟩
  · intro i
    rcases square.cover i with ⟨j, hj⟩ | fresh
    · obtain ⟨w, hw, ⟨a, ha, occ⟩, ⟨b, hb, vac⟩⟩ := oldRows j
      have ha' : (f a).1 = i := (square.rowCoordinates a).trans ((congrArg square.oldRow ha).trans hj)
      have hb' : (f b).1 = i := (square.rowCoordinates b).trans ((congrArg square.oldRow hb).trans hj)
      have liftMixed (outside) : Mixed (framed f outside w) (rowFiber i) :=
        ⟨⟨f a, ha', (framed_inside square.embedding.injective outside w a).mpr occ⟩,
         ⟨f b, hb', fun h => vac ((framed_inside square.embedding.injective outside w b).mp h)⟩⟩
      rcases retainsEvent w hw with early | late
      · exact ⟨_, retainsAll _ (.inl (retainsLower _ (.inl (List.mem_map_of_mem early)))), liftMixed _⟩
      · exact ⟨_, retainsAll _ (.inr (List.mem_map_of_mem late)), liftMixed _⟩
    · obtain ⟨w, hw, hm⟩ := newEvents i fresh
      exact ⟨w, retainsAll _ (.inl (retainsLower _ (.inr hw))), hm⟩
  · intro j
    let p : Fin (m+1) := ⟨0, by omega⟩
    let q : Fin (m+1) := ⟨1, by omega⟩
    let r : Fin (m+1) := ⟨2, by omega⟩
    refine play.endpoint_mixing (p := (p,j)) (q := (q,j)) (r := (r,j)) rfl rfl rfl ?_ ?_ ?_
    all_goals intro e; have h := congrArg (fun v => v.1.val) e; simp [p, q, r] at h

theorem conjecture_of_geometry (spanning : SpanningGeometry)
    (thin : ThinGeometry) (pump : PumpGeometry) : Claim :=
  main_of_inputs ⟨assembly_of_geometry spanning, tile_transpose, thin_of_geometry thin,
    tile_bases, pump_of_geometry pump⟩

#print axioms conjecture_of_geometry

end PegProduct
