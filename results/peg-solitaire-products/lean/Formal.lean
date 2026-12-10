import Reduction

namespace PegProduct

theorem Jump.rename {G : Board V} {H : Board W} {s t : V → Prop}
    (f : V → W) (g : W → V) (sub : ∀ v, g (f v) = v) (sur : ∀ w, f (g w) = w)
    (edge : ∀ {a b}, G.adj a b → H.adj (f a) (f b))
    (step : Jump G s t) :
    Jump H (fun w => s (g w)) (fun w => t (g w)) := by
  obtain ⟨a,b,c,hab,hbc,hac,eab,ebc,ha,hb,hc,ht⟩ := step
  refine ⟨f a, f b, f c, ?_, ?_, ?_, edge eab, edge ebc, ?_, ?_, ?_, ?_⟩
  · intro h; exact hab (by simpa only [sub] using congrArg g h)
  · intro h; exact hbc (by simpa only [sub] using congrArg g h)
  · intro h; exact hac (by simpa only [sub] using congrArg g h)
  · simpa only [sub]
  · simpa only [sub]
  · simpa only [sub]
  · intro w
    have eqv (v : V) : g w = v ↔ w = f v := by
      constructor
      · intro h; simpa only [sur] using congrArg f h
      · intro h; simpa only [sub] using congrArg g h
    simpa only [ne_eq, eqv] using ht (g w)

theorem Trace.rename {G : Board V} {H : Board W} {s t : V → Prop} {states}
    (f : V → W) (g : W → V) (sub : ∀ v, g (f v) = v) (sur : ∀ w, f (g w) = w)
    (edge : ∀ {a b}, G.adj a b → H.adj (f a) (f b))
    (trail : Trace G s states t) :
    Trace H (fun w => s (g w)) (states.map (fun q w => q (g w))) (fun w => t (g w)) := by
  induction trail with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (step.rename f g sub sur edge) ih

theorem tile_transpose (m n : Nat) (tile : Tile m n) : Tile n m := by
  intro x y e
  have swapEdge {a b : Fin (n+1) × Fin (m+1)}
      (h : (product (star n) (star m)).adj a b) :
      (product (star m) (star n)).adj a.swap b.swap := Or.symm h
  have swapBack {a b : Fin (m+1) × Fin (n+1)}
      (h : (product (star m) (star n)).adj a b) :
      (product (star n) (star m)).adj a.swap b.swap := Or.symm h
  obtain ⟨states, trail, rows, cols⟩ := tile x.swap y.swap (swapEdge e)
  refine ⟨states.map (fun s v => s v.swap), ?_, ?_, ?_⟩
  · simpa only [ne_eq, Prod.swap_inj] using
      trail.rename Prod.swap Prod.swap Prod.swap_swap Prod.swap_swap (fun h => swapBack h)
  · intro i
    obtain ⟨s, hs, ⟨a, ha, apeg⟩, b, hb, bhole⟩ := cols i
    exact ⟨(fun v => s v.swap), List.mem_map.mpr ⟨s, hs, rfl⟩,
      ⟨a.swap, ha, apeg⟩, b.swap, hb, bhole⟩
  · intro j
    obtain ⟨s, hs, ⟨a, ha, apeg⟩, b, hb, bhole⟩ := rows j
    exact ⟨(fun v => s v.swap), List.mem_map.mpr ⟨s, hs, rfl⟩,
      ⟨a.swap, ha, apeg⟩, b.swap, hb, bhole⟩

end PegProduct
