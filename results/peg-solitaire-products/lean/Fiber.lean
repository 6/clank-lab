import Schedule

namespace PegProduct

theorem Jump.keeps_some {G : Board V} {s t fiber : V → Prop} (step : Jump G s t)
    (occupied : ∀ v, fiber v → s v)
    {p q r : V} (hp : fiber p) (hq : fiber q) (hr : fiber r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : ∃ v, fiber v ∧ t v := by
  obtain ⟨a,b,c,_,_,_,_,_,_,_,_, update⟩ := step
  have survivor : (p ≠ a ∧ p ≠ b) ∨ (q ≠ a ∧ q ≠ b) ∨ (r ≠ a ∧ r ≠ b) := by
    classical
    grind
  rcases survivor with h | h | h
  · exact ⟨p, hp, (update p).mpr (.inr ⟨occupied p hp, h⟩)⟩
  · exact ⟨q, hq, (update q).mpr (.inr ⟨occupied q hq, h⟩)⟩
  · exact ⟨r, hr, (update r).mpr (.inr ⟨occupied r hr, h⟩)⟩

theorem Trace.mixed_of_three {G : Board V} {s t : V → Prop} {states}
    (trail : Trace G s states t) {fiber : V → Prop}
    (initial : ∃ v, fiber v ∧ s v) (final : ∃ v, fiber v ∧ ¬t v)
    {p q r : V} (hp : fiber p) (hq : fiber q) (hr : fiber r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ∃ u ∈ states, Mixed u fiber := by
  classical
  induction trail with
  | nil s => exact ⟨s, by simp, initial, final⟩
  | @cons s u states t jump tail ih =>
    by_cases vacancy : ∃ v, fiber v ∧ ¬s v
    · exact ⟨s, by simp, initial, vacancy⟩
    · have all : ∀ v, fiber v → s v := by
        intro v hv
        exact Classical.byContradiction (fun h => vacancy ⟨v, hv, h⟩)
      obtain ⟨state, mem, hm⟩ := ih (jump.keeps_some all hp hq hr pq pr qr) final
      exact ⟨state, List.mem_cons_of_mem _ mem, hm⟩

theorem Trace.endpoint_mixing {G : Board V} {x y : V} {states}
    (trail : Trace G (oneHole x) states (singleton y)) {fiber : V → Prop}
    {p q r : V} (hp : fiber p) (hq : fiber q) (hr : fiber r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : ∃ u ∈ states, Mixed u fiber := by
  classical
  have oneHoleOccupied : ∃ v, fiber v ∧ oneHole x v := by
    by_cases h : p = x
    · exact ⟨q, hq, h ▸ Ne.symm pq⟩
    · exact ⟨p, hp, h⟩
  have singletonVacant : ∃ v, fiber v ∧ ¬singleton y v := by
    by_cases h : p = y
    · exact ⟨q, hq, h ▸ Ne.symm pq⟩
    · exact ⟨p, hp, h⟩
  exact trail.mixed_of_three oneHoleOccupied singletonVacant hp hq hr pq pr qr

theorem thick_tile (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (solve : ∀ x y, (product (star m) (star n)).adj x y →
        Reach (product (star m) (star n)) (oneHole x) (singleton y)) : Tile m n := by
  intro x y h
  obtain ⟨states, trace⟩ := (solve x y h).trace
  refine ⟨states, trace, ?_, ?_⟩
  · intro i
    let p : Fin (n+1) := ⟨0, by omega⟩
    let q : Fin (n+1) := ⟨1, by omega⟩
    let r : Fin (n+1) := ⟨2, by omega⟩
    refine trace.endpoint_mixing (p := (i,p)) (q := (i,q)) (r := (i,r))
      rfl rfl rfl ?_ ?_ ?_
    all_goals intro e; have h := congrArg (fun v => v.2.val) e; simp [p, q, r] at h
  · intro j
    let p : Fin (m+1) := ⟨0, by omega⟩
    let q : Fin (m+1) := ⟨1, by omega⟩
    let r : Fin (m+1) := ⟨2, by omega⟩
    refine trace.endpoint_mixing (p := (p,j)) (q := (q,j)) (r := (r,j))
      rfl rfl rfl ?_ ?_ ?_
    all_goals intro e; have h := congrArg (fun v => v.1.val) e; simp [p, q, r] at h

end PegProduct
