import MarkedKeys

/-! Profiles just before a scheduled label, expressed by local key comparisons. -/
namespace Traffic.V2.Schedule
open Finset
noncomputable section

variable {g : Grid} {α : Type}

/-- Each site contributes one increment for each admitted label with a smaller key. -/
def beforeKey (C : Config g α) (B : Stage) (x : Fin g.m → α) (a : Keys.Label g.m) :
    Profile g.m := fun i =>
  start C B i + (#((E C x).filter (fun c => c.1 = i ∧
    Keys.key C.D B.k (y C x) B.v c < Keys.key C.D B.k (y C x) B.v a)) : ℝ) * C.τ

private theorem mem_left_iff {β γ : Type} [LinearOrder γ] {f : β → γ}
    {U V : List β} {a c : β}
    (ho : (U ++ a :: V).Pairwise (fun u v => f u < f v)) :
    c ∈ U ↔ c ∈ U ++ a :: V ∧ f c < f a := by
  obtain ⟨_, hv, huv⟩ := List.pairwise_append.mp ho
  constructor
  · intro hc
    exact ⟨List.mem_append_left _ hc, huv c hc a List.mem_cons_self⟩
  · rintro ⟨hc, hlt⟩
    rcases List.mem_append.mp hc with h | h
    · exact h
    rcases List.mem_cons.mp h with rfl | h
    · exact (lt_irrefl _ hlt).elim
    · exact (hlt.asymm ((List.pairwise_cons.mp hv).1 _ h)).elim

variable {C : Config g α} (B : Stage) {x x' : Fin g.m → α} {a : Keys.Label g.m}

/-- Strict key order identifies the prefix used in the swap calculation. -/
theorem before_eq_beforeKey (ha : a ∈ E C x) :
    PairGain.before Prod.fst C.τ (start C B) (steps C B x) a = beforeKey C B x a := by
  have hs : a ∈ steps C B x := by
    rw [← List.mem_toFinset, steps, Keys.listed]
    exact ha
  obtain ⟨U, V, he⟩ := List.mem_iff_append.mp hs
  have hn : (steps C B x).Nodup := Keys.nodup ..
  have ho := Keys.ordered (E C x) C.D B.k (y C x) B.v
  change (steps C B x).Pairwise _ at ho
  have hl : U.length ≤ (steps C B x).length := by simp [he]
  have hrow := after C B x hl
  rw [sites, ← List.map_take, he, List.take_left] at hrow
  funext i
  have hr := Stairs.row_prefix g (start C B) C.τ (keep C B x) (steps C B x) hn hl i
  rw [he] at hn ho
  rw [he, PairGain.before_eq _ _ _ hn, hrow, path, hr, he, List.take_left]
  have hcount : U.toFinset.filter (fun c => c.1 = i) =
      (E C x).filter (fun c => c.1 = i ∧
        Keys.key C.D B.k (y C x) B.v c < Keys.key C.D B.k (y C x) B.v a) := by
    ext c
    rw [mem_filter, List.mem_toFinset, mem_left_iff ho, ← he, ← List.mem_toFinset,
      steps, Keys.listed, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  simp only [Stairs.hits, hcount, beforeKey]

/-- Only the queried site and the site setting the threshold affect this coordinate. -/
theorem beforeKey_congr {i : Fin g.m} (ha : x a.1 = x' a.1) (hi : x i = x' i) :
    beforeKey C B x a i = beforeKey C B x' a i := by
  have he : (E C x).filter (fun c => c.1 = i ∧
      Keys.key C.D B.k (y C x) B.v c < Keys.key C.D B.k (y C x) B.v a) =
      (E C x').filter (fun c => c.1 = i ∧
      Keys.key C.D B.k (y C x') B.v c < Keys.key C.D B.k (y C x') B.v a) := by
    ext c
    rw [mem_filter, mem_filter]
    by_cases hc : c.1 = i
    · simp only [memE, Keys.key, y, hc, hi, ha]
    · simp [hc]
  simp only [beforeKey, he]

private theorem row_strict (r : Regular C) (hν : 0 < C.ν)
    (hmesh : (10 * (g.m : ℝ) + 1) * C.ν * (C.L * C.τ) < C.τ)
    (x : Fin g.m → α) (i : Fin g.m) {l n : ℕ}
    (hl : 0 < l) (hln : l < n) (hn : n ≤ C.L) :
    y C x (i, l) < y C x (i, n) ∧
      Keys.key C.D B.k (y C x) B.v (i, l) < Keys.key C.D B.k (y C x) B.v (i, n) := by
  have hsep := Band.roundedLog_separated hl hln hn r.ht hν hmesh
  have hy : y C x (i, l) < y C x (i, n) :=
    add_lt_add_right (sub_pos.mp (lt_of_le_of_lt (by positivity) hsep)) _
  exact ⟨hy, (Keys.before ..).mpr (Or.inr ⟨rfl, Or.inl (add_lt_add_left hy _)⟩)⟩

/-- At its own site a label sees exactly the levels from 2 up to its predecessor. -/
theorem beforeKey_self (ha : a ∈ E C x) (hν : 0 < C.ν)
    (hmesh : (10 * (g.m : ℝ) + 1) * C.ν * (C.L * C.τ) < C.τ) (r : Regular C) :
    beforeKey C B x a a.1 = (a.2 : ℝ) * C.τ - C.τ := by
  obtain ⟨i, n⟩ := a
  obtain ⟨⟨hD, hn, hL⟩, hy⟩ := (memE C x (i, n)).mp ha
  change C.D ≤ i.val at hD
  change 2 ≤ n at hn
  change n ≤ C.L at hL
  have he : (E C x).filter (fun c => c.1 = i ∧
      Keys.key C.D B.k (y C x) B.v c < Keys.key C.D B.k (y C x) B.v (i, n)) =
      Stairs.levels i (n - 2) := by
    ext ⟨j, l⟩
    rw [mem_filter, memE, Stairs.mem_levels]
    simp only
    constructor
    · rintro ⟨⟨⟨_, hl, hlL⟩, _⟩, rfl, hlt⟩
      refine ⟨rfl, hl, ?_⟩
      rcases lt_trichotomy l n with h | rfl | h
      · omega
      · exact (lt_irrefl _ hlt).elim
      · exact (hlt.asymm (row_strict B r hν hmesh x _ (by omega) h hlL).2).elim
    · rintro ⟨rfl, hl, hu⟩
      have hln : l < n := by omega
      obtain ⟨hyl, hkey⟩ := row_strict B r hν hmesh x _ (by omega) hln hL
      exact ⟨⟨⟨hD, hl, hln.le.trans hL⟩, hyl.le.trans hy⟩, rfl, hkey⟩
  simp only [beforeKey, he, start, ite_eq_right (not_lt.mpr hD), Stairs.levels, card_map,
    card_range, Nat.cast_sub hn, Nat.cast_ofNat]
  ring

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.before_eq_beforeKey
#print axioms Traffic.V2.Schedule.beforeKey_congr
#print axioms Traffic.V2.Schedule.beforeKey_self
