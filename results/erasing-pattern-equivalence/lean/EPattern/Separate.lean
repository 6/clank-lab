import EPattern.Rows
import EPattern.Honest
import EPattern.Selector

/-! The word separating `P` from `Q` for a halting machine. -/

namespace EPattern
open List

local macro "evs" "at" h:ident : tactic => `(tactic| simp only [ev_append, ev_l0, ev_l1, ev_tk,
  ev_vx, ev_vd, ev_vR, ev_vT, ev_vz, ev_vA, ev_vB, ev_vh, ev_vj, ev_nil, ev_map_vh, ev_map_vj,
  ev_flatMap, append_nil, nil_append, cons_append, append_assoc] at $h:ident)

/-- `x = 10`, `z = 01`, `d = D`, and every other variable is empty. -/
def wit (D : W) (v : V) : W :=
  if v = (0, 0, 0) then [1, 0] else if v = (14, 0, 0) then [0, 1] else
    if v = (0, 1, 0) then D else []

section
variable (D : W)
theorem wit_x : wit D (0, 0, 0) = [1, 0] := rfl
theorem wit_z : wit D (14, 0, 0) = [0, 1] := rfl
theorem wit_d : wit D (0, 1, 0) = D := rfl
theorem wit_zero (b : ℕ) (hb : 2 ≤ b) : wit D (0, b, 0) = [] := by
  simp only [wit, Prod.mk.injEq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem wit_sw (b c : ℕ) (hb : 1 ≤ b) : wit D (14, b, c) = [] := by
  simp only [wit, Prod.mk.injEq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem wit_pos (a b c : ℕ) (ha : 1 ≤ a) (ha' : a ≠ 14) : wit D (a, b, c) = [] := by
  simp only [wit, Prod.mk.injEq]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
end

theorem nil_flatMap {α : Type} (l : List α) : (l.flatMap fun _ => ([] : W)) = [] := by
  rw [flatMap_eq_nil_iff]; simp

theorem group_force {D : W} (hc : Switch.clean D) {τ : V → W} {i m : ℕ} {e : Row}
    (he : ev (wit D) e = []) (hx : τ (0, 0, 0) = [])
    (hg : [1] ++ Switch.four (τ (0, 1, 0)) ++ [0] <:+: [1, 1, 0] ++ Switch.four D ++ [0])
    (h : ∀ r ∈ group i m e, ev τ r = ev (wit D) r) : τ (0, 1, 0) = [] ∧ ev τ e = D := by
  have w : ∀ a, 4 ≤ a → a ≤ 12 → wit D (a, i, m) = [] :=
    fun a h1 h2 => wit_pos D a i m (by omega) (by omega)
  have h1 := h _ (by simp only [group]; exact mem_cons_self)
  have h2 := h _ (by simp only [group]; exact mem_cons_of_mem _ mem_cons_self)
  have h3 := h _ (by
    simp only [group]; exact mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))
  have h4 := h _ (by
    simp only [group]
    exact mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))
  have h5 := h _ (by
    simp only [group]
    exact mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _
      mem_cons_self))))
  evs at h1; evs at h2; evs at h3; evs at h4; evs at h5
  simp only [hx, he, wit_x, wit_d, w, Nat.reduceLeDiff, le_refl, nil_append] at h1 h2 h3 h4 h5
  refine Switch.group hc (u := τ (4, i, m)) (a := τ (5, i, m)) (w := τ (6, i, m))
    (y := τ (7, i, m)) hg ⟨τ (8, i, m), ?_⟩ ⟨τ (9, i, m), ?_⟩ ⟨τ (10, i, m), ?_⟩
    ⟨τ (11, i, m), ?_⟩ ⟨τ (12, i, m), ?_⟩
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5

theorem all_ones {u : W} (h : u ++ [1] = [1] ++ u) : u = rep 1 u.length :=
  eq_replicate_iff.mpr ⟨rfl, Switch.commute u h⟩

theorem separated {ts : List Test} (hlen : 0 < ts.length) {D : W} (hc : Switch.clean D)
    (hno : ∀ t ∈ ts, ¬ Matches t D) {τ : V → W} (hz : τ (14, 0, 0) = [])
    (h : ∀ r ∈ rows ts, ev τ r = ev (wit D) r) : False := by
  have hsw : ∀ r ∈ switchRows, ev τ r = ev (wit D) r :=
    fun r hr => h r (mem_append_left _ hr)
  have hse : ∀ r ∈ selectRows (ts.length + 1), ev τ r = ev (wit D) r :=
    fun r hr => h r (mem_append_right _ (mem_append_left _ hr))
  -- the switch is empty
  have hx : τ (0, 0, 0) = [] := by
    have h1 := hsw _ (by simp only [switchRows]; exact mem_cons_self)
    have h2 := hsw _ (by simp only [switchRows]; exact mem_cons_of_mem _ mem_cons_self)
    have h3 := hsw _ (by
      simp only [switchRows]; exact mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))
    evs at h1; evs at h2; evs at h3
    simp only [hz, wit_x, wit_z, wit_sw, Nat.reduceLeDiff, le_refl, nil_append] at h1 h2 h3
    refine Switch.trigger (a := τ (14, 1, 0)) (b := τ (14, 2, 0))
      ⟨τ (14, 3, 0), τ (14, 3, 1), ?_⟩ ⟨τ (14, 4, 0), τ (14, 4, 1), ?_⟩
      ⟨τ (14, 5, 0), τ (14, 5, 1), ?_⟩
    · simpa [Switch.four, Switch.left] using h1
    · simpa [Switch.four, Switch.right] using h2
    · simpa using h3
  have w1 : ∀ i c, wit D (1, i, c) = [] := fun i c => wit_pos D 1 i c le_rfl (by decide)
  have w13 : ∀ i c, wit D (13, i, c) = [] := fun i c => wit_pos D 13 i c (by decide) (by decide)
  -- the selected test
  let ch : ℕ → W × W := fun i => (τ (1, i, 0), τ (1, i, 1))
  have eH : Switch.H ((range (ts.length + 1)).map ch) =
      (range (ts.length + 1)).flatMap fun i => τ (1, i, 0) := by simp [Switch.H, flatMap_map, ch]
  have eJ : Switch.J ((range (ts.length + 1)).map ch) =
      (range (ts.length + 1)).flatMap fun i => τ (1, i, 1) := by simp [Switch.J, flatMap_map, ch]
  have eS : Switch.seq ((range (ts.length + 1)).map ch) =
      (range (ts.length + 1)).flatMap fun i => τ (1, i, 0) ++ τ (1, i, 1) := by
    simp [Switch.seq, flatMap_map, ch]
  have eS' : Switch.seq ((range (ts.length + 1)).map ch).reverse =
      (range (ts.length + 1)).reverse.flatMap fun i => τ (1, i, 0) ++ τ (1, i, 1) := by
    simp [Switch.seq, flatMap_map, ch, ← map_reverse]
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, (range (ts.length + 1)).map ch = a ++ ([1], [0]) :: b ∧
      Switch.empty a ∧ Switch.empty b := by
    have h1 := hse _ (by simp only [selectRows]; exact mem_cons_self)
    have h2 := hse _ (by simp only [selectRows]; exact mem_cons_of_mem _ mem_cons_self)
    have h3 := hse _ (by
      simp only [selectRows]; exact mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))
    have h4 := hse _ (by
      simp only [selectRows]
      exact mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))
    have h5 := hse _ (by
      simp only [selectRows]
      exact mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _
        mem_cons_self))))
    evs at h1; evs at h2; evs at h3; evs at h4; evs at h5
    simp only [hx, wit_x, wit_zero, w1, w13, nil_flatMap, Nat.reduceLeDiff, le_refl, nil_append,
      append_nil] at h1 h2 h3 h4 h5
    have hf : Switch.H ((range (ts.length + 1)).map ch) ++
        Switch.J ((range (ts.length + 1)).map ch) <:+: ([1, 0] : W) :=
      ⟨τ (13, 5, 0), τ (13, 5, 1), by rw [eH, eJ]; simpa using h3⟩
    obtain ⟨bH, bJ⟩ := Switch.bits (r := τ (0, 2, 0)) (t := τ (0, 3, 0))
      ⟨τ (13, 3, 1), by rw [eH]; simpa using h1⟩ ⟨τ (13, 4, 0), by rw [eJ]; simpa using h2⟩ hf
    exact Switch.same_test bH bJ ⟨τ (13, 6, 0), τ (13, 6, 1), by rw [eS]; simpa using h4⟩
      ⟨τ (13, 7, 0), τ (13, 7, 1), by rw [eS']; simpa using h5⟩
  have hn : a.length < ts.length + 1 := by
    have := congrArg length hab; simp at this; omega
  have hsel : ch a.length = ([1], [0]) := by
    have := congrArg (·[a.length]?) hab
    simpa [hn] using this
  have sH : τ (1, a.length, 0) = [1] := congrArg Prod.fst hsel
  have sJ : τ (1, a.length, 1) = [0] := congrArg Prod.snd hsel
  -- all groups spell the data
  have hg : [1] ++ Switch.four (τ (0, 1, 0)) ++ [0] <:+: [1, 1, 0] ++ Switch.four D ++ [0] := by
    have h6 := hse [tk 13 8 0, l1, vx, vd, vd, vd, vd, l0, tk 13 8 1] (by simp [selectRows])
    evs at h6
    simp only [hx, wit_x, wit_d, w13, nil_append] at h6
    exact ⟨τ (13, 8, 0), τ (13, 8, 1), by simpa [Switch.four] using h6⟩
  have hexpr : ∀ i t, ev (wit D) (expr i t) = [] := by
    intro i t
    rw [ev_expr]
    simp only [w1, wit_pos D 2 _ _ (by decide) (by decide), wit_pos D 3 _ _ (by decide) (by decide),
      ite_self, append_nil, nil_append]
    rw [flatMap_eq_nil_iff]; rintro (x | x) - <;> rfl
  cases hk : a.length with
  | zero =>
    -- the first test would make the data begin with `1`
    have h0 := h _ (mem_rows_test hlen (mem_append_left _ (by
      simp only [group]; exact mem_cons_self)))
    have hd : τ (0, 1, 0) = [] :=
      (group_force hc (hexpr _ _) hx hg (i := 1) (m := 0) fun r hr =>
        h r (mem_rows_test hlen (mem_append_left _ hr))).1
    have h7 := hse [vd, vx, vh 0, tk 13 9 0, l0, tk 13 9 1] (by simp [selectRows])
    rw [hk] at sH
    evs at h7
    simp only [hx, hd, sH, wit_x, wit_d, w1, w13, nil_append] at h7
    obtain ⟨u, rfl⟩ := hc.1
    simp at h7
  | succ i =>
    have hi : i < ts.length := by omega
    rw [hk] at sH sJ
    obtain ⟨-, hD⟩ := group_force hc (hexpr _ _) hx hg (i := i + 1) (m := 0) fun r hr =>
      h r (mem_rows_test hi (mem_append_left _ hr))
    have hmem : ts.getD i (true, true, []) ∈ ts := by simp [hi]
    refine hno _ hmem ?_
    generalize ht : ts.getD i (true, true, []) = t at hD
    have hones : ∀ k, Sum.inr k ∈ t.2.2 →
        τ (2, i + 1, k) = rep 1 (τ (2, i + 1, k)).length := by
      intro k hk
      have hp : ∀ r ∈ pairRows (i + 1) k, ev τ r = ev (wit D) r := by
        intro r hr
        refine h r (mem_rows_test hi (mem_append_right _ (mem_flatMap.mpr ⟨.inr k, ?_, hr⟩)))
        rw [ht]; exact hk
      have w2 : ∀ b c, wit D (2, b, c) = [] := fun b c => wit_pos D 2 b c (by decide) (by decide)
      have w3 : ∀ b c, wit D (3, b, c) = [] := fun b c => wit_pos D 3 b c (by decide) (by decide)
      obtain ⟨-, e1⟩ := group_force hc (by
        simp only [ev_tk, ev_vh, ev_nil, w1, w2, w3, append_nil]) hx hg
        fun r hr => hp r (mem_append_left _ hr)
      obtain ⟨-, e2⟩ := group_force hc (by
        simp only [ev_tk, ev_vh, ev_nil, w1, w2, w3, append_nil]) hx hg
        fun r hr => hp r (mem_append_right _ hr)
      simp only [ev_tk, ev_vh, ev_nil, append_nil, sH] at e1 e2
      have e := append_cancel_left (e1.trans e2.symm)
      simp only [← append_assoc] at e
      exact all_ones (append_cancel_right e)
    rw [ev_expr, sH, sJ] at hD
    refine ⟨fun k => (τ (2, i + 1, k)).length, if t.1 then τ (3, i + 1, 0) else [],
      if t.2.1 then τ (3, i + 1, 1) else [], ?_, ?_, ?_⟩
    · rw [← hD, append_assoc]
      congr 2
      unfold evB
      rw [flatMap_congr]
      rintro (c | k) hs
      · rcases fin2 c with rfl | rfl <;> simp
      · simp only [Sum.elim_inr]
        conv_lhs => rw [hones k hs]
        rfl
    · intro h; simp [h]
    · intro h; simp [h]

end EPattern
