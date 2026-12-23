import EPattern.Main

/-! The numbered statements of the paper, each as one theorem in the paper's form. -/

namespace EPattern.Paper
open List

local macro "evs" "at" h:ident : tactic => `(tactic| simp only [ev_append, ev_l0, ev_l1, ev_tk,
  ev_vx, ev_vd, ev_vR, ev_vT, ev_vz, ev_vA, ev_vB, ev_vh, ev_vj, ev_nil, ev_map_vh, ev_map_vj,
  ev_flatMap, append_nil, nil_append, cons_append, append_assoc] at $h:ident)

/-- `cs` is the list `c₀, c₁, …, c_r` of the configurations through which `M` halts from `c`. -/
def Run (M : Machine) (c : Config) (cs : List Config) : Prop :=
  cs.head? = some c ∧ cs.IsChain (fun a b => step M a = some b) ∧
    ∀ d, cs.getLast? = some d → step M d = none

/-- The halting history `D = 0^K 1 [c₀] [c₁] ⋯ [c_r] 0^(m+3) 11` of the paper. -/
def history (M : Machine) (cs : List Config) : W :=
  rep 0 (M.length + 4) ++ 1 :: (cs.flatMap (cfg M.length) ++ (rep 0 (M.length + 3) ++ [1, 1]))

theorem Run.hist {M : Machine} {c : Config} {cs : List Config} (h : Run M c cs) :
    Hist M c (cs.flatMap (cfg M.length) ++ (rep 0 (M.length + 3) ++ [1, 1])) := by
  obtain ⟨h1, h2, h3⟩ := h
  induction cs generalizing c with
  | nil => simp at h1
  | cons a cs ih =>
    obtain rfl : a = c := by simpa using h1
    cases cs with
    | nil => simpa [rep] using Hist.stop (h3 a rfl)
    | cons b cs =>
      rw [isChain_cons_cons] at h2
      rw [flatMap_cons, append_assoc]
      exact .more h2.1 (ih rfl h2.2 fun d hd => h3 d (by simpa using hd))

theorem Hist.run {M : Machine} {c : Config} {l : W} (h : Hist M c l) : ∃ cs, Run M c cs := by
  induction h with
  | @stop c h => exact ⟨[c], rfl, by simp, by simp [h]⟩
  | @more c d l h _ ih =>
    obtain ⟨cs, h1, h2, h3⟩ := ih
    cases cs with
    | nil => simp at h1
    | cons a cs =>
      obtain rfl : a = d := by simpa using h1
      exact ⟨c :: a :: cs, rfl, isChain_cons_cons.mpr ⟨h, h2⟩,
        fun e he => h3 e (by simpa using he)⟩

/-- The word `w` has no border: no nonempty proper prefix is also a suffix. -/
def Unbordered (w : W) : Prop := ∀ v, v ≠ [] → v ≠ w → v <+: w → ¬ v <:+ w

/-- Lemma 3. -/
theorem border {M : Machine} {c : Config} {cs : List Config} (h : Run M c cs) :
    (∃ u, history M cs = 0 :: u) ∧ (∃ u, history M cs = u ++ [1, 1]) ∧
    Unbordered (history M cs) ∧
    rep 0 (M.length + 4) <:+: history M cs ∧
    ∀ n, rep 0 n <:+: history M cs → n ≤ M.length + 4 :=
  ⟨(data_clean h.hist).1, (data_clean h.hist).2.1,
    fun v h0 h1 hp hs => ((data_clean h.hist).2.2 v hp hs).elim h0 h1,
    ⟨[], _, by simp only [history, nil_append]; rfl⟩, data_zle h.hist⟩

/-- Lemma 5. The tests are computable, the first is `Y0`, each has a context variable, and
(a) and (b) hold. -/
theorem errors :
    Primrec (fun i : Machine × Config => tests i.1 i.2) ∧ ∀ (M : Machine) (c : Config),
      (tests M c).head? = some (true, false, [zero]) ∧
      (∀ t ∈ tests M c, t.1 = true ∨ t.2.1 = true) ∧
      (¬ Halts M c → ∀ D : W, (∃ u, D = 0 :: u) → (∃ u, D = u ++ [1]) →
        ∃ t ∈ tests M c, Matches t D) ∧
      (Halts M c → (∃ cs, Run M c cs) ∧
        ∀ cs, Run M c cs → ∀ t ∈ tests M c, ¬ Matches t (history M cs)) :=
  ⟨p_tests, fun M c => ⟨rfl, tests_free M c, fun h _ h0 h1 => detect h ⟨h0, h1⟩,
    fun h => ⟨h.hist.elim fun _ hl => Hist.run hl, fun _ hr => honest hr.hist⟩⟩⟩

/-- Proposition 6, with the two cases of its proof. -/
theorem cover (i : Machine × Config) (h : ¬ Halts i.1 i.2) :
    language (P i) ⊆ language (Q i) ∧ ∀ σ : V → W, ∃ θ : V → W,
      ev θ ((bigP i).filter fun t => t ≠ vz) = ev σ (bigP i) ∧
      (¬ (0 ∈ σ (0, 0, 0) ∧ 1 ∈ σ (0, 0, 0)) → ∀ v : V, v.1 ≠ 14 → θ v = σ v) ∧
      (0 ∈ σ (0, 0, 0) ∧ 1 ∈ σ (0, 0, 0) → θ (0, 0, 0) = []) := by
  refine ⟨EPattern.cover i h, fun σ => ?_⟩
  obtain ⟨τ, hz, h1, h2, hτ⟩ := rows_cover (ts := tests i.1 i.2) rfl (by simp [tests])
    (tests_free _ _) (fun D hD => detect h hD) σ
  refine ⟨τ, ?_, h1, h2⟩
  rw [ev_delete hz, bigP_eq, ev_join, ev_join, map_congr_left hτ]

/-- Proposition 7: some word of `L(P)` is not in `L(Q)`. -/
theorem separate (i : Machine × Config) (h : Halts i.1 i.2) :
    ∃ w, w ∈ language (P i) ∧ w ∉ language (Q i) :=
  EPattern.separate i h

section
variable {M : Machine} {c : Config} {cs : List Config} {θ : V → W}

/-- `θ` with `z` erased. -/
def er (θ : V → W) (v : V) : W := if v = (14, 0, 0) then [] else θ v

theorem ev_er (r : Row) : ev (er θ) r = ev θ (r.filter fun t => t ≠ vz) := by
  rw [← ev_delete (τ := er θ) (by simp [er])]
  refine ev_congr fun v hv => ite_eq_right ?_
  rintro rfl
  simp [vz, tk] at hv

theorem align_wit (h : Run M c cs) (hθ : ev θ ((bigP (M, c)).filter fun t => t ≠ vz) =
      ev (wit (history M cs)) (bigP (M, c))) :
    ∀ r ∈ rows (tests M c),
      ev θ (r.filter fun t => t ≠ vz) = ev (wit (history M cs)) r := by
  rw [← ev_er, bigP_eq, ev_join, ev_join] at hθ
  have hrows := EPattern.align _ _ ?_ (by simp) hθ.symm
  · intro r hr
    rw [← ev_er]
    exact (map_inj_left.mp hrows r hr).symm
  · intro p hp hrep
    obtain ⟨r, hr, rfl⟩ := mem_map.mp hp
    have h1 := zle_ev (data_zle h.hist) r _ hrep
    have h2 : r.length ≤ (rows (tests M c)).flatten.length :=
      (sublist_flatten_of_mem hr).length_le
    have h3 := Nat.mul_le_mul_left (M.length + 4) h2
    simp only [bound] at h1
    omega

theorem switch_wit (h : Run M c cs) (hθ : ev θ ((bigP (M, c)).filter fun t => t ≠ vz) =
      ev (wit (history M cs)) (bigP (M, c))) : θ (0, 0, 0) = [] := by
  have hr := align_wit h hθ
  have hz : er θ (14, 0, 0) = [] := by simp [er]
  suffices er θ (0, 0, 0) = [] by simpa [er] using this
  have hsw : ∀ r ∈ switchRows, ev (er θ) r = ev (wit (history M cs)) r :=
    fun r h => (ev_er r).trans (hr r (mem_append_left _ h))
  have h1 := hsw _ (by simp only [switchRows]; exact mem_cons_self)
  have h2 := hsw _ (by simp only [switchRows]; exact mem_cons_of_mem _ mem_cons_self)
  have h3 := hsw _ (by
    simp only [switchRows]; exact mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))
  evs at h1; evs at h2; evs at h3
  simp only [hz, wit_x, wit_z, wit_sw, Nat.reduceLeDiff, le_refl, nil_append] at h1 h2 h3
  refine Switch.trigger (a := er θ (14, 1, 0)) (b := er θ (14, 2, 0))
    ⟨er θ (14, 3, 0), er θ (14, 3, 1), ?_⟩ ⟨er θ (14, 4, 0), er θ (14, 4, 1), ?_⟩
    ⟨er θ (14, 5, 0), er θ (14, 5, 1), ?_⟩
  · simpa [Switch.four, Switch.left] using h1
  · simpa [Switch.four, Switch.right] using h2
  · simpa using h3

theorem select_wit (h : Run M c cs) (hθ : ev θ ((bigP (M, c)).filter fun t => t ≠ vz) =
      ev (wit (history M cs)) (bigP (M, c))) :
    ∃ i ≤ (tests M c).length, θ (1, i, 0) = [1] ∧ θ (1, i, 1) = [0] ∧
      ∀ k ≤ (tests M c).length, k ≠ i → θ (1, k, 0) = [] ∧ θ (1, k, 1) = [] := by
  have hr := align_wit h hθ
  have hx : er θ (0, 0, 0) = [] := by simpa [er] using switch_wit h hθ
  suffices ∃ i ≤ (tests M c).length, er θ (1, i, 0) = [1] ∧ er θ (1, i, 1) = [0] ∧
      ∀ k ≤ (tests M c).length, k ≠ i → er θ (1, k, 0) = [] ∧ er θ (1, k, 1) = [] by
    simpa [er] using this
  have hse : ∀ r ∈ selectRows ((tests M c).length + 1), ev (er θ) r =
      ev (wit (history M cs)) r :=
    fun r h => (ev_er r).trans (hr r (mem_append_right _ (mem_append_left _ h)))
  generalize er θ = τ at hx hse ⊢
  generalize (tests M c).length = n at hse ⊢
  generalize history M cs = D at hse
  have w1 : ∀ i c, wit D (1, i, c) = [] := fun i c => wit_pos D 1 i c le_rfl (by decide)
  have w13 : ∀ i c, wit D (13, i, c) = [] := fun i c => wit_pos D 13 i c (by decide) (by decide)
  let ch : ℕ → W × W := fun i => (τ (1, i, 0), τ (1, i, 1))
  have eH : Switch.H ((range (n + 1)).map ch) =
      (range (n + 1)).flatMap fun i => τ (1, i, 0) := by simp [Switch.H, flatMap_map, ch]
  have eJ : Switch.J ((range (n + 1)).map ch) =
      (range (n + 1)).flatMap fun i => τ (1, i, 1) := by simp [Switch.J, flatMap_map, ch]
  have eS : Switch.seq ((range (n + 1)).map ch) =
      (range (n + 1)).flatMap fun i => τ (1, i, 0) ++ τ (1, i, 1) := by
    simp [Switch.seq, flatMap_map, ch]
  have eS' : Switch.seq ((range (n + 1)).map ch).reverse =
      (range (n + 1)).reverse.flatMap fun i => τ (1, i, 0) ++ τ (1, i, 1) := by
    simp [Switch.seq, flatMap_map, ch, ← map_reverse]
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, (range (n + 1)).map ch = a ++ ([1], [0]) :: b ∧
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
    have hf : Switch.H ((range (n + 1)).map ch) ++
        Switch.J ((range (n + 1)).map ch) <:+: ([1, 0] : W) :=
      ⟨τ (13, 5, 0), τ (13, 5, 1), by rw [eH, eJ]; simpa using h3⟩
    obtain ⟨bH, bJ⟩ := Switch.bits (r := τ (0, 2, 0)) (t := τ (0, 3, 0))
      ⟨τ (13, 3, 1), by rw [eH]; simpa using h1⟩ ⟨τ (13, 4, 0), by rw [eJ]; simpa using h2⟩ hf
    exact Switch.same_test bH bJ ⟨τ (13, 6, 0), τ (13, 6, 1), by rw [eS]; simpa using h4⟩
      ⟨τ (13, 7, 0), τ (13, 7, 1), by rw [eS']; simpa using h5⟩
  have hn : a.length < n + 1 := by
    have := congrArg length hab; simp at this; omega
  have get : ∀ k < n + 1, (a ++ ([1], [0]) :: b)[k]? = some (ch k) := by
    intro k hk; rw [← hab]; simp [hk]
  have hsel : ch a.length = ([1], [0]) := by simpa using (get _ hn).symm
  refine ⟨a.length, by omega, congrArg Prod.fst hsel, congrArg Prod.snd hsel, fun k hk hne => ?_⟩
  have hk' := get k (by omega)
  have : ch k = ([], []) := by
    rcases Nat.lt_or_gt_of_ne hne with g | g
    · rw [getElem?_append_left g] at hk'
      exact ha _ (mem_of_getElem? hk')
    · rw [getElem?_append_right g.le, show k - a.length = (k - a.length - 1) + 1 by omega,
        getElem?_cons_succ] at hk'
      exact hb _ (mem_of_getElem? hk')
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The set `E`: the words whose groups are used. -/
def exprs (ts : List Test) : List Row :=
  let us := ts
  (range us.length).flatMap fun i =>
    expr (i + 1) (us.getD i (true, true, [])) ::
      (us.getD i (true, true, [])).2.2.flatMap (Sum.elim (fun _ => []) fun k =>
        [[tk 3 (i + 1) (2 * k + 2), tk 2 (i + 1) k, vh (i + 1), tk 3 (i + 1) (2 * k + 3)],
         [tk 3 (i + 1) (2 * k + 2), vh (i + 1), tk 2 (i + 1) k, tk 3 (i + 1) (2 * k + 3)]])

theorem exprs_group {ts : List Test} {e : Row} (he : e ∈ exprs ts) (D : W) :
    ev (wit D) e = [] ∧ (∀ v ∈ e, v ≠ vz) ∧ ∃ i m, ∀ r ∈ group i m e, r ∈ rows ts := by
  have w1 : ∀ b c, wit D (1, b, c) = [] := fun b c => wit_pos D 1 b c le_rfl (by decide)
  have w2 : ∀ b c, wit D (2, b, c) = [] := fun b c => wit_pos D 2 b c (by decide) (by decide)
  have w3 : ∀ b c, wit D (3, b, c) = [] := fun b c => wit_pos D 3 b c (by decide) (by decide)
  simp only [exprs, mem_flatMap, mem_range, mem_cons] at he
  obtain ⟨i, hi, rfl | ⟨s, hs, he⟩⟩ := he
  · refine ⟨?_, ?_, i + 1, 0, fun r hr => mem_rows_test hi (mem_append_left _ hr)⟩
    · rw [ev_expr]
      simp only [w1, w3, ite_self, append_nil, nil_append]
      rw [flatMap_eq_nil_iff]; rintro (x | x) - <;> simp [w2]
    · generalize ts.getD i (true, true, []) = t
      intro v hv
      simp only [expr, mem_append, mem_flatMap] at hv
      rcases hv with hv | ⟨s, -, hv⟩ | hv
      · split at hv <;> simp [tk] at hv; subst hv; simp [vz, tk]
      · rcases s with c | k
        · by_cases h : c = 1 <;> simp [expand, h, vh, vj, tk] at hv <;> subst hv <;> simp [vz, tk]
        · simp [expand, vh, tk] at hv; rcases hv with rfl | rfl <;> simp [vz, tk]
      · split at hv <;> simp [tk] at hv; subst hv; simp [vz, tk]
  · rcases s with x | k
    · simp at he
    · have mem : ∀ r ∈ pairRows (i + 1) k, r ∈ rows ts := fun r hr =>
        mem_rows_test hi (mem_append_right _ (mem_flatMap.mpr ⟨.inr k, hs, hr⟩))
      simp only [Sum.elim_inr, mem_cons, not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by simp only [ev_tk, ev_vh, ev_nil, w1, w2, w3, append_nil],
          by simp [vz, tk, vh], i + 1, 2 * k + 1, fun r hr => mem r (mem_append_left _ hr)⟩
      · exact ⟨by simp only [ev_tk, ev_vh, ev_nil, w1, w2, w3, append_nil],
          by simp [vz, tk, vh], i + 1, 2 * k + 2, fun r hr => mem r (mem_append_right _ hr)⟩

theorem copy_wit (h : Run M c cs) (hθ : ev θ ((bigP (M, c)).filter fun t => t ≠ vz) =
      ev (wit (history M cs)) (bigP (M, c))) :
    θ (0, 1, 0) = [] ∧ ∀ e ∈ exprs (tests M c), ev θ e = history M cs := by
  have hr : ∀ r ∈ rows (tests M c), ev (er θ) r = ev (wit (history M cs)) r :=
    fun r hr => (ev_er r).trans (align_wit h hθ r hr)
  have hx : er θ (0, 0, 0) = [] := by simpa [er] using switch_wit h hθ
  have hg : [1] ++ Switch.four (er θ (0, 1, 0)) ++ [0] <:+:
      [1, 1, 0] ++ Switch.four (history M cs) ++ [0] := by
    have h6 := hr [tk 13 8 0, l1, vx, vd, vd, vd, vd, l0, tk 13 8 1]
      (mem_append_right _ (mem_append_left _ (by simp [selectRows])))
    evs at h6
    simp only [hx, wit_x, wit_d, wit_pos _ 13 _ _ (by decide) (by decide), nil_append] at h6
    exact ⟨er θ (13, 8, 0), er θ (13, 8, 1), by simpa [Switch.four] using h6⟩
  have key : ∀ e ∈ exprs (tests M c), er θ (0, 1, 0) = [] ∧ ev (er θ) e = history M cs := by
    intro e he
    obtain ⟨h0, -, i, m, hm⟩ := exprs_group he (history M cs)
    exact group_force (data_clean h.hist) h0 hx hg fun r h => hr r (hm r h)
  refine ⟨?_, fun e he => ?_⟩
  · have := (key (expr 1 ((tests M c).getD 0 (true, true, []))) (by
      simp only [exprs, mem_flatMap, mem_range]
      exact ⟨0, by simp [tests], mem_cons_self⟩)).1
    simpa [er] using this
  · rw [← (key e he).2, ev_er, filter_eq_self.mpr]
    exact fun v hv => by simpa using (exprs_group he []).2.1 v hv

end

/-- `σ` is the substitution of Section 5: `x ↦ 10`, `z ↦ 01`, `d ↦ D`, and it erases all other
variables. -/
def Sends (σ : V → W) (D : W) : Prop :=
  σ (0, 0, 0) = [1, 0] ∧ σ (14, 0, 0) = [0, 1] ∧ σ (0, 1, 0) = D ∧
    ∀ v, v ≠ (0, 0, 0) → v ≠ (14, 0, 0) → v ≠ (0, 1, 0) → σ v = []

theorem sends_wit (D : W) : Sends (wit D) D :=
  ⟨rfl, rfl, rfl, fun v h1 h2 h3 => by simp [wit, h1, h2, h3]⟩

/-- Lemma 8. If `θ(Q) = σ(P)`, then `θ` maps each row of `Q` to the image under `σ` of the
corresponding row of `P`. -/
theorem align {M : Machine} {c : Config} {cs : List Config} (h : Run M c cs) :
    ∃ σ : V → W, Sends σ (history M cs) ∧ ∀ θ : V → W,
      ev θ ((bigP (M, c)).filter fun t => t ≠ vz) = ev σ (bigP (M, c)) →
      ∀ r ∈ rows (tests M c), ev θ (r.filter fun t => t ≠ vz) = ev σ r :=
  ⟨_, sends_wit _, fun _ hθ => align_wit h hθ⟩

/-- Lemma 9. If `θ(Q) = σ(P)`, then `θ` erases `x`. -/
theorem switch {M : Machine} {c : Config} {cs : List Config} (h : Run M c cs) :
    ∃ σ : V → W, Sends σ (history M cs) ∧ ∀ θ : V → W,
      ev θ ((bigP (M, c)).filter fun t => t ≠ vz) = ev σ (bigP (M, c)) → θ (0, 0, 0) = [] :=
  ⟨_, sends_wit _, fun _ hθ => switch_wit h hθ⟩

/-- Lemma 10. If `θ(Q) = σ(P)`, then `θ(h_i) = 1` and `θ(j_i) = 0` for one index `i`, and `θ`
erases all other `h_k` and `j_k`. -/
theorem select {M : Machine} {c : Config} {cs : List Config} (h : Run M c cs) :
    ∃ σ : V → W, Sends σ (history M cs) ∧ ∀ θ : V → W,
      ev θ ((bigP (M, c)).filter fun t => t ≠ vz) = ev σ (bigP (M, c)) →
      ∃ i ≤ (tests M c).length, θ (1, i, 0) = [1] ∧ θ (1, i, 1) = [0] ∧
        ∀ k ≤ (tests M c).length, k ≠ i → θ (1, k, 0) = [] ∧ θ (1, k, 1) = [] :=
  ⟨_, sends_wit _, fun _ hθ => select_wit h hθ⟩

/-- Lemma 11. If `θ(Q) = σ(P)`, then `θ` erases `d` and maps every word of `E` to `D`. -/
theorem copy {M : Machine} {c : Config} {cs : List Config} (h : Run M c cs) :
    ∃ σ : V → W, Sends σ (history M cs) ∧ ∀ θ : V → W,
      ev θ ((bigP (M, c)).filter fun t => t ≠ vz) = ev σ (bigP (M, c)) →
      θ (0, 1, 0) = [] ∧ ∀ e ∈ exprs (tests M c), ev θ e = history M cs :=
  ⟨_, sends_wit _, fun _ hθ => copy_wit h hθ⟩

/-- The variable that is deleted. -/
def z : ℕ := Encodable.encode ((14, 0, 0) : V)

theorem map_eq_z (t : Fin 2 ⊕ V) :
    (Sum.map id Encodable.encode t : Fin 2 ⊕ ℕ) = .inr z ↔ t = vz := by
  rcases t with a | v
  · simp [vz, tk]
  · simp only [Sum.map_inr, z, vz, tk, Sum.inr.injEq]
    exact Encodable.encode_injective.eq_iff

theorem Q_eq (i : Machine × Config) : Q i = (P i).filter fun t => t ≠ .inr z := by
  rw [Q, P, name, name, filter_map]
  congr 1
  refine filter_congr fun t _ => ?_
  simp only [Function.comp_apply, ne_eq, map_eq_z]

theorem three (i : Machine × Config) : (P i).countP (fun t => t = .inr z) = 3 := by
  have h0 : ∀ ts, (restRows ts).flatten.countP (fun t => t = vz) = 0 := fun ts => by
    rw [countP_eq_zero]
    intro v hv
    obtain ⟨r, hr, hv⟩ := mem_flatten.mp hv
    simp only [decide_eq_true_eq]
    rintro rfl
    exact no14 r hr (14, 0, 0) hv rfl
  have hj : ∀ L rs, (join L rs).countP (fun t => t = vz) =
      rs.flatten.countP (fun t => t = vz) := by
    intro L rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have hs : ((sep L).map Sum.inl : Row).countP (fun t => t = vz) = 0 := by
        rw [countP_eq_zero]; simp [vz, tk]
      simp only [join, flatMap_cons, flatten_cons, countP_append] at ih ⊢
      omega
  rw [P, name, countP_map]
  simp only [Function.comp_def, map_eq_z]
  rw [bigP_eq, hj, rows, flatten_append, countP_append, h0]
  decide

/-- Theorem 1. -/
theorem main : ∃ P Q : Machine × Config → Pattern (Fin 2), Primrec P ∧ Primrec Q ∧
    ∃ z : ℕ, ∀ (M : Machine) (c : Config), P (M, c) ≠ [] ∧ Q (M, c) ≠ [] ∧
      (language (P (M, c)) = language (Q (M, c)) ↔ ¬ Halts M c) ∧
      (P (M, c)).countP (fun t => t = .inr z) = 3 ∧ Q (M, c) = (P (M, c)).filter fun t => t ≠ .inr z :=
  ⟨P, Q, P_primrec, Q_primrec, z, fun M c => ⟨P_ne_nil _, Q_ne_nil _, language_eq_iff (M, c),
    three _, Q_eq _⟩⟩

/-- Corollary 2, with the consequence for normal forms: a computable function into any type of
encodable data cannot take equal values exactly on patterns with equal languages. The hypothesis is
Theorem A, which is Theorem 6 of Dudenhefner (FSCD 2022): halting of two-counter machines from a
given configuration is undecidable. -/
theorem corollary
    (halting : ¬ ComputablePred fun i : Machine × Config =>
      (StateTransition.eval (step i.1) i.2).Dom) :
    (¬ ∃ f : Pattern (Fin 2) × Pattern (Fin 2) → Bool, Computable f ∧
      ∀ p q, p ≠ [] → q ≠ [] → (f (p, q) = true ↔ language p = language q)) ∧
    (¬ ∃ f : ℕ × List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ) → Bool, Computable f ∧
      ∀ k, 2 ≤ k → ∀ p q : Pattern (Fin k), p ≠ [] → q ≠ [] →
        (f (k, code p, code q) = true ↔ language p = language q)) ∧
    ∀ (β : Type) [Primcodable β], ¬ ∃ N : Pattern (Fin 2) → β, Computable N ∧
      ∀ p q, p ≠ [] → q ≠ [] → (N p = N q ↔ language p = language q) := by
  refine ⟨binary_equivalence_undecidable halting, uniform_equivalence_undecidable halting, ?_⟩
  rintro β _ ⟨N, hN, h⟩
  classical
  refine binary_equivalence_undecidable halting ⟨fun x => decide (N x.1 = N x.2), ?_, fun p q hp hq => ?_⟩
  · exact (Primrec.eq (α := β)).decide.to_comp.comp (hN.comp .fst) (hN.comp .snd)
  · simpa using h p q hp hq

/-! ### Similar patterns -/

/-- The letters of `p` in order, with one mark `none` for each maximal run of variables. -/
def shape (p : Pattern (Fin 2)) : List (Option (Fin 2)) :=
  (p.map Sum.getLeft?).destutter fun a b => ¬ (a = none ∧ b = none)

theorem shape_drop (X Y : Pattern (Fin 2)) (a b : ℕ) :
    shape (X ++ .inr a :: .inr b :: Y) = shape (X ++ .inr a :: Y) := by
  have key : ∀ (l r : List (Option (Fin 2))) (c : Option (Fin 2)),
      (l ++ none :: none :: r).destutter' (fun a b => ¬ (a = none ∧ b = none)) c =
      (l ++ none :: r).destutter' (fun a b => ¬ (a = none ∧ b = none)) c := by
    intro l r
    induction l with
    | nil => intro c; by_cases h : c = none <;> simp [destutter', h]
    | cons d l ih =>
      intro c
      simp only [cons_append, destutter']
      split <;> rw [ih]
  cases X with
  | nil => simp [shape, destutter, destutter']
  | cons x X => simpa [shape, destutter] using key _ _ _

/-- The three rows of the switch at the beginning of `P` and `Q`. -/
theorem front (i : Machine × Config) : ∃ (S R : Pattern (Fin 2)) (s t u v w y A B x : ℕ),
    (∃ S' : W, S = S'.map .inl) ∧ (∃ S', S = .inl 1 :: S') ∧
    z ≠ A ∧ z ≠ B ∧ z ≠ x ∧ z ≠ s ∧ z ≠ t ∧ z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ y ∧
    P i = S ++ .inr s :: .inl 0 :: .inr A :: .inr z :: .inr x :: .inr x :: .inr x :: .inr x ::
      .inl 1 :: .inr t :: (S ++ .inr u :: .inl 0 :: .inr x :: .inr x :: .inr x :: .inr x ::
      .inr z :: .inr B :: .inl 1 :: .inr v :: (S ++ .inr w :: .inr A :: .inr z :: .inr B ::
      .inr y :: (S ++ R))) ∧
    Q i = S ++ .inr s :: .inl 0 :: .inr A :: .inr x :: .inr x :: .inr x :: .inr x ::
      .inl 1 :: .inr t :: (S ++ .inr u :: .inl 0 :: .inr x :: .inr x :: .inr x :: .inr x ::
      .inr B :: .inl 1 :: .inr v :: (S ++ .inr w :: .inr A :: .inr B ::
      .inr y :: (S ++ R))) := by
  have e : ∀ a b : V, a ≠ b → (Encodable.encode a : ℕ) ≠ Encodable.encode b :=
    fun a b h h' => h (Encodable.encode_injective h')
  let L := bound i.1.length (rows (tests i.1 i.2))
  obtain ⟨r0, rs, h0⟩ : ∃ r0 rs, restRows (tests i.1 i.2) = r0 :: rs := ⟨_, _, rfl⟩
  have hz : (r0 ++ join L rs).filter (fun t => t ≠ vz) = r0 ++ join L rs := by
    refine filter_eq_self.mpr fun v hv => ?_
    simp only [decide_eq_true_eq]
    rintro rfl
    simp only [join, mem_flatMap, mem_append] at hv
    rcases hv with hv | ⟨r, hr, hv | hv⟩
    · exact no14 r0 (h0 ▸ mem_cons_self) (14, 0, 0) hv rfl
    · simp [vz, tk] at hv
    · exact no14 r (h0 ▸ mem_cons_of_mem _ hr) (14, 0, 0) hv rfl
  have hs : ((sep L).map Sum.inl : Row).filter (fun t => t ≠ vz) = (sep L).map Sum.inl :=
    filter_eq_self.mpr fun v hv => by
      simp only [decide_eq_true_eq]; rintro rfl; simp [vz, tk] at hv
  have hb : bigP i = join L switchRows ++ ((sep L).map Sum.inl ++ (r0 ++ join L rs)) := by
    change join L (switchRows ++ restRows _) = _
    rw [h0]; simp only [join, flatMap_append, flatMap_cons, append_assoc]
  clear h0
  generalize r0 ++ join L rs = T at hz hb
  refine ⟨(sep L).map Sum.inl, name T, Encodable.encode ((14, 3, 0) : V),
    Encodable.encode ((14, 3, 1) : V), Encodable.encode ((14, 4, 0) : V),
    Encodable.encode ((14, 4, 1) : V), Encodable.encode ((14, 5, 0) : V),
    Encodable.encode ((14, 5, 1) : V), Encodable.encode ((14, 1, 0) : V),
    Encodable.encode ((14, 2, 0) : V), Encodable.encode ((0, 0, 0) : V),
    ⟨_, rfl⟩, ⟨_, rfl⟩, e _ _ (by decide), e _ _ (by decide), e _ _ (by decide),
    e _ _ (by decide), e _ _ (by decide), e _ _ (by decide), e _ _ (by decide),
    e _ _ (by decide), e _ _ (by decide), ?_, ?_⟩
  · rw [P, hb]
    simp [name, join, switchRows, tk, l0, l1, vA, vB, vz, vx, z, Function.comp_def]
  · rw [Q, hb]
    simp only [join, switchRows, flatMap_cons, flatMap_nil, filter_append, hs, hz, append_nil]
    simp [name, tk, l0, l1, vA, vB, vz, vx, Function.comp_def]

/-- Proposition 12 (a). `P` and `Q` have the same blocks of letters in the same order, with
variables at the same places between them. -/
theorem similar_shape (i : Machine × Config) : shape (P i) = shape (Q i) := by
  obtain ⟨S, R, s, t, u, v, w, y, A, B, x, -, -, -, -, -, -, -, -, -, -, -, hP, hQ⟩ := front i
  rw [hP, hQ]
  have h1 := shape_drop (S ++ [.inr s, .inl 0]) (.inr x :: .inr x :: .inr x :: .inr x ::
      .inl 1 :: .inr t :: (S ++ .inr u :: .inl 0 :: .inr x :: .inr x :: .inr x :: .inr x ::
      .inr z :: .inr B :: .inl 1 :: .inr v :: (S ++ .inr w :: .inr A :: .inr z :: .inr B ::
      .inr y :: (S ++ R)))) A z
  have h2 := shape_drop (S ++ [.inr s, .inl 0, .inr A, .inr x, .inr x, .inr x, .inr x,
      .inl 1, .inr t] ++ S ++ [.inr u, .inl 0, .inr x, .inr x, .inr x])
      (.inr B :: .inl 1 :: .inr v :: (S ++ .inr w :: .inr A :: .inr z :: .inr B ::
      .inr y :: (S ++ R))) x z
  have h3 := shape_drop (S ++ [.inr s, .inl 0, .inr A, .inr x, .inr x, .inr x, .inr x,
      .inl 1, .inr t] ++ S ++ [.inr u, .inl 0, .inr x, .inr x, .inr x, .inr x, .inr B, .inl 1,
      .inr v] ++ S ++ [.inr w]) (.inr B :: .inr y :: (S ++ R)) A z
  simp only [append_assoc, cons_append, nil_append] at h1 h2 h3
  exact h1.trans (h2.trans h3)

/-- Replace each variable of a pattern by a word of variables and keep the letters. -/
def rename (h : ℕ → List ℕ) (p : Pattern (Fin 2)) : Pattern (Fin 2) :=
  p.flatMap (Sum.elim (fun a => [.inl a]) fun v => (h v).map .inr)

theorem cut {vs ws : List ℕ} {a b : Fin 2} {R R' : Pattern (Fin 2)}
    (h : vs.map .inr ++ .inl a :: R = ws.map .inr ++ .inl b :: R') : vs = ws ∧ R = R' := by
  induction vs generalizing ws with
  | nil => cases ws with
    | nil => exact ⟨rfl, (cons.inj h).2⟩
    | cons w ws => simp at h
  | cons v vs ih => cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [map_cons, cons_append, cons.injEq, Sum.inr.injEq] at h
      exact ⟨by rw [h.1, (ih h.2).1], (ih h.2).2⟩

/-- Proposition 12 (b). No morphism that keeps the letters and maps variables to words of
variables takes `Q` to `P`: the set of such maps is empty. -/
theorem similar_map (i : Machine × Config) :
    {h : ℕ → List ℕ | rename h (Q i) = P i} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun h (e : rename h (Q i) = P i) => ?_
  obtain ⟨S, R, s, t, u, v, w, y, A, B, x, ⟨S1, hS1⟩, ⟨S2, hS2⟩, nA, nB, nx, ns, nt, nu, nv, nw,
    ny, hP, hQ⟩ := front i
  have hS : ∀ r, rename h (S ++ r) = S ++ rename h r := by
    intro r; subst hS1; clear * -
    induction S1 with
    | nil => rfl
    | cons a S1 ih => exact congrArg (Sum.inl a :: ·) ih
  have hl : ∀ a r, rename h (.inl a :: r) = .inl a :: rename h r := fun a r => rfl
  have hv : ∀ a r, rename h (.inr a :: r) = (h a).map .inr ++ rename h r := fun a r => rfl
  rw [hP, hQ] at e
  simp only [hS, hl, hv] at e
  have e := append_cancel_left e
  obtain ⟨-, e⟩ := cut (ws := [s]) e
  obtain ⟨h1, e⟩ := cut (vs := h A ++ (h x ++ (h x ++ (h x ++ h x)))) (ws := [A, z, x, x, x, x])
    (by simpa only [map_append, map_cons, map_nil, append_assoc, cons_append, nil_append] using e)
  rw [hS2] at e
  obtain ⟨-, e⟩ := cut (ws := [t]) e
  have e := append_cancel_left e
  obtain ⟨-, e⟩ := cut (ws := [u]) e
  obtain ⟨h2, e⟩ := cut (vs := h x ++ (h x ++ (h x ++ (h x ++ h B)))) (ws := [x, x, x, x, z, B])
    (by simpa only [map_append, map_cons, map_nil, append_assoc, cons_append, nil_append] using e)
  obtain ⟨-, e⟩ := cut (ws := [v]) e
  have e := append_cancel_left e
  obtain ⟨h3, -⟩ := cut (vs := h w ++ (h A ++ (h B ++ h y))) (ws := [w, A, z, B, y])
    (by simpa only [map_append, map_cons, map_nil, append_assoc, cons_append, nil_append] using e)
  have c1 := congrArg (count z) h1
  have c2 := congrArg (count z) h2
  have c3 := congrArg (count z) h3
  simp only [count_append, count_cons, count_nil, beq_iff_eq, nA.symm, nB.symm, nx.symm, nw.symm,
    ny.symm, ite_true, ite_false] at c1 c2 c3
  omega

/-- Proposition 12 (c). No algorithm decides equality for similar patterns. -/
theorem similar_undecidable
    (halting : ¬ ComputablePred fun i : Machine × Config =>
      (StateTransition.eval (step i.1) i.2).Dom) :
    ¬ ∃ f : Pattern (Fin 2) × Pattern (Fin 2) → Bool, Computable f ∧
      ∀ p q, p ≠ [] → q ≠ [] → shape p = shape q →
        (f (p, q) = true ↔ language p = language q) := by
  rintro ⟨f, hf, h⟩
  refine halting ?_
  have hc : Computable fun i : Machine × Config => !f (P i, Q i) :=
    Primrec.not.to_comp.comp (hf.comp (P_primrec.pair Q_primrec).to_comp)
  have key : ∀ i : Machine × Config, (!f (P i, Q i)) = true ↔ Halts i.1 i.2 := by
    intro i
    have := (h (P i) (Q i) (P_ne_nil i) (Q_ne_nil i) (similar_shape i)).trans (language_eq_iff i)
    cases hv : f (P i, Q i) <;> simp_all
  refine ⟨fun i => decidable_of_iff _ (key i), hc.of_eq fun i => ?_⟩
  exact Bool.eq_iff_iff.mpr ((key i).trans (@decide_eq_true_iff _ (_)).symm)

end EPattern.Paper
