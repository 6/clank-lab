import StarWinsDefs

/-!
# Maker's side: Chvátal and Erdős 1978

Maker takes pairs at one vertex `u` as long as one is free there. If then a pair between two of his neighbours is free,
he closes a triangle. If none is, Breaker has claimed too many pairs. `maker_wins` is the finite form, `threshold_of`
puts both sides together.
-/

namespace StarGame

open Finset PlainGame
open SmallHeavy (Pos)
open scoped Classical

section star
variable {V : Type*} [Fintype V]

/-- The pairs that aren't free any more. -/
noncomputable def gone (P : Pos V) : Finset (Sym2 V) :=
  univ.filter fun e => e ∈ (⊤ : SimpleGraph V).edgeSet ∧ e ∉ P.free.edgeSet

/-- A turn takes at most `q + 1` pairs. -/
lemma gone_le {σ : Strategy V} {q : ℕ} (ob : Obeys q σ) (h : List (V × V)) :
    (gone (after σ h)).card ≤ h.length * (q + 1) := by
  induction h with
  | nil =>
    rw [List.length_nil, zero_mul, Nat.le_zero, card_eq_zero]
    exact filter_eq_empty_iff.2 fun e _ he => he.2 he.1
  | cons m h ih =>
    have sub : gone (after σ (m :: h)) ⊆ gone (after σ h) ∪ insert s(m.1, m.2) (σ (m :: h)) := by
      intro e he
      obtain ⟨-, h1, h2⟩ := mem_filter.1 he
      by_contra hc
      simp only [mem_union, mem_insert, not_or] at hc
      refine hc.1 (mem_filter.2 ⟨mem_univ _, h1, fun h3 => h2 ?_⟩)
      change e ∈ (((after σ h).free.deleteEdges {s(m.1, m.2)}).deleteEdges (σ (m :: h))).edgeSet
      rw [SimpleGraph.edgeSet_deleteEdges, SimpleGraph.edgeSet_deleteEdges]
      exact ⟨⟨h3, hc.2.1⟩, fun h4 => hc.2.2 (mem_coe.1 h4)⟩
    have c1 := (card_le_card sub).trans (card_union_le _ _)
    have c2 := card_insert_le s(m.1, m.2) (σ (m :: h))
    have c3 := (ob m h).2.trans_le (min_le_left _ _)
    rw [List.length_cons, add_mul, one_mul]
    omega

/-- After the play `h` Maker has exactly the pairs from `u` to the vertices of `L`. -/
structure Star (σ : Strategy V) (u : V) (h : List (V × V)) (L : Finset V) : Prop where
  legal : Legal σ h
  length : h.length = L.card
  spoke : ∀ v ∈ L, (after σ h).maker.Adj u v
  taken : ∀ v ∈ L, ¬ (after σ h).free.Adj u v
  centre : u ∉ L

omit [Fintype V] in
/-- The next position has no new free pairs, and Maker's pair is gone. -/
lemma next_free {σ : Strategy V} {m : V × V} {h : List (V × V)} {a b : V} (hf : (after σ (m :: h)).free.Adj a b) :
    (after σ h).free.Adj a b ∧ s(a, b) ≠ s(m.1, m.2) := by
  change (((after σ h).free.deleteEdges {s(m.1, m.2)}).deleteEdges (σ (m :: h))).Adj a b at hf
  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj] at hf
  exact hf.1

/-- Maker can go on until no pair at `u` is free. -/
lemma full_star (σ : Strategy V) (u : V) : ∃ h L, Star σ u h L ∧ ∀ v, ¬ (after σ h).free.Adj u v := by
  by_contra hno
  push Not at hno
  have all : ∀ d : ℕ, ∃ h L, Star σ u h L ∧ L.card = d := by
    intro d
    induction d with
    | zero => exact ⟨[], ∅, ⟨trivial, rfl, by simp, by simp, by simp⟩, rfl⟩
    | succ d ih =>
      obtain ⟨h, L, s, c⟩ := ih
      obtain ⟨v, hv⟩ := hno h L s
      have new : v ∉ L := fun a => s.taken v a hv
      refine ⟨(u, v) :: h, insert v L, ⟨⟨hv, s.legal⟩, ?_, fun x hx => ?_, fun x hx hf => ?_, ?_⟩, ?_⟩
      · rw [List.length_cons, s.length, card_insert_of_notMem new]
      · change ((after σ h).maker ⊔ SimpleGraph.edge u v).Adj u x
        rcases mem_insert.1 hx with rfl | hx
        · exact .inr ((SimpleGraph.edge_adj ..).2 ⟨.inl ⟨rfl, rfl⟩, hv.ne⟩)
        · exact .inl (s.spoke x hx)
      · obtain ⟨h1, h2⟩ := next_free hf
        rcases mem_insert.1 hx with rfl | hx
        · exact h2 rfl
        · exact s.taken x hx h1
      · rw [mem_insert, not_or]; exact ⟨hv.ne, s.centre⟩
      · rw [card_insert_of_notMem new, c]
  obtain ⟨h, L, -, c⟩ := all (Fintype.card V + 1)
  have := card_le_univ L
  omega

/-- **The count.** If no pair at `u` and no pair in `L` is free, `(n - 1) + d (d - 1) / 2` pairs are gone. -/
lemma gone_ge (P : Pos V) (u : V) (L : Finset V) (hu : u ∉ L) (h1 : ∀ v, ¬ P.free.Adj u v)
    (h2 : ∀ a ∈ L, ∀ b ∈ L, ¬ P.free.Adj a b) : Fintype.card V - 1 + L.card.choose 2 ≤ (gone P).card := by
  have c1 : ((univ.erase u).image fun v => s(u, v)).card = Fintype.card V - 1 := by
    rw [card_image_of_injective _ fun a b h => Sym2.congr_right.1 h, card_erase_of_mem (mem_univ u), card_univ]
  have c2 := Sym2.card_image_offDiag L
  rw [← c1, ← c2, ← card_union_of_disjoint]
  · refine card_le_card (union_subset (fun e he => ?_) fun e he => ?_)
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 he
      exact mem_filter.2 ⟨mem_univ _, (ne_of_mem_erase hv).symm, h1 v⟩
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he
      obtain ⟨ha, hb, ne⟩ := mem_offDiag.1 hab
      exact mem_filter.2 ⟨mem_univ _, ne, h2 a ha b hb⟩
  · refine disjoint_left.2 fun e h3 h4 => ?_
    obtain ⟨v, -, rfl⟩ := mem_image.1 h3
    obtain ⟨⟨a, b⟩, hab, e⟩ := mem_image.1 h4
    obtain ⟨ha, hb, -⟩ := mem_offDiag.1 hab
    have e : s(a, b) = s(u, v) := e
    rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact hu ha
    · exact hu hb

/-- Against every strategy that keeps the rules Maker gets a triangle, if `(2q + 3)² < 8 (n - 1)`. -/
theorem maker_triangle {σ : Strategy V} {q : ℕ} (ob : Obeys q σ) (u : V)
    (hq : (2 * q + 3) ^ 2 < 8 * (Fintype.card V - 1)) : ∃ h, Legal σ h ∧ ¬ (after σ h).maker.CliqueFree 3 := by
  obtain ⟨h, L, s, stuck⟩ := full_star σ u
  by_cases hf : ∃ a ∈ L, ∃ b ∈ L, (after σ h).free.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := hf
    refine ⟨(a, b) :: h, ⟨hab, s.legal⟩, fun free => free {u, a, b} (SimpleGraph.is3Clique_triple_iff.2 ?_)⟩
    change ((after σ h).maker ⊔ SimpleGraph.edge a b).Adj u a ∧ ((after σ h).maker ⊔ SimpleGraph.edge a b).Adj u b ∧
      ((after σ h).maker ⊔ SimpleGraph.edge a b).Adj a b
    exact ⟨.inl (s.spoke a ha), .inl (s.spoke b hb), .inr ((SimpleGraph.edge_adj ..).2 ⟨.inl ⟨rfl, rfl⟩, hab.ne⟩)⟩
  · exfalso
    push Not at hf
    have h1 := (gone_ge _ u L s.centre stuck hf).trans (gone_le ob h)
    rw [s.length] at h1
    have h3 : 2 * L.card.choose 2 + L.card = L.card * L.card := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      rcases L.card with _ | d
      · rfl
      · rw [Nat.add_sub_cancel]; ring
    generalize L.card = d at h1 h3
    generalize Fintype.card V - 1 = k at h1 hq
    zify at h1 h3 hq
    nlinarith [sq_nonneg (2 * (d : ℤ) - (2 * q + 3))]

/-- `min q` free pairs of a position. -/
noncomputable def somePairs (q : ℕ) (P : Pos V) : Finset (Sym2 V) :=
  (exists_subset_card_eq (min_le_right q (freePairs P).card)).choose

/-- The positions when Breaker always takes `somePairs`. -/
noncomputable def walk (q : ℕ) : List (V × V) → Pos V
  | [] => ⟨⊥, ⊤⟩
  | m :: h => claim (take (walk q h) m) (somePairs q (take (walk q h) m))

/-- For every bias some strategy keeps the rules, so `maker_triangle` isn't empty. -/
theorem exists_obeys (q : ℕ) : ∃ σ : Strategy V, Obeys q σ := by
  let σ : Strategy V := fun l => match l with
    | [] => ∅
    | m :: h => somePairs q (take (walk q h) m)
  have same : ∀ h, after σ h = walk q h := by
    intro h
    induction h with
    | nil => rfl
    | cons m h ih => change claim (take (after σ h) m) _ = _; rw [ih]; rfl
  refine ⟨σ, fun m h => ?_⟩
  rw [same h]
  exact (exists_subset_card_eq (min_le_right q (freePairs (take (walk q h) m)).card)).choose_spec

end star

/-- **Maker's side, finite form** (Chvátal and Erdős 1978): if `(2q + 3)² < 8 (n - 1)`, that is
`q < √(2n - 2) - 3/2`, Breaker has no winning strategy. -/
theorem maker_wins {n q : ℕ} (hq : (2 * q + 3) ^ 2 < 8 * (n - 1)) : ¬ BreakerWins n q := by
  rintro ⟨σ, ob, win⟩
  have n0 : 0 < n := by omega
  obtain ⟨h, legal, tri⟩ := maker_triangle ob ⟨0, n0⟩ (by rw [Fintype.card_fin]; exact hq)
  exact tri (win h legal)

/-- **Maker's side:** for `β < 2`, `n` large and `q² ≤ β n`. -/
theorem maker_wins_large {β : ℝ} (hβ : β < 2) : ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → (q : ℝ) ^ 2 ≤ β * n →
    ¬ BreakerWins n q := by
  set δ := 2 - β with hδ
  have δ0 : 0 < δ := by linarith
  refine ⟨max 1 (⌈(36 / δ + 17) / (2 * δ)⌉₊ + 1), fun n q hn hq => maker_wins ?_⟩
  have n1 : 1 ≤ n := (le_max_left _ _).trans hn
  have h1 : (36 / δ + 17) / (2 * δ) < n :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hn))
  rw [div_lt_iff₀ (by positivity)] at h1
  have h2 : 12 * (q : ℝ) ≤ δ * (q : ℝ) ^ 2 + 36 / δ := by
    have h3 : δ * (q : ℝ) ^ 2 + 36 / δ - 12 * q = (δ * q - 6) ^ 2 / δ := by field_simp; ring
    have h4 : 0 ≤ (δ * q - 6) ^ 2 / δ := by positivity
    linarith
  have hq2 : (q : ℝ) ^ 2 ≤ 2 * n := hq.trans (mul_le_mul_of_nonneg_right hβ.le (Nat.cast_nonneg n))
  have h5 := mul_le_mul_of_nonneg_left hq2 δ0.le
  have h6 : δ * n = 2 * n - β * n := by rw [hδ]; ring
  have h7 : ((2 * q + 3 : ℕ) : ℝ) ^ 2 < 8 * ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub n1]; push_cast
    linarith
  exact_mod_cast h7

/-- **The threshold is `√(2n)`,** given Breaker's side: for every `ε > 0` and `n` large Breaker wins with every bias
`q ≥ (√2 + ε) √n`, and with no bias `q ≤ (√2 - ε) √n`. -/
theorem threshold_of (breaker : ∀ β : ℝ, 2 < β → ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → β * n ≤ (q : ℝ) ^ 2 → BreakerWins n q)
    {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : ℕ,
      ((√2 + ε) * √n ≤ q → BreakerWins n q) ∧ ((q : ℝ) ≤ (√2 - ε) * √n → ¬ BreakerWins n q) := by
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨n₁, H₁⟩ := breaker ((√2 + ε) ^ 2) (by nlinarith)
  -- for `ε ≥ √2` the second half speaks about `q = 0` or nothing
  set s := max 0 (√2 - ε) with hs
  have s0 : 0 ≤ s := le_max_left _ _
  have s1 : s < √2 := max_lt r0 (by linarith)
  obtain ⟨n₂, H₂⟩ := maker_wins_large (β := s ^ 2) (by nlinarith)
  refine ⟨max n₁ n₂, fun n hn q => ⟨fun h => H₁ n q ((le_max_left _ _).trans hn) ?_,
    fun h => H₂ n q ((le_max_right _ _).trans hn) ?_⟩⟩
  · calc (√2 + ε) ^ 2 * n = ((√2 + ε) * √n) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ ≤ _ := by gcongr
  · calc (q : ℝ) ^ 2 ≤ (s * √n) ^ 2 := by
          gcongr; exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

end StarGame
