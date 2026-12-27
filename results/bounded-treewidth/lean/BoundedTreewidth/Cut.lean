import BoundedTreewidth.Facts
import BoundedTreewidth.Small

/-!
# Cutting a block at a balanced bag
-/

namespace BTW

/-- The part of `K` on the range of `g`, with the range of `f` completed to a clique. -/
def side {V : Type} (K : SimpleGraph V) {i s : ℕ} (g : Fin i ↪ V) (f : Fin s ↪ Fin i) :
    SimpleGraph (Fin i) :=
  K.comap g ⊔ SimpleGraph.fromRel fun a b => a ∈ Set.range f ∧ b ∈ Set.range f

theorem side_adj {V : Type} {K : SimpleGraph V} {i s : ℕ} {g : Fin i ↪ V} {f : Fin s ↪ Fin i}
    {a b : Fin i} : (side K g f).Adj a b ↔
      K.Adj (g a) (g b) ∨ (a ≠ b ∧ a ∈ Set.range f ∧ b ∈ Set.range f) := by
  simp only [side, SimpleGraph.sup_adj, SimpleGraph.comap_adj, SimpleGraph.fromRel_adj]
  tauto

/-- Two parts of `K` with `i` and `j` vertices that share exactly `s` vertices, which separate
them. -/
structure CutOf {V : Type} (K : SimpleGraph V) (s i j : ℕ) where
  g₁ : Fin i ↪ V
  g₂ : Fin j ↪ V
  f₁ : Fin s ↪ Fin i
  f₂ : Fin s ↪ Fin j
  cover : ∀ v, v ∈ Set.range g₁ ∨ v ∈ Set.range g₂
  glue : ∀ x, g₁ (f₁ x) = g₂ (f₂ x)
  meet : ∀ a b, g₁ a = g₂ b → ∃ x, a = f₁ x ∧ b = f₂ x
  sep : ∀ a b, K.Adj (g₁ a) (g₂ b) → a ∈ Set.range f₁ ∨ b ∈ Set.range f₂

namespace CutOf
variable {V V' : Type} {K : SimpleGraph V} {K' : SimpleGraph V'} {s i j : ℕ}

def swap (c : CutOf K s i j) : CutOf K s j i where
  g₁ := c.g₂
  g₂ := c.g₁
  f₁ := c.f₂
  f₂ := c.f₁
  cover v := (c.cover v).symm
  glue x := (c.glue x).symm
  meet a b h := by
    obtain ⟨x, h1, h2⟩ := c.meet b a h.symm
    exact ⟨x, h2, h1⟩
  sep a b h := (c.sep b a h.symm).symm

/-- Rename the vertices of the parts. -/
def reindex (c : CutOf K s i j) (π₁ : Fin i ≃ Fin i) (π₂ : Fin j ≃ Fin j) : CutOf K s i j where
  g₁ := π₁.toEmbedding.trans c.g₁
  g₂ := π₂.toEmbedding.trans c.g₂
  f₁ := c.f₁.trans π₁.symm.toEmbedding
  f₂ := c.f₂.trans π₂.symm.toEmbedding
  cover v := by
    rcases c.cover v with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact .inl ⟨π₁.symm a, by simp⟩
    · exact .inr ⟨π₂.symm a, by simp⟩
  glue x := by simpa using c.glue x
  meet a b h := by
    obtain ⟨x, h1, h2⟩ := c.meet _ _ h
    exact ⟨x, by simp [← h1], by simp [← h2]⟩
  sep a b h := by
    rcases c.sep _ _ h with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact .inl ⟨x, by simp [hx]⟩
    · exact .inr ⟨x, by simp [hx]⟩

theorem glue_iff (c : CutOf K s i j) {a b} : c.g₁ a = c.g₂ b ↔ ∃ x, a = c.f₁ x ∧ b = c.f₂ x :=
  ⟨c.meet a b, by rintro ⟨x, rfl, rfl⟩; exact c.glue x⟩

/-- The two parts, the positions of the common vertices, and the edges between common vertices
determine the graph. -/
theorem reconstruct (c : CutOf K s i j) (c' : CutOf K' s i j) (h1 : c.f₁ = c'.f₁)
    (h2 : c.f₂ = c'.f₂) (h3 : side K c.g₁ c.f₁ = side K' c'.g₁ c'.f₁)
    (h4 : side K c.g₂ c.f₂ = side K' c'.g₂ c'.f₂)
    (h5 : ∀ x y, K.Adj (c.g₁ (c.f₁ x)) (c.g₁ (c.f₁ y)) ↔ K'.Adj (c'.g₁ (c'.f₁ x)) (c'.g₁ (c'.f₁ y))) :
    ∃ e : K ≃g K', (∀ a, e (c.g₁ a) = c'.g₁ a) ∧ ∀ b, e (c.g₂ b) = c'.g₂ b := by
  classical
  -- a map in one direction, for both directions
  have key : ∀ {V V' : Type} {K : SimpleGraph V} {K' : SimpleGraph V'} (c : CutOf K s i j)
      (c' : CutOf K' s i j), c.f₁ = c'.f₁ → c.f₂ = c'.f₂ →
      ∃ e : V → V', (∀ a, e (c.g₁ a) = c'.g₁ a) ∧ ∀ b, e (c.g₂ b) = c'.g₂ b := by
    intro V V' K K' c c' h1 h2
    have : ∀ v, ∃ w, (∀ a, c.g₁ a = v → c'.g₁ a = w) ∧ ∀ b, c.g₂ b = v → c'.g₂ b = w := by
      intro v
      rcases c.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · refine ⟨c'.g₁ a, fun a' h => by rw [c.g₁.injective h], fun b h => ?_⟩
        obtain ⟨x, rfl, rfl⟩ := c.meet _ _ h.symm
        rw [h1, h2, c'.glue]
      · refine ⟨c'.g₂ b, fun a h => ?_, fun b' h => by rw [c.g₂.injective h]⟩
        obtain ⟨x, rfl, rfl⟩ := c.meet _ _ h
        rw [h1, h2, c'.glue]
    choose e he using this
    exact ⟨e, fun a => ((he _).1 a rfl).symm, fun b => ((he _).2 b rfl).symm⟩
  obtain ⟨e, he1, he2⟩ := key c c' h1 h2
  obtain ⟨e', he1', he2'⟩ := key c' c h1.symm h2.symm
  let E : V ≃ V' :=
    { toFun := e
      invFun := e'
      left_inv := fun v => by
        rcases c.cover v with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · rw [he1, he1']
        · rw [he2, he2']
      right_inv := fun v => by
        rcases c'.cover v with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · rw [he1', he1]
        · rw [he2', he2] }
  have hs : ∀ a b, K.Adj (c.g₁ a) (c.g₁ b) ↔ K'.Adj (c'.g₁ a) (c'.g₁ b) := by
    intro a b
    by_cases hab : a ∈ Set.range c.f₁ ∧ b ∈ Set.range c.f₁
    · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := hab
      rw [h5, h1]
    · have h6 : (side K c.g₁ c.f₁).Adj a b ↔ (side K' c'.g₁ c'.f₁).Adj a b := by rw [h3]
      rw [side_adj, side_adj, ← h1] at h6
      tauto
  have hs' : ∀ a b, K.Adj (c.g₂ a) (c.g₂ b) ↔ K'.Adj (c'.g₂ a) (c'.g₂ b) := by
    intro a b
    by_cases hab : a ∈ Set.range c.f₂ ∧ b ∈ Set.range c.f₂
    · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := hab
      rw [← c.glue, ← c.glue, h5, h2, c'.glue, c'.glue]
    · have h6 : (side K c.g₂ c.f₂).Adj a b ↔ (side K' c'.g₂ c'.f₂).Adj a b := by rw [h4]
      rw [side_adj, side_adj, ← h2] at h6
      tauto
  have hx : ∀ a b, K.Adj (c.g₁ a) (c.g₂ b) ↔ K'.Adj (c'.g₁ a) (c'.g₂ b) := by
    intro a b
    constructor
    · intro h
      rcases c.sep a b h with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [c.glue, hs', h2] at h
        rwa [h1, c'.glue]
      · rw [← c.glue, hs, h1] at h
        rwa [h2, ← c'.glue]
    · intro h
      rcases c'.sep a b h with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [c'.glue, ← h2, ← hs'] at h
        rwa [← h1, c.glue]
      · rw [← c'.glue, ← h1, ← hs] at h
        rwa [← h2, ← c.glue]
  refine ⟨⟨E, fun {v w} => ?_⟩, he1, he2⟩
  change K'.Adj (e v) (e w) ↔ K.Adj v w
  rcases c.cover v with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases c.cover w with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [he1, he1, hs]
  · rw [he1, he2, hx]
  · rw [he1, he2, K.adj_comm, K'.adj_comm, hx]
  · rw [he2, he2, hs']

theorem avoid_side (c : CutOf K s i j) (hK : IsBlock K) {w a b : Fin i} (ha : a ≠ w)
    (hb : b ≠ w) : Avoid (side K c.g₁ c.f₁) w a b := by
  have h := hK.avoid (c.g₁.injective.ne ha) (c.g₁.injective.ne hb)
  have key : ∀ y, Avoid K (c.g₁ w) (c.g₁ a) y →
      (∀ d, c.g₁ d = y → Avoid (side K c.g₁ c.f₁) w a d) ∧
      ((∀ d, c.g₁ d ≠ y) → ∃ x, c.f₁ x ≠ w ∧ Avoid (side K c.g₁ c.f₁) w a (c.f₁ x)) := by
    intro y hy
    induction hy with
    | refl =>
      exact ⟨fun d h => by rw [c.g₁.injective h]; exact .refl, fun h => (h a rfl).elim⟩
    | tail _ hst ih =>
      rename_i y z _
      obtain ⟨hadj, hyw, hzw⟩ := hst
      constructor
      · rintro d rfl
        have hdw : d ≠ w := fun h => hzw (by rw [h])
        by_cases hy : ∃ e, c.g₁ e = y
        · obtain ⟨e, rfl⟩ := hy
          exact (ih.1 e rfl).tail ⟨side_adj.2 (.inl hadj), fun h => hyw (by rw [h]), hdw⟩
        · push Not at hy
          obtain ⟨x, hx, hx'⟩ := ih.2 hy
          have hy2 := (c.cover y).resolve_left fun ⟨e, he⟩ => hy e he
          obtain ⟨e, rfl⟩ := hy2
          rcases c.sep d e hadj.symm with ⟨x', rfl⟩ | ⟨x', rfl⟩
          · by_cases hxx : c.f₁ x = c.f₁ x'
            · rwa [← hxx]
            · exact hx'.tail ⟨side_adj.2 (.inr ⟨hxx, ⟨x, rfl⟩, x', rfl⟩), hx, hdw⟩
          · exact (hy (c.f₁ x') (c.glue x')).elim
      · intro hz
        by_cases hy : ∃ e, c.g₁ e = y
        · obtain ⟨e, rfl⟩ := hy
          have hz2 := (c.cover z).resolve_left fun ⟨e, he⟩ => hz e he
          obtain ⟨d, rfl⟩ := hz2
          rcases c.sep e d hadj with ⟨x', rfl⟩ | ⟨x', rfl⟩
          · exact ⟨x', fun h => hyw (by rw [h]), ih.1 _ rfl⟩
          · exact (hz (c.f₁ x') (c.glue x')).elim
        · push Not at hy
          exact ih.2 hy
  exact (key _ h).1 b rfl

theorem isBlock_of_avoid {V : Type} [Finite V] {G : SimpleGraph V} (hV : 3 ≤ Nat.card V)
    (h : ∀ w a b, a ≠ w → b ≠ w → Avoid G w a b) : IsBlock G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hV
  have hr : ∀ w a b, Avoid G w a b → a ≠ w → ∃ hb : b ≠ w, ∀ ha : a ≠ w,
      (G.induce {w}ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro w a b hab ha
    induction hab with
    | refl => exact ⟨ha, fun _ => .refl _⟩
    | tail _ hs ih =>
      obtain ⟨hy, ih⟩ := ih
      refine ⟨hs.2.2, fun ha => (ih ha).trans (SimpleGraph.Adj.reachable ?_)⟩
      exact hs.1
  refine ⟨Fintype.one_lt_card_iff_nontrivial.1 (by omega), ?_, ?_⟩
  · have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    refine { preconnected := fun a b => ?_, nonempty := hne }
    obtain ⟨w, hw⟩ : ∃ w, w ∉ ({a, b} : Finset V) := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun x _ => hcon x : (Finset.univ : Finset V) ⊆ {a, b})
      have := Finset.card_le_two (a := a) (b := b)
      rw [Finset.card_univ] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨hb, h2⟩ := hr w a b (h w a b (Ne.symm hw.1) (Ne.symm hw.2)) (Ne.symm hw.1)
    exact (h2 (Ne.symm hw.1)).map (SimpleGraph.Embedding.induce _).toHom
  · rintro w ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨_, h2⟩ := hr w a b (h w a b ha hb) ha
    exact h2 ha

theorem isBlock_side (c : CutOf K s i j) (hK : IsBlock K) (hi : 3 ≤ i) :
    IsBlock (side K c.g₁ c.f₁) :=
  isBlock_of_avoid (by simpa using hi) fun _ _ _ ha hb => c.avoid_side hK ha hb

end CutOf

/-- **The cut.** -/
theorem exists_cut (t : ℕ) {k : ℕ} (hk : 16 * (t + 2) ≤ k) {K : SimpleGraph (Fin k)}
    (hK : IsBlock K) (hw : WidthLE K t) :
    ∃ (s i j : ℕ) (c : CutOf K s i j), 2 ≤ s ∧ s ≤ t + 1 ∧ i + j = k + s ∧ k ≤ 4 * i ∧ k ≤ 4 * j ∧
      i < k ∧ j < k ∧ WidthLE (side K c.g₁ c.f₁) t ∧ WidthLE (side K c.g₂ c.f₂) t := by
  classical
  obtain ⟨S, hS, hSw, hbal⟩ := balancedBag t (Fin k) K hw (fun _ => 1) (fun _ => zero_le_one)
  have hbal' : ∀ A : Finset (Fin k), (∀ a ∈ A, a ∉ S) → (K.induce (A : Set (Fin k))).Preconnected →
      2 * A.card ≤ k := by
    intro A h1 h2
    have := hbal A h1 h2
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
    have h3 : (2 * A.card : ℝ) ≤ k := by linarith
    exact_mod_cast h3
  -- unions of components of `K - S` with at most half of the vertices
  let ok : Finset (Fin k) → Prop := fun T => (∀ a ∈ T, a ∉ S) ∧
    (∀ a ∈ T, ∀ b, K.Adj a b → b ∉ S → b ∈ T) ∧ 2 * T.card ≤ k
  obtain ⟨T, hT, hmax⟩ : ∃ T, ok T ∧ ∀ T', ok T' → T'.card ≤ T.card := by
    obtain ⟨T, hT, h⟩ := Finset.exists_max_image (Finset.univ.filter ok) Finset.card
      ⟨∅, by simp [ok]⟩
    exact ⟨T, (Finset.mem_filter.1 hT).2, fun T' h' => h T' (by simp [h'])⟩
  obtain ⟨hTS, hTc, hTk⟩ := hT
  have hT4 : k ≤ 4 * T.card := by
    by_contra hlt
    obtain ⟨v, hv⟩ : ∃ v, v ∉ T ∪ S := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun x _ => hcon x : (Finset.univ : Finset (Fin k)) ⊆ T ∪ S)
      have := Finset.card_union_le T S
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    rw [Finset.mem_union, not_or] at hv
    -- the component of `v`
    let A : Finset (Fin k) := Finset.univ.filter fun u =>
      Relation.ReflTransGen (fun a b => K.Adj a b ∧ a ∉ S ∧ b ∉ S) v u
    have hA : ∀ u, u ∈ A ↔ Relation.ReflTransGen (fun a b => K.Adj a b ∧ a ∉ S ∧ b ∉ S) v u :=
      fun u => by simp [A]
    have hAS : ∀ u ∈ A, u ∉ S := by
      intro u hu
      rw [hA] at hu
      rcases hu.cases_tail with rfl | ⟨w, -, h⟩
      · exact hv.2
      · exact h.2.2
    have hAc : ∀ a ∈ A, ∀ b, K.Adj a b → b ∉ S → b ∈ A := fun a ha b hab hb =>
      (hA b).2 (((hA a).1 ha).tail ⟨hab, hAS a ha, hb⟩)
    have hvA : v ∈ A := (hA v).2 .refl
    have hAk : 2 * A.card ≤ k := by
      refine hbal' A hAS ?_
      have h1 : ∀ u, Relation.ReflTransGen (fun a b => K.Adj a b ∧ a ∉ S ∧ b ∉ S) v u →
          ∃ hu : u ∈ (A : Set (Fin k)),
            (K.induce (A : Set (Fin k))).Reachable ⟨v, hvA⟩ ⟨u, hu⟩ := by
        intro u hu
        induction hu with
        | refl => exact ⟨hvA, .refl _⟩
        | tail h0 hs ih =>
          obtain ⟨hy, ih⟩ := ih
          have hz := (hA _).2 (h0.tail hs)
          exact ⟨hz, ih.trans (SimpleGraph.Adj.reachable hs.1)⟩
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨_, h2⟩ := h1 a ((hA a).1 ha)
      obtain ⟨_, h3⟩ := h1 b ((hA b).1 hb)
      exact h2.symm.trans h3
    have h1 := hmax A ⟨hAS, hAc, hAk⟩
    have h2 : T.card < (T ∪ A).card := Finset.card_lt_card
      ⟨Finset.subset_union_left, fun h => hv.1 (h (Finset.mem_union_right _ hvA))⟩
    have h3 : ¬ ok (T ∪ A) := fun h => absurd (hmax _ h) (not_le.2 h2)
    refine h3 ⟨?_, ?_, ?_⟩
    · intro a ha
      exact (Finset.mem_union.1 ha).elim (hTS a) (hAS a)
    · intro a ha b hab hb
      exact Finset.mem_union.2 ((Finset.mem_union.1 ha).imp (fun h => hTc a h b hab hb)
        fun h => hAc a h b hab hb)
    · have := Finset.card_union_le T A
      omega
  -- the two parts
  let A₁ := T ∪ S
  let A₂ := Finset.univ \ T
  have hd : Disjoint T S := Finset.disjoint_left.2 hTS
  have hc1 : A₁.card = T.card + S.card := Finset.card_union_of_disjoint hd
  have hc2 : A₂.card = k - T.card := by
    simp only [A₂]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hSA₂ : ∀ v ∈ S, v ∈ A₂ := fun v hv => by
    simp only [A₂, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact fun h => hTS v h hv
  let e₁ := A₁.equivFin.symm
  let e₂ := A₂.equivFin.symm
  let e := S.equivFin.symm
  let c : CutOf K S.card A₁.card A₂.card :=
    { g₁ := e₁.toEmbedding.trans (Function.Embedding.subtype _)
      g₂ := e₂.toEmbedding.trans (Function.Embedding.subtype _)
      f₁ := ⟨fun x => e₁.symm ⟨(e x).1, Finset.mem_union_right _ (e x).2⟩, fun x y h => by
        have := congrArg Subtype.val (e₁.symm.injective h)
        exact e.injective (Subtype.ext this)⟩
      f₂ := ⟨fun x => e₂.symm ⟨(e x).1, hSA₂ _ (e x).2⟩, fun x y h => by
        have := congrArg Subtype.val (e₂.symm.injective h)
        exact e.injective (Subtype.ext this)⟩
      cover := fun v => by
        by_cases h : v ∈ T
        · exact .inl ⟨e₁.symm ⟨v, Finset.mem_union_left _ h⟩, by simp⟩
        · exact .inr ⟨e₂.symm ⟨v, by simp [A₂, h]⟩, by simp⟩
      glue := fun x => by
        change (e₁ (e₁.symm _)).1 = (e₂ (e₂.symm _)).1
        simp
      meet := fun a b h => by
        have h : (e₁ a).1 = (e₂ b).1 := h
        have h1 : (e₁ a).1 ∈ S := by
          refine (Finset.mem_union.1 (e₁ a).2).resolve_left fun h' => ?_
          rw [h] at h'
          exact (Finset.mem_sdiff.1 (e₂ b).2).2 h'
        refine ⟨e.symm ⟨_, h1⟩, ?_, ?_⟩
        · change a = e₁.symm _
          simp
        · change b = e₂.symm _
          rw [Equiv.eq_symm_apply]
          apply Subtype.ext
          simp [h]
      sep := fun a b h => by
        have h : K.Adj (e₁ a).1 (e₂ b).1 := h
        rcases Finset.mem_union.1 (e₁ a).2 with h1 | h1
        · right
          have h2 : (e₂ b).1 ∈ S := by
            by_contra h3
            exact (Finset.mem_sdiff.1 (e₂ b).2).2 (hTc _ h1 _ h h3)
          refine ⟨e.symm ⟨_, h2⟩, ?_⟩
          change e₂.symm _ = b
          simp
        · left
          refine ⟨e.symm ⟨_, h1⟩, ?_⟩
          change e₁.symm _ = a
          simp }
  have hf1 : ∀ x, c.g₁ (c.f₁ x) ∈ S := fun x => by
    change (e₁ (e₁.symm _)).1 ∈ S
    simp
  have hf2 : ∀ x, c.g₂ (c.f₂ x) ∈ S := fun x => by rw [← c.glue]; exact hf1 x
  have hwd : ∀ {i : ℕ} (g : Fin i ↪ Fin k) (f : Fin S.card ↪ Fin i), (∀ x, g (f x) ∈ S) →
      WidthLE (side K g f) t := by
    intro i g f hf
    refine hSw.of_embed g fun a b hab => ?_
    rw [side_adj] at hab
    rcases hab with h | ⟨h, ⟨x, rfl⟩, y, rfl⟩
    · exact .inl h
    · refine .inr ?_
      rw [SimpleGraph.fromRel_adj]
      exact ⟨g.injective.ne h, .inl ⟨hf x, hf y⟩⟩
  -- a block has no separator with fewer than two vertices
  have hs2 : 2 ≤ S.card := by
    by_contra hlt
    obtain ⟨w, hw⟩ : ∃ w, S ⊆ {w} := by
      have : S.card ≤ 1 := by omega
      rcases Finset.eq_empty_or_nonempty S with h | ⟨w, h⟩
      · exact ⟨⟨0, by omega⟩, by simp [h]⟩
      · exact ⟨w, fun x hx => Finset.mem_singleton.2 (Finset.card_le_one.1 this x hx w h)⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∈ T.erase w := Finset.card_pos.1 (by
      have := Finset.pred_card_le_card_erase (s := T) (a := w)
      omega)
    obtain ⟨y, hy⟩ : ∃ y, y ∈ A₂.erase w := Finset.card_pos.1 (by
      have := Finset.pred_card_le_card_erase (s := A₂) (a := w)
      omega)
    rw [Finset.mem_erase] at hx hy
    have hp := hK.avoid hx.1 hy.1
    have : y ∈ T := by
      clear hy
      induction hp with
      | refl => exact hx.2
      | tail _ hs ih => exact hTc _ ih _ hs.1 fun h => hs.2.2 (Finset.mem_singleton.1 (hw h))
    exact (Finset.mem_sdiff.1 hy.2).2 this
  refine ⟨S.card, A₁.card, A₂.card, c, hs2, hS, ?_, ?_, ?_, ?_, ?_, hwd _ _ hf1, hwd _ _ hf2⟩
  all_goals omega

end BTW
