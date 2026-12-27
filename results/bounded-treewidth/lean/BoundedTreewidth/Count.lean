import BoundedTreewidth.Width
import BoundedTreewidth.Statements

/-!
# Exponentially many isomorphism classes

A graph of tree-width at most `t` is determined by a rooted forest on its vertices, a proper
colouring with `t + 1` colours of the completed graph, and for every vertex the set of colours of
its later neighbours.
-/

namespace BTW

open scoped ENNReal

/-! ### Labelled forests -/

/-- Labelled ordered forests in first-child, next-sibling form. -/
inductive BT (L : Type) : Type
  | nil : BT L
  | node (l : L) (ch sib : BT L) : BT L

namespace BT
variable {L : Type}

def Pos : BT L → Type
  | nil => Empty
  | node _ ch sib => Option (Pos ch ⊕ Pos sib)

def size : BT L → ℕ
  | nil => 0
  | node _ ch sib => size ch + size sib + 1

/-- The parent; `none` for the roots. -/
def par : (b : BT L) → Pos b → Option (Pos b)
  | nil, x => x.elim
  | node _ _ _, none => none
  | node _ ch _, some (.inl x) => some ((par ch x).map .inl)
  | node _ _ sib, some (.inr x) => (par sib x).map fun y => some (.inr y)

def lab : (b : BT L) → Pos b → L
  | nil, x => x.elim
  | node l _ _, none => l
  | node _ ch _, some (.inl x) => lab ch x
  | node _ _ sib, some (.inr x) => lab sib x

instance finPos : (b : BT L) → Finite (Pos b)
  | nil => inferInstanceAs (Finite Empty)
  | node _ ch sib => by
    have := finPos ch
    have := finPos sib
    exact inferInstanceAs (Finite (Option (Pos ch ⊕ Pos sib)))

theorem card_pos : (b : BT L) → Nat.card (Pos b) = size b
  | nil => Nat.card_of_isEmpty (α := Empty)
  | node _ ch sib => by
    have := finPos ch
    have := finPos sib
    change Nat.card (Option (Pos ch ⊕ Pos sib)) = _
    rw [Finite.card_option, Nat.card_sum, card_pos ch, card_pos sib, size]

/-- Every finite labelled forest is the forest of some `b`. -/
theorem exists_bt : ∀ (n : ℕ) (V : Type) [Finite V] (p : V → Option V) (rk : V → ℕ) (l : V → L),
    (∀ v w, p v = some w → rk v < rk w) → Nat.card V = n →
    ∃ (b : BT L) (e : V ≃ Pos b), (∀ v, par b (e v) = (p v).map e) ∧ ∀ v, lab b (e v) = l v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ p rk l hrk hn
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨nil, (Equiv.equivEmpty V), fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩
  -- a root
  obtain ⟨a, ha⟩ := Finite.exists_max rk
  have hpa : p a = none := by
    by_contra h
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
    exact absurd (hrk _ _ hw) (not_lt.2 (ha w))
  -- the descendants of `a`
  let r : V → V → Prop := fun v w => p v = some w
  let D : V → Prop := fun v => Relation.TransGen r v a
  have hD : ∀ v w, p v = some w → (D v ↔ w = a ∨ D w) := by
    intro v w h
    constructor
    · intro hv
      rcases Relation.TransGen.head'_iff.1 hv with ⟨u, hu, hu'⟩
      have : u = w := Option.some_injective _ (hu.symm.trans h)
      subst this
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hu' with h' | h'
      · exact .inl h'.symm
      · exact .inr h'
    · rintro (rfl | h')
      · exact .single h
      · exact .head h h'
  have hDa : ¬ D a := by
    intro h
    obtain ⟨u, hu, -⟩ := Relation.TransGen.head'_iff.1 h
    have : p a = some u := hu
    rw [hpa] at this
    cases this
  have hDn : ∀ v, p v = none → ¬ D v := by
    intro v hv h
    obtain ⟨u, hu, -⟩ := Relation.TransGen.head'_iff.1 h
    have : p v = some u := hu
    rw [hv] at this
    cases this
  let V₁ := {v // D v}
  let V₂ := {v // ¬ D v ∧ v ≠ a}
  let p₁ : V₁ → Option V₁ := fun v => (p v.1).bind fun w => if h : D w then some ⟨w, h⟩ else none
  let p₂ : V₂ → Option V₂ := fun v =>
    (p v.1).bind fun w => if h : ¬ D w ∧ w ≠ a then some ⟨w, h⟩ else none
  have hp₁ : ∀ v w, p₁ v = some w → p v.1 = some w.1 := by
    intro v w h
    obtain ⟨u, hu, hu'⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at hu' with hd
    rw [hu, ← Option.some_injective _ hu']
  have hp₂ : ∀ v w, p₂ v = some w → p v.1 = some w.1 := by
    intro v w h
    obtain ⟨u, hu, hu'⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at hu' with hd
    rw [hu, ← Option.some_injective _ hu']
  have hc₁ : Nat.card V₁ < n := by
    rw [← hn]; exact Finite.card_subtype_lt (x := a) hDa
  have hc₂ : Nat.card V₂ < n := by
    rw [← hn]; exact Finite.card_subtype_lt (x := a) (fun h => h.2 rfl)
  obtain ⟨b₁, e₁, h₁, l₁⟩ := ih _ hc₁ V₁ p₁ (fun v => rk v.1) (fun v => l v.1)
    (fun v w h => hrk _ _ (hp₁ v w h)) rfl
  obtain ⟨b₂, e₂, h₂, l₂⟩ := ih _ hc₂ V₂ p₂ (fun v => rk v.1) (fun v => l v.1)
    (fun v w h => hrk _ _ (hp₂ v w h)) rfl
  let f : V → Option (Pos b₁ ⊕ Pos b₂) := fun v =>
    if h : D v then some (.inl (e₁ ⟨v, h⟩)) else
      if h' : v = a then none else some (.inr (e₂ ⟨v, h, h'⟩))
  have fa : f a = none := by simp [f, hDa]
  have f1 : ∀ v (h : D v), f v = some (.inl (e₁ ⟨v, h⟩)) := fun v h => by simp [f, h]
  have f2 : ∀ v (h : ¬ D v ∧ v ≠ a), f v = some (.inr (e₂ ⟨v, h⟩)) := fun v h => by
    simp [f, h.1, h.2]
  let g : Option (Pos b₁ ⊕ Pos b₂) → V
    | none => a
    | some (.inl x) => (e₁.symm x).1
    | some (.inr x) => (e₂.symm x).1
  let e : V ≃ Option (Pos b₁ ⊕ Pos b₂) :=
    { toFun := f
      invFun := g
      left_inv := fun v => by
        by_cases h : D v
        · rw [f1 v h]; simp [g]
        · by_cases h' : v = a
          · rw [h', fa]
          · rw [f2 v ⟨h, h'⟩]; simp [g]
      right_inv := fun x => by
        rcases x with _ | x | x
        · exact fa
        · change f (e₁.symm x).1 = _
          rw [f1 _ (e₁.symm x).2]; simp
        · change f (e₂.symm x).1 = _
          rw [f2 _ (e₂.symm x).2]; simp }
  have he : ∀ v, e v = f v := fun _ => rfl
  refine ⟨node (l a) b₁ b₂, e, fun v => ?_, fun v => ?_⟩
  · change par (node (l a) b₁ b₂) (f v) = (p v).map f
    by_cases h : D v
    · rw [f1 v h]
      change some ((par b₁ (e₁ ⟨v, h⟩)).map Sum.inl) = _
      rw [h₁]
      obtain ⟨w, hw, -⟩ := Relation.TransGen.head'_iff.1 h
      have hw : p v = some w := hw
      rcases (hD v w hw).1 h with rfl | hw'
      · have : p₁ ⟨v, h⟩ = none := by simp [p₁, hw, hDa]
        rw [this, hw, Option.map_some, fa]; rfl
      · have : p₁ ⟨v, h⟩ = some ⟨w, hw'⟩ := by simp [p₁, hw, hw']
        rw [this, hw, Option.map_some, Option.map_some, Option.map_some, f1 w hw']
    · by_cases h' : v = a
      · subst h'
        rw [fa, hpa]; rfl
      · rw [f2 v ⟨h, h'⟩]
        change (par b₂ (e₂ ⟨v, h, h'⟩)).map (fun y => some (Sum.inr y)) = _
        rw [h₂]
        cases hw : p v with
        | none =>
          have : p₂ ⟨v, h, h'⟩ = none := by simp [p₂, hw]
          rw [this]; rfl
        | some w =>
          have hw' : ¬ D w ∧ w ≠ a := by
            have := (hD v w hw).not.1 h
            push Not at this
            exact ⟨this.2, this.1⟩
          have : p₂ ⟨v, h, h'⟩ = some ⟨w, hw'⟩ := by simp [p₂, hw, hw'.1, hw'.2]
          rw [this, Option.map_some, Option.map_some, Option.map_some, f2 w hw']
  · change lab (node (l a) b₁ b₂) (f v) = l v
    by_cases h : D v
    · rw [f1 v h]; exact l₁ ⟨v, h⟩
    · by_cases h' : v = a
      · rw [h', fa]; rfl
      · rw [f2 v ⟨h, h'⟩]; exact l₂ ⟨v, h, h'⟩

/-! Counting -/

/-- Words that determine a tree: preorder with two bits per node. -/
def code : BT L → List (Option L)
  | nil => [none]
  | node l ch sib => some l :: (code ch ++ code sib)

theorem code_append_inj : ∀ (b b' : BT L) (u u' : List (Option L)),
    code b ++ u = code b' ++ u' → b = b' ∧ u = u'
  | nil, nil, u, u', h => ⟨rfl, by simpa [code] using h⟩
  | nil, node _ _ _, u, u', h => by simp [code] at h
  | node _ _ _, nil, u, u', h => by simp [code] at h
  | node l c s, node l' c' s', u, u', h => by
    simp only [code, List.cons_append, List.append_assoc, List.cons.injEq, Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := code_append_inj c c' _ _ h2
    obtain ⟨h5, h6⟩ := code_append_inj s s' _ _ h4
    exact ⟨by rw [h1, h3, h5], h6⟩

theorem code_length : ∀ b : BT L, (code b).length = 2 * size b + 1
  | nil => rfl
  | node _ c s => by
    simp only [code, size, List.length_cons, List.length_append, code_length c, code_length s]
    ring

theorem card_size [Fintype L] (n : ℕ) : Finite {b : BT L // size b = n} ∧
    Nat.card {b : BT L // size b = n} ≤ (Fintype.card L + 1) ^ (2 * n + 1) := by
  let F : {b : BT L // size b = n} → List.Vector (Option L) (2 * n + 1) :=
    fun b => ⟨code b.1, by rw [code_length, b.2]⟩
  have hF : Function.Injective F := fun b b' h => by
    have h1 : code b.1 = code b'.1 := congrArg Subtype.val h
    exact Subtype.ext (code_append_inj b.1 b'.1 [] [] (by rw [h1])).1
  refine ⟨Finite.of_injective F hF, (Nat.card_le_card_of_injective F hF).trans ?_⟩
  rw [Nat.card_eq_fintype_card, card_vector, Fintype.card_option]

theorem eq_nil_of_size : ∀ b : BT L, size b = 0 → b = nil
  | nil, _ => rfl
  | node _ _ _, h => by simp [size] at h

end BT

/-! ### Graphs from labelled forests -/

/-- `w` is the nearest proper ancestor of `v` with colour `c`. -/
inductive NA {V K : Type} (p : V → Option V) (k : V → K) (c : K) : V → V → Prop
  | here {v w : V} : p v = some w → k w = c → NA p k c v w
  | up {v u w : V} : p v = some u → k u ≠ c → NA p k c u w → NA p k c v w

theorem NA.unique {V K : Type} {p : V → Option V} {k : V → K} {c : K} {v w w' : V}
    (h : NA p k c v w) (h' : NA p k c v w') : w = w' := by
  induction h with
  | here h1 h2 =>
    cases h' with
    | here h3 h4 => exact Option.some_injective _ (h1.symm.trans h3)
    | up h3 h4 _ =>
      obtain rfl := Option.some_injective _ (h1.symm.trans h3)
      exact (h4 h2).elim
  | up h1 h2 _ ih =>
    cases h' with
    | here h3 h4 =>
      obtain rfl := Option.some_injective _ (h1.symm.trans h3)
      exact (h2 h4).elim
    | up h3 h4 h5 =>
      obtain rfl := Option.some_injective _ (h1.symm.trans h3)
      exact ih h5

theorem NA.map {V W K : Type} {p : V → Option V} {k : V → K} {q : W → Option W} {l : W → K}
    (e : V → W) (hp : ∀ v, q (e v) = (p v).map e) (hk : ∀ v, l (e v) = k v) {c : K} {v w : V}
    (h : NA p k c v w) : NA q l c (e v) (e w) := by
  induction h with
  | here h1 h2 => exact .here (by rw [hp, h1]; rfl) (by rw [hk, h2])
  | up h1 h2 _ ih => exact .up (by rw [hp, h1]; rfl) (by rwa [hk]) ih

/-- The graph of a labelled forest. -/
def forestGraph {V K : Type} (p : V → Option V) (l : V → K × (K → Bool)) : SimpleGraph V :=
  SimpleGraph.fromRel fun v w => ∃ c, (l v).2 c = true ∧ NA p (fun v => (l v).1) c v w

theorem forestGraph_iso {V W K : Type} {p : V → Option V} {l : V → K × (K → Bool)}
    {q : W → Option W} {m : W → K × (K → Bool)} (e : V ≃ W) (hp : ∀ v, q (e v) = (p v).map e)
    (hl : ∀ v, m (e v) = l v) : Nonempty (forestGraph p l ≃g forestGraph q m) := by
  have key : ∀ v w, (∃ c, (m (e v)).2 c = true ∧ NA q (fun v => (m v).1) c (e v) (e w)) ↔
      ∃ c, (l v).2 c = true ∧ NA p (fun v => (l v).1) c v w := by
    intro v w
    refine exists_congr fun c => and_congr (by rw [hl]) ⟨fun h => ?_, fun h => ?_⟩
    · have := h.map (q := p) (l := fun v => (l v).1) e.symm (fun x => by
        obtain ⟨y, rfl⟩ := e.surjective x
        rw [hp]
        simp only [Equiv.symm_apply_apply, Option.map_map]
        simp) (fun x => by
        obtain ⟨y, rfl⟩ := e.surjective x
        simp [hl])
      simpa using this
    · exact h.map e hp fun v => by simp only [hl]
  refine ⟨⟨e, fun {v w} => ?_⟩⟩
  simp only [forestGraph, SimpleGraph.fromRel_adj, key, ne_eq, e.apply_eq_iff_eq]

theorem Elim.coloring {V : Type} [Finite V] {H : SimpleGraph V} {t : ℕ} {f : V → ℕ}
    (h : Elim H t f) : ∃ k : V → Fin (t + 1), ∀ v w, H.Adj v w → k v ≠ k w := by
  classical
  have hM : ∃ M, ∀ v, f v ≤ M := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨0, fun v => (hV.false v).elim⟩
    · obtain ⟨r, hr⟩ := Finite.exists_max f
      exact ⟨_, hr⟩
  obtain ⟨M, hM⟩ := hM
  have key : ∀ n : ℕ, ∃ k : V → Fin (t + 1), ∀ v w, M < f v + n → M < f w + n → H.Adj v w →
      k v ≠ k w := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 0, fun v w hv => absurd (hM v) (by omega)⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases hv : ∃ v, f v + n = M
      · obtain ⟨v, hv⟩ := hv
        -- a colour that no later neighbour of `v` has
        obtain ⟨c, hc⟩ : ∃ c, c ∉ (Set.toFinite (Elim.later H f v)).toFinset.image k := by
          by_contra hcon
          push Not at hcon
          have h1 : (Finset.univ : Finset (Fin (t + 1))) ⊆ _ := fun c _ => hcon c
          have h2 := Finset.card_le_card h1
          have h3 := h.card v
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h3
          have h4 := (Finset.card_image_le (s := (Set.toFinite (Elim.later H f v)).toFinset)
            (f := k))
          rw [Finset.card_univ, Fintype.card_fin] at h2
          exact absurd (h2.trans (h4.trans h3)) (by omega)
        have hc' : ∀ w, H.Adj v w → f v < f w → k w ≠ c := fun w h1 h2 h3 =>
          hc (Finset.mem_image.2 ⟨w, by simpa using ⟨h1, h2⟩, h3⟩)
        refine ⟨Function.update k v c, fun x y hx hy hxy => ?_⟩
        by_cases hxv : x = v
        · subst hxv
          have hyx : y ≠ x := (H.ne_of_adj hxy).symm
          rw [Function.update_self, Function.update_of_ne hyx]
          have := h.inj.ne hyx
          exact (hc' y hxy (by omega)).symm
        · by_cases hyv : y = v
          · subst hyv
            rw [Function.update_self, Function.update_of_ne hxv]
            have := h.inj.ne hxv
            exact hc' x hxy.symm (by omega)
          · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
            have h1 := h.inj.ne hxv
            have h2 := h.inj.ne hyv
            exact hk x y (by omega) (by omega) hxy
      · push Not at hv
        refine ⟨k, fun x y hx hy hxy => hk x y ?_ ?_ hxy⟩
        · have := hv x; omega
        · have := hv y; omega
  obtain ⟨k, hk⟩ := key (M + 1)
  exact ⟨k, fun v w => hk v w (by omega) (by omega)⟩

/-- Labels: a colour and a set of colours. -/
abbrev Lab (t : ℕ) : Type := Fin (t + 1) × (Fin (t + 1) → Bool)

theorem WidthLE.exists_forest {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (hG : WidthLE G t) : ∃ (p : V → Option V) (rk : V → ℕ) (l : V → Lab t),
      (∀ v w, p v = some w → rk v < rk w) ∧ forestGraph p l = G := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x⟩⟩
  · exact ⟨fun v => none, fun _ => 0, fun v => (hV.false v).elim, fun v => (hV.false v).elim,
      by ext v; exact (hV.false v).elim⟩
  have : Nonempty V := ⟨x⟩
  obtain ⟨H, f, hle, hf, -⟩ := hG.exists_elim x
  obtain ⟨r, par, hr, hpar, hlater⟩ := hf.exists_par
  obtain ⟨k, hk⟩ := hf.coloring
  let p : V → Option V := fun v => if v = r then none else some (par v)
  let l : V → Lab t := fun v => (k v, fun c => decide (∃ w ∈ Elim.later H f v, G.Adj v w ∧ k w = c))
  have hp : ∀ v, v ≠ r → p v = some (par v) := fun v h => ite_eq_right h
  have key : ∀ (n : ℕ) (v w : V), f r - f v = n → w ∈ Elim.later H f v → NA p k (k w) v w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v w hn hw
      have hvr : v ≠ r := by
        rintro rfl
        exact absurd hw.2 (not_lt.2 (hr w))
      rcases hlater v w hw with rfl | hw'
      · exact .here (hp v hvr) rfl
      · refine .up (hp v hvr) (hk _ _ hw'.1) (ih (f r - f (par v)) ?_ _ _ rfl hw')
        have := hpar v hvr
        have := hr (par v)
        omega
  have hrk : ∀ v w, p v = some w → f v < f w := by
    intro v w h
    by_cases hv : v = r
    · simp [p, hv] at h
    · rw [hp v hv] at h
      rw [← Option.some_injective _ h]
      exact hpar v hv
  refine ⟨p, f, l, hrk, ?_⟩
  have h1 : ∀ v w, (∃ c, (l v).2 c = true ∧ NA p (fun v => (l v).1) c v w) ↔
      G.Adj v w ∧ f v < f w := by
    intro v w
    constructor
    · rintro ⟨c, hc, hn⟩
      obtain ⟨u, hu, hu', rfl⟩ := of_decide_eq_true hc
      have := (key _ v u rfl hu).unique hn
      subst this
      exact ⟨hu', hu.2⟩
    · rintro ⟨h2, h3⟩
      exact ⟨k w, decide_eq_true ⟨w, ⟨hle h2, h3⟩, h2, rfl⟩, key _ v w rfl ⟨hle h2, h3⟩⟩
  ext v w
  rw [forestGraph, SimpleGraph.fromRel_adj, h1, h1]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h.1
    · exact h.1.symm
  · intro h
    refine ⟨G.ne_of_adj h, ?_⟩
    rcases lt_or_gt_of_ne (hf.inj.ne (G.ne_of_adj h)) with h' | h'
    · exact .inl ⟨h, h'⟩
    · exact .inr ⟨h.symm, h'⟩

/-- **[Lemma 3(a)]** -/
theorem expCount (t : ℕ) : ExpCount (widthClass t) := by
  classical
  let B := Fintype.card (Lab t) + 1
  refine ⟨B ^ 3, fun n => ?_⟩
  have h1 : ∀ c : GCl (widthClass t) n, ∃ b : {b : BT (Lab t) // b.size = n},
      Nonempty (c.out.1 ≃g forestGraph b.1.par b.1.lab) := by
    intro c
    obtain ⟨p, rk, l, hrk, hG⟩ := WidthLE.exists_forest c.out.2
    obtain ⟨b, e, hp, hl⟩ := BT.exists_bt n (Fin n) p rk l hrk (by simp)
    refine ⟨⟨b, ?_⟩, ?_⟩
    · rw [← BT.card_pos, ← Nat.card_congr e]; simp
    · have := forestGraph_iso e hp hl
      rwa [hG] at this
  choose F hF using h1
  have hinj : Function.Injective F := by
    intro c c' h
    have h2 := hF c'
    rw [← h] at h2
    exact Quotient.out_equiv_out.1 ⟨(hF c).some.trans h2.some.symm⟩
  obtain ⟨hfin, hcard⟩ := BT.card_size (L := Lab t) n
  refine ⟨Finite.of_injective F hinj, (Nat.card_le_card_of_injective F hinj).trans ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton {b : BT (Lab t) // b.size = 0} :=
      ⟨fun a b => Subtype.ext ((a.1.eq_nil_of_size a.2).trans (b.1.eq_nil_of_size b.2).symm)⟩
    rw [pow_zero]
    exact Finite.card_le_one_iff_subsingleton.2 this
  · refine hcard.trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

end BTW
