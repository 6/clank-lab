import BoundedTreewidth.Published
import BoundedTreewidth.Crit
import BoundedTreewidth.CutUnl

/-!
# Bounded tree-width is a block-stable class
-/

namespace BTW

open Published

variable {t : ℕ}

/-- Two parts that share only the vertex `w` (or nothing, when `w` is any vertex of the second). -/
theorem width_glue {V : Type} [Finite V] {G : SimpleGraph V} (S T : Set V) (w : V) (hwT : w ∈ T)
    (hwS : w ∈ S) (hST : ∀ v, v ∈ S ∨ v ∈ T) (hi : ∀ v, v ∈ S → v ∈ T → v = w)
    (he : ∀ u v, G.Adj u v → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T))
    (h1 : WidthLE (G.induce S) t) (h2 : WidthLE (G.induce T) t) (h0 : WidthLE (⊥ : SimpleGraph
      (Fin 1)) t) : WidthLE G t := by
  classical
  -- number `T` so that `w` is the vertex `0`
  obtain ⟨n, hn⟩ : ∃ n, Nat.card T = n + 1 :=
    ⟨Nat.card T - 1, by have : Nonempty T := ⟨⟨w, hwT⟩⟩; have := Nat.card_pos (α := T); omega⟩
  let e₀ : T ≃ Fin (n + 1) := Finite.equivFinOfCardEq hn
  let e : T ≃ Fin (n + 1) := e₀.trans (Equiv.swap (e₀ ⟨w, hwT⟩) 0)
  have hew : e ⟨w, hwT⟩ = 0 := by simp [e]
  let s : S → ℕ := fun a => if a.1 = w then n else 0
  let c : ∀ a, SimpleGraph (Fin (s a + 1)) := fun a =>
    if h : a.1 = w then (G.induce T).comap (fun i => e.symm (i.cast (by simp [s, h]))) else ⊥
  have hc : ∀ a, WidthLE (c a) t := by
    intro a
    by_cases h : a.1 = w
    · simp only [c, h, dite_true]
      refine h2.of_embed ⟨fun i => e.symm (i.cast (by simp [s, h])), fun i j hij => ?_⟩
        (fun _ _ h => h)
      exact Fin.ext (congrArg Fin.val (e.symm.injective hij) : _)
    · simp only [c, h, dite_false]
      refine h0.of_embed ⟨fun i => i.cast (by simp [s, h]), fun i j hij => ?_⟩ (fun _ _ h => h.elim)
      exact Fin.ext (congrArg Fin.val hij : _)
  have hsw : s ⟨w, hwS⟩ = n := by simp [s]
  let F : V → Σ a, Fin (s a + 1) := fun v =>
    if h : v ∈ S then ⟨⟨v, h⟩, 0⟩ else
      ⟨⟨w, hwS⟩, (e ⟨v, (hST v).resolve_left h⟩).cast (by rw [hsw])⟩
  have hFS : ∀ v (h : v ∈ S), F v = ⟨⟨v, h⟩, 0⟩ := fun v h => by simp only [F, h, dite_true]
  have hFT : ∀ v (h : v ∈ T), F v = ⟨⟨w, hwS⟩, (e ⟨v, h⟩).cast (by rw [hsw])⟩ := fun v h => by
    by_cases hS : v ∈ S
    · obtain rfl := hi v hS h
      rw [hFS _ hS, hew]; rfl
    · simp only [F, hS, dite_false]
  refine (WidthLE.attach (J := G.induce S) (s := s) (c := c) h1 hc).of_embed ⟨F, ?_⟩ ?_
  · intro u v huv
    rcases hST u with hu | hu <;> rcases hST v with hv | hv
    · rw [hFS _ hu, hFS _ hv] at huv
      exact congrArg Subtype.val (Sigma.mk.inj huv).1
    · by_cases hv' : v ∈ S
      · rw [hFS _ hu, hFS _ hv'] at huv
        exact congrArg Subtype.val (Sigma.mk.inj huv).1
      · rw [hFS _ hu, hFT _ hv] at huv
        have h1 : u = w := congrArg Subtype.val (Sigma.mk.inj huv).1
        subst h1
        have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj huv).2)
        have h3 : e ⟨v, hv⟩ = e ⟨u, hwT⟩ := by rw [hew]; exact Fin.ext h2.symm
        exact (congrArg Subtype.val (e.injective h3)).symm
    · by_cases hu' : u ∈ S
      · rw [hFS _ hu', hFS _ hv] at huv
        exact congrArg Subtype.val (Sigma.mk.inj huv).1
      · rw [hFT _ hu, hFS _ hv] at huv
        have h1 : w = v := congrArg Subtype.val (Sigma.mk.inj huv).1
        subst h1
        have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj huv).2)
        have h3 : e ⟨u, hu⟩ = e ⟨w, hwT⟩ := by rw [hew]; exact Fin.ext h2
        exact congrArg Subtype.val (e.injective h3)
    · rw [hFT _ hu, hFT _ hv] at huv
      have h2 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj huv).2)
      exact congrArg Subtype.val (e.injective (Fin.ext h2))
  · intro u v huv
    change (attach (G.induce S) s c).Adj (F u) (F v)
    rcases he u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hFS _ hu, hFS _ hv]
      exact attach_rt.2 huv
    · rw [hFT _ hu, hFT _ hv]
      refine attach_fiber.2 ?_
      simp only [c, dite_true]
      change G.Adj (e.symm _).1 (e.symm _).1
      simpa using huv

/-- A graph all of whose 2-connected induced subgraphs have small width has small width. -/
theorem width_of_blocks (ht : 1 ≤ t) : ∀ (n : ℕ) {V : Type} [Finite V] (G : SimpleGraph V),
    Nat.card V ≤ n → (∀ S : Set V, IsBlock (G.induce S) → WidthLE (G.induce S) t) →
    WidthLE G t := by
  classical
  have h0 : WidthLE (⊥ : SimpleGraph (Fin 1)) t := (stars ht).single
  intro n
  induction n with
  | zero =>
    intro V _ G hn _
    have : IsEmpty V := (Nat.card_eq_zero.1 (Nat.le_zero.1 hn)).resolve_right
      (fun h => h.not_finite ‹_›)
    exact h0.of_embed ⟨fun v => (this.false v).elim, fun v => (this.false v).elim⟩
      fun v => (this.false v).elim
  | succ n ih =>
    intro V _ G hn hG
    have hsub : ∀ T : Set V, T ≠ Set.univ → WidthLE (G.induce T) t := by
      intro T hT
      refine ih (G.induce T) ?_ fun S hS => ?_
      · have : Nat.card T < Nat.card V := by
          have h := Set.ncard_lt_ncard (Set.ssubset_univ_iff.2 hT) (Set.toFinite _)
          rwa [Set.ncard_univ] at h
        omega
      · let φ : (G.induce T).induce S ≃g G.induce (Subtype.val '' S) :=
          ⟨(Equiv.Set.image _ S Subtype.val_injective), Iff.rfl⟩
        exact (hG _ (isBlock_iso φ hS)).of_embed φ.toEquiv.toEmbedding
          fun _ _ h => φ.map_adj_iff.2 h
    by_cases hblock : IsBlock G
    · let φ : G ≃g G.induce Set.univ := SimpleGraph.induceUnivIso G |>.symm
      exact (hG _ (isBlock_iso φ hblock)).of_embed φ.toEquiv.toEmbedding
        fun _ _ h => φ.map_adj_iff.2 h
    rcases subsingleton_or_nontrivial V with hs | hnt
    · exact h0.of_embed ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
        fun a b h => (h.ne (Subsingleton.elim a b)).elim
    by_cases h2 : ∃ x y : V, ∀ v, v = x ∨ v = y
    · obtain ⟨x, y, hxy⟩ := h2
      refine (star_width 1 ht).of_embed ⟨fun v => if v = x then none else some 0, ?_⟩ ?_
      · intro a b hab
        by_cases ha : a = x <;> by_cases hb : b = x <;> simp only [ha, hb, ite_true, ite_false] at hab
        · rw [ha, hb]
        · cases hab
        · cases hab
        · rw [(hxy a).resolve_left ha, (hxy b).resolve_left hb]
      · intro a b hab
        change (star 1).Adj (if a = x then none else some 0) (if b = x then none else some 0)
        by_cases ha : a = x <;> by_cases hb : b = x <;> simp only [ha, hb, ite_true, ite_false]
        · exact (hab.ne (ha.trans hb.symm)).elim
        · exact .inl ⟨rfl, Option.some_ne_none _⟩
        · exact .inr ⟨Option.some_ne_none _, rfl⟩
        · exact (hab.ne (((hxy a).resolve_left ha).trans ((hxy b).resolve_left hb).symm)).elim
    push Not at h2
    -- a vertex `w` and a proper nonempty set `D` without `w` closed under steps avoiding `w`
    obtain ⟨w, D, x, y, hwD, hxD, hyD, hyw, hD⟩ : ∃ (w : V) (D : Set V) (x y : V), w ∉ D ∧ x ∈ D ∧
        y ∉ D ∧ y ≠ w ∧ ∀ u v, u ∈ D → G.Adj u v → v = w ∨ v ∈ D := by
      by_cases hc : G.Connected
      · obtain ⟨w, hw⟩ : ∃ w, ¬ (G.induce {w}ᶜ).Preconnected := by
          by_contra h
          push Not at h
          exact hblock ⟨hnt, hc, h⟩
        unfold SimpleGraph.Preconnected at hw
        push Not at hw
        obtain ⟨x, y, hxy⟩ := hw
        refine ⟨w, {v | ∃ h : v ≠ w, (G.induce {w}ᶜ).Reachable x ⟨v, h⟩}, x, y, ?_, ?_, ?_, y.2, ?_⟩
        · rintro ⟨h, -⟩; exact h rfl
        · exact ⟨x.2, .refl _⟩
        · rintro ⟨_, h⟩; exact hxy h
        · rintro u v ⟨h, h'⟩ huv
          by_cases hv : v = w
          · exact .inl hv
          · exact .inr ⟨hv, h'.trans (SimpleGraph.Adj.reachable (show (G.induce {w}ᶜ).Adj ⟨u, h⟩
              ⟨v, hv⟩ from huv))⟩
      · have : ∃ x y, ¬ G.Reachable x y := by
          by_contra h
          push Not at h
          have : Nonempty V := inferInstance
          exact hc { preconnected := h, nonempty := this }
        obtain ⟨x, y, hxy⟩ := this
        obtain ⟨z, hzx, hzy⟩ := h2 x y
        by_cases hz : G.Reachable x z
        · exact ⟨x, {v | ¬ G.Reachable x v}, y, z, fun h => h (.refl _), hxy, fun h => h hz, hzx,
            fun u v hu huv => .inr fun h => hu (h.trans huv.symm.reachable)⟩
        · exact ⟨y, {v | G.Reachable x v}, x, z, hxy, .refl _, hz, hzy,
            fun u v hu huv => .inr (SimpleGraph.Reachable.trans hu huv.reachable)⟩
    refine width_glue (D ∪ {w}) Dᶜ w hwD (.inr rfl) (fun v => ?_) (fun v h1 h2 => ?_)
      (fun u v huv => ?_) (hsub _ fun h => ?_) (hsub _ fun h => ?_) h0
    · by_cases h : v ∈ D
      · exact .inl (.inl h)
      · exact .inr h
    · exact h1.resolve_left h2
    · by_cases h1 : u ∈ D
      · exact .inl ⟨.inl h1, (hD _ _ h1 huv).elim (fun h => .inr h) fun h => .inl h⟩
      · by_cases h2 : v ∈ D
        · exact .inl ⟨(hD _ _ h2 huv.symm).elim (fun h => .inr h) fun h => .inl h, .inl h2⟩
        · exact .inr ⟨h1, h2⟩
    · have : y ∈ D ∪ {w} := h ▸ Set.mem_univ y
      exact this.elim hyD hyw
    · exact (h ▸ Set.mem_univ x : x ∈ Dᶜ) hxD

/-- The class of graphs of tree-width at most `t`. -/
def widthG (t : ℕ) : GraphClass := fun _ G => WidthLE G t

theorem blockStable (ht : 1 ≤ t) : BlockStable (widthG t) where
  iso := by
    rintro V W G H ⟨φ⟩ ⟨n, T, bag, h⟩
    have : Finite V := by
      have : Finite (⋃ i, (bag i : Set V)) := Set.Finite.to_subtype
        (Set.finite_iUnion fun i => (bag i).finite_toSet)
      exact Finite.of_injective (fun v : V => (⟨v, Set.mem_iUnion.2 (h.2.1 v)⟩ :
        (⋃ i, (bag i : Set V)))) fun a b h => congrArg Subtype.val h
    have : Finite W := Finite.of_equiv V φ.toEquiv
    exact WidthLE.of_embed φ.symm.toEquiv.toEmbedding (fun _ _ h => φ.symm.map_adj_iff.2 h)
      ⟨n, T, bag, h⟩
  link := by
    refine (star_width 1 ht).of_embed ⟨fun i : Fin 2 => if i = 0 then none else some 0, ?_⟩ ?_
    · intro a b; fin_cases a <;> fin_cases b <;> simp
    · intro a b h
      fin_cases a <;> fin_cases b
      · exact absurd rfl h
      · exact .inl ⟨rfl, Option.some_ne_none _⟩
      · exact .inr ⟨Option.some_ne_none _, rfl⟩
      · exact absurd rfl h
  blocks := by
    intro V _ G
    refine ⟨fun h S _ => h.of_embed (Function.Embedding.subtype _) fun _ _ h => h, fun h => ?_⟩
    refine width_of_blocks ht _ G le_rfl fun S hS => ?_
    -- enlarge `S` to a block
    obtain ⟨S', hSS, hS'⟩ := (Set.toFinite {S : Set V | IsBlock (G.induce S)}).exists_le_maximal hS
    exact (h S' hS').of_embed (Set.embeddingOfSubset _ _ hSS) fun _ _ h => h

end BTW
