import Et0l.Final

/-!
# Wide factors and marks as in the paper

Lemmas 3.4 and 3.5 of the paper, with the common situation in one structure. The first is
`Fam.card_le`. For the second, `lone_card` bounds the number of unmarked slots whose edge also has a
marked slot, and here the same bound is stated for edges.
-/

namespace Et0l

variable {A V G : Type*} [Group G] {φ : A → G} {H P : ℕ} {F : Families φ H P (rk H)}
  {n : ℕ} {x : Port → Fin (n ^ P)} {τ : Tour F n x} {t₀ : ℕ}
  {Γ : System A V} {ts : List (Finset ((A ⊕ V) × List (A ⊕ V)))} {L : List (Seg A V)}

/-- The situation of Lemmas 3.4 and 3.5: a finite generating set closed under inverses, a scale `n`,
words `x` for which no equation with at most `K` factors on each side holds, and a closed walk `τ` as
in (T4), for a radius `t` that (T3) gives. The ranking is `rk H`, in symmetric order. -/
structure Drawn (φ : A → G) (Γ : System A V) (F : Families φ H P (rk H)) (n : ℕ)
    (x : Port → Fin (n ^ P)) (τ : Tour F n x) (t K : ℕ) : Prop where
  gen : IsSymmGen φ
  scale : n ∈ F.scales
  noEq : NoEq Γ F x K
  good : τ.Good t
  radius : Radius F n t

/-- At most 24 disjoint wide factors have the same value. -/
theorem wide {K : ℕ} (h : Drawn φ Γ F n x τ t₀ K) (hK : 1 ≤ K) {z : G} {S : Finset (ℕ × ℕ)}
    (hS : Fam τ z S) : S.card ≤ 24 :=
  hS.card_le h.gen h.scale hK h.noEq h.good h.radius

/-- An intermediate word of a derivation of `W`, with the piece of `W` that each symbol derives by the
remaining tables `ts`. A member `(c, s, s')` of `L` is the symbol `c` with the piece from position `s`
to position `s'`. This is `Layer`, with its first condition written out. -/
structure Pieces (Γ : System A V) (W : List A) (ts : List (Finset ((A ⊕ V) × List (A ⊕ V))))
    (L : List (Seg A V)) : Prop where
  first : ∀ x ∈ L.head?, x.2.1 = 0
  next : L.IsChain fun x y => x.2.2 = y.2.1
  le : ∀ x ∈ L, x.2.1 ≤ x.2.2
  last : (L.getLast?.elim 0 fun x => x.2.2) = W.length
  reach : Reach Γ (L.map Prod.fst)
  valid : ∀ t ∈ ts, t ∈ Γ.tables
  yield : ∀ x ∈ L, Steps ts [x.1] ((slice W x.2.1 x.2.2).map Sum.inl)

theorem segs_of_chain : ∀ {L : List (Seg A V)} {r e : ℕ}, (∀ x ∈ L.head?, x.2.1 = r) →
    (L.IsChain fun x y => x.2.2 = y.2.1) → (∀ x ∈ L, x.2.1 ≤ x.2.2) →
    (L.getLast?.elim r fun x => x.2.2) = e → Segs r L e
  | [], _, _, _, _, _, h => by simpa [Segs] using h
  | (c, s, s') :: L, r, e, h1, h2, h3, h4 => by
    refine ⟨h1 (c, s, s') rfl, h3 (c, s, s') List.mem_cons_self,
      segs_of_chain ?_ h2.tail (fun x hx => h3 x (by simp [hx])) ?_⟩
    · intro x hx
      cases L with
      | nil => simp at hx
      | cons y L =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact ((List.isChain_cons_cons.1 h2).1).symm
    · cases L with
      | nil => simpa using h4
      | cons y L => simpa [List.getLast?_cons_cons, List.getLast?_cons] using h4

theorem Pieces.layer {W : List A} (h : Pieces Γ W ts L) : Layer Γ W ts L :=
  ⟨segs_of_chain h.first h.next h.le h.last, h.reach, h.valid, h.yield⟩

/-- At most `50 q` edges have a marked slot and an unmarked slot. -/
theorem marks [Fintype A] [Fintype V]
    (h : Drawn φ Γ F n x τ t₀ (48 * Fintype.card (A ⊕ V) + 1)) (hΓ : Γ.language = wordProblem φ)
    (hL : Pieces Γ τ.word ts L) :
    {c : Vtx | ∃ s < nn τ.o H, ∃ s' < nn τ.o H, (dt τ.o H s).1 = c ∧ (dt τ.o H s').1 = c ∧
      Marked τ L s ∧ ¬ Marked τ L s'}.encard ≤ (50 * Fintype.card (A ⊕ V) : ℕ) := by
  classical
  have h := lone_card h.gen h.good h.radius h.scale hΓ hL.layer h.noEq
  set S := (Finset.range (nn τ.o H)).filter fun s => Lone τ L s
  have h1 : {c : Vtx | ∃ s < nn τ.o H, ∃ s' < nn τ.o H, (dt τ.o H s).1 = c ∧ (dt τ.o H s').1 = c ∧
      Marked τ L s ∧ ¬ Marked τ L s'} ⊆ (S.image fun s => (dt τ.o H s).1 : Finset Vtx) := by
    rintro c ⟨s, hs, s', hs', h2, h3, h4, h5⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨s', ?_, h3⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hs', h5, s, hs, h2.trans h3.symm, h4⟩
  refine (Set.encard_le_encard h1).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans h

end Et0l

/-- info: 'Et0l.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.wide

/-- info: 'Et0l.marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.marks
