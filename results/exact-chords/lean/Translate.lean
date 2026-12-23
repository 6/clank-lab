import Bound
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! From vertex lists to Mathlib's walks, cycles, chromatic number and clique number. -/
namespace ExactChords
open Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The chords of a closed walk: edges of `G` with both ends on the walk that the walk does not
use. -/
def chords {v : V} (p : G.Walk v v) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ (∀ x ∈ e, x ∈ p.support) ∧ e ∉ p.edges}

theorem edges_within (l : List V) (h : l.Nodup) :
    {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ l}.Finite ∧
      {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ l}.ncard = E G l := by
  induction l with
  | nil =>
    have : {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ ([] : List V)} = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun _ h => absurd (h a (by simp)) (by simp)
    rw [this]; simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    obtain ⟨f1, f2⟩ := ih h2
    set T : Finset V := (l.filter fun b => decide (G.Adj a b)).toFinset with hT
    have hTc : T.card = X G [a] l := by
      rw [hT, List.toFinset_card_of_nodup (h2.filter _), X_count, List.countP_eq_length_filter]
    have hun : {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ a :: l} =
        ((T.image fun b => s(a, b) : Finset (Sym2 V)) : Set (Sym2 V)) ∪
          {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ l} := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
          forall_eq, List.mem_cons, Set.mem_union, Finset.coe_image, Set.mem_image, hT,
          List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Sym2.eq_iff]
        constructor
        · rintro ⟨hxy, rfl | hx, rfl | hy⟩
          · exact absurd hxy (G.loopless.irrefl _)
          · exact Or.inl ⟨y, ⟨hy, hxy⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨x, ⟨hx, hxy.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact Or.inr ⟨hxy, hx, hy⟩
        · rintro (⟨b, ⟨hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hxy, hx, hy⟩)
          · exact ⟨hab, Or.inl rfl, Or.inr hb⟩
          · exact ⟨hab.symm, Or.inr hb, Or.inl rfl⟩
          · exact ⟨hxy, Or.inr hx, Or.inr hy⟩
    have hd : Disjoint ((T.image fun b => s(a, b) : Finset (Sym2 V)) : Set (Sym2 V))
        {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ l} := by
      rw [Set.disjoint_left]
      rintro e he ⟨-, h3⟩
      simp only [Finset.coe_image, Set.mem_image] at he
      obtain ⟨b, -, rfl⟩ := he
      exact h1 (h3 a (by simp))
    rw [hun]
    refine ⟨(Finset.finite_toSet _).union f1, ?_⟩
    rw [Set.ncard_union_eq hd (Finset.finite_toSet _) f1, f2, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (fun x y h => by
        rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1), hTc, E_cons]

theorem walk_of_hasCyc {k : ℕ} (h : HasCyc G k) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ (chords p).ncard = k := by
  obtain ⟨c, h1, ⟨h2, h3⟩, h4, h5⟩ := h
  match c, h1 with
  | a :: b :: d :: l, _ =>
    set c := a :: b :: d :: l with hc
    have hne : c ≠ [] := by simp [hc]
    let p := SimpleGraph.Walk.ofSupport c hne h2
    have hs : p.support = c := SimpleGraph.Walk.support_ofSupport hne h2
    have hadj : G.Adj (c.getLast hne) (c.head hne) :=
      h4 _ (List.head?_eq_some_head hne) _ (List.getLast?_eq_some_getLast hne)
    have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (by rw [hs]; exact h3)
    have hedge : s(c.getLast hne, c.head hne) ∉ p.edges := by
      let q := SimpleGraph.Walk.ofSupport (b :: d :: l) (by simp) h2.of_cons
      have hq : q.support = b :: d :: l := SimpleGraph.Walk.support_ofSupport _ _
      have hpe : p.edges = s(a, b) :: q.edges := rfl
      have hlast : c.getLast hne ∈ d :: l := by simp [hc]
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 h3
      rw [hpe, List.mem_cons, not_or]
      constructor
      · intro e
        rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, -⟩
        · exact n1 (e1 ▸ List.mem_cons_of_mem _ hlast)
        · exact (List.nodup_cons.1 n2).1 (e1 ▸ hlast)
      · intro e
        have := q.snd_mem_support_of_mem_edges e
        rw [hq] at this
        exact n1 this
    have hcyc : (SimpleGraph.Walk.cons hadj p).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff p hadj).2 ⟨hp, hedge⟩
    refine ⟨_, SimpleGraph.Walk.cons hadj p, hcyc, ?_⟩
    have hsup : ∀ x, x ∈ (SimpleGraph.Walk.cons hadj p).support ↔ x ∈ c := by
      intro x
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, hs]
      exact ⟨fun h => h.elim (fun e => e ▸ List.getLast_mem hne) id, Or.inr⟩
    obtain ⟨f1, f2⟩ := edges_within (G := G) c h3
    have hset : chords (SimpleGraph.Walk.cons hadj p) = {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ c} \
        ((SimpleGraph.Walk.cons hadj p).edges.toFinset : Set (Sym2 V)) := by
      ext e
      simp only [chords, hsup, Set.mem_ofPred_eq, Set.mem_sdiff, List.coe_toFinset]
      tauto
    have hsub : ((SimpleGraph.Walk.cons hadj p).edges.toFinset : Set (Sym2 V)) ⊆
        {e | e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ c} := by
      intro e he
      rw [List.coe_toFinset] at he
      refine ⟨SimpleGraph.Walk.edges_subset_edgeSet _ he, fun x hx => (hsup x).1 ?_⟩
      exact SimpleGraph.Walk.mem_support_of_mem_edges he hx
    rw [hset, Set.ncard_sdiff hsub (Finset.finite_toSet _), f2, h5, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hcyc.edges_nodup, SimpleGraph.Walk.length_edges,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_ofSupport]
    simp only [hc, List.length_cons]
    omega

theorem colorable_of_colb {c : ℕ} (h : Colb G Set.univ c) : G.Colorable c := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun v => (⟨f v, h1 v trivial⟩ : Fin c)) ?_⟩
  intro u v huv e
  exact h2 u trivial v trivial huv (by simpa using e)

theorem cliqueFree_succ_cliqueNum [Finite V] : G.CliqueFree (G.cliqueNum + 1) := by
  intro s hs
  have := hs.1.card_le_cliqueNum
  rw [hs.2] at this
  omega

end ExactChords
