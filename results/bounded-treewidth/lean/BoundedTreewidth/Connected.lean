import BoundedTreewidth.Multi
import BoundedTreewidth.Crit

/-!
# Graphs as multisets of connected graphs

The isomorphism classes of graphs with `n` vertices in a class closed under disjoint unions
correspond to the multisets of isomorphism classes of connected graphs with `n` vertices in total.
-/

namespace BTW

open Filter Topology
open scoped ENNReal

variable {𝒢 : GClass}

/-- Connected graphs of the class on `Fin d` up to isomorphism. -/
instance connSetoid (𝒢 : GClass) (d : ℕ) :
    Setoid {G : SimpleGraph (Fin d) // 𝒢.mem G ∧ G.Connected} where
  r x y := Nonempty (x.1 ≃g y.1)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

abbrev CCl (𝒢 : GClass) (d : ℕ) : Type := Quotient (connSetoid 𝒢 d)

/-- Connected graphs of the class up to isomorphism. -/
abbrev CT (𝒢 : GClass) : Type := Σ d, CCl 𝒢 d

/-- The class of a connected graph. -/
theorem exists_cls {V : Type} [Finite V] (G : SimpleGraph V) (hG : 𝒢.mem G) (hc : G.Connected) :
    ∃ x : CT 𝒢, x.1 = Nat.card V ∧ Nonempty (G ≃g x.2.out.1) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let Φ : G ≃g G.comap e.symm := (SimpleGraph.Iso.comap e.symm G).symm
  let y : {G : SimpleGraph (Fin (Nat.card V)) // 𝒢.mem G ∧ G.Connected} :=
    ⟨G.comap e.symm, 𝒢.of_embed e.symm.toEmbedding (fun _ _ h => h) hG, Φ.connected_iff.1 hc⟩
  obtain ⟨ψ⟩ : y ≈ (Quotient.mk _ y : CCl 𝒢 _).out := Setoid.symm (Quotient.mk_out y)
  exact ⟨⟨_, Quotient.mk _ y⟩, rfl, ⟨Φ.trans ψ⟩⟩

theorem CT.ext_iso {x y : CT 𝒢} (h : Nonempty (x.2.out.1 ≃g y.2.out.1)) : x = y := by
  obtain ⟨d, x⟩ := x
  obtain ⟨d', y⟩ := y
  obtain ⟨φ⟩ := h
  obtain rfl : d = d' := by simpa using Fintype.card_congr φ.toEquiv
  rw [Quotient.out_equiv_out.1 (show x.out ≈ y.out from ⟨φ⟩)]

theorem comp_mem {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒢.mem G)
    (c : G.ConnectedComponent) : 𝒢.mem (G.induce c.supp) :=
  𝒢.of_embed (Function.Embedding.subtype _) (fun _ _ h => h) hG

/-- The class of a component. -/
noncomputable def ccls {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒢.mem G)
    (c : G.ConnectedComponent) : CT 𝒢 :=
  (exists_cls (G.induce c.supp) (comp_mem hG c) c.connected_toSimpleGraph).choose

theorem ccls_card {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒢.mem G)
    (c : G.ConnectedComponent) : (ccls hG c).1 = Nat.card c.supp :=
  (exists_cls (G.induce c.supp) (comp_mem hG c) c.connected_toSimpleGraph).choose_spec.1

theorem ccls_iso {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒢.mem G)
    (c : G.ConnectedComponent) : Nonempty (G.induce c.supp ≃g (ccls hG c).2.out.1) :=
  (exists_cls (G.induce c.supp) (comp_mem hG c) c.connected_toSimpleGraph).choose_spec.2

theorem ccls_eq {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒢.mem G)
    {c : G.ConnectedComponent} {x : CT 𝒢} (h : Nonempty (G.induce c.supp ≃g x.2.out.1)) :
    ccls hG c = x :=
  CT.ext_iso ⟨(ccls_iso hG c).some.symm.trans h.some⟩

open Classical in
/-- The multiset of the classes of the components. -/
noncomputable def comps {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒢.mem G) :
    Multiset (CT 𝒢) :=
  letI := Fintype.ofFinite G.ConnectedComponent
  (Finset.univ : Finset G.ConnectedComponent).val.map (ccls hG)

theorem comps_eq {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒢.mem G) {ι : Type} [Fintype ι]
    (ε : ι ≃ G.ConnectedComponent) (y : ι → CT 𝒢)
    (h : ∀ i, Nonempty (G.induce (ε i).supp ≃g (y i).2.out.1)) :
    comps hG = (Finset.univ : Finset ι).val.map y := by
  classical
  let := Fintype.ofFinite G.ConnectedComponent
  rw [comps, ← Multiset.map_univ_val_equiv ε, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => ccls_eq hG (h i)

theorem comps_iso {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : 𝒢.mem G) (hH : 𝒢.mem H) : comps hG = comps hH ↔ Nonempty (G ≃g H) := by
  classical
  let := Fintype.ofFinite G.ConnectedComponent
  let := Fintype.ofFinite H.ConnectedComponent
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_equiv_of_map_eq (f := ccls hG) (g := ccls hH) h
    refine iso_of_components σ fun c => ((ccls_iso hG c).some.trans ?_)
    rw [← hσ]
    exact (ccls_iso hH _).some.symm
  · rintro ⟨φ⟩
    refine comps_eq hG φ.connectedComponentEquiv.symm _ fun c => ?_
    suffices hv : ∀ v, v ∈ (φ.connectedComponentEquiv.symm c).supp ↔ φ v ∈ c.supp from
      let ψ : G.induce (φ.connectedComponentEquiv.symm c).supp ≃g H.induce c.supp :=
        ⟨φ.toEquiv.subtypeEquiv hv, fun {a b} => φ.map_adj_iff⟩
      ⟨ψ.trans (ccls_iso hH c).some⟩
    intro v
    change G.connectedComponentMk v = φ.connectedComponentEquiv.symm c ↔
      H.connectedComponentMk (φ v) = c
    rw [Equiv.eq_symm_apply]
    rfl

theorem comps_size {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒢.mem G) :
    wtot Sigma.fst (comps hG) = Nat.card V := by
  classical
  let := Fintype.ofFinite G.ConnectedComponent
  rw [wtot, comps, Multiset.map_map]
  change ∑ c, (ccls hG c).1 = _
  simp only [ccls_card]
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)

/-- A multiset is the multiset of components of a disjoint union. -/
theorem exists_graph_of_comps (h : 𝒢.Stars) (M : Multiset (CT 𝒢)) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (hG : 𝒢.mem G), comps hG = M := by
  classical
  obtain ⟨l, rfl⟩ := Quot.exists_rep M
  let y : Fin l.length → CT 𝒢 := l.get
  have hy : (Finset.univ : Finset (Fin l.length)).val.map y = Quot.mk _ l := by
    change ((List.finRange l.length).map l.get : Multiset (CT 𝒢)) = (l : Multiset (CT 𝒢))
    rw [List.map_get_finRange]
  -- shift, so that every vertex set is `Fin (s + 1)`
  have h1 : ∀ i, ∃ z : RG 𝒢, Nonempty (z.G ≃g (y i).2.out.1) := fun i => by
    have hc := (y i).2.out.2
    obtain ⟨b⟩ := hc.2.nonempty
    obtain ⟨z, -, Φ, -⟩ := exists_mrg hc.1 hc.2 b b
    exact ⟨z.toRG, ⟨Φ.symm⟩⟩
  choose z hz using h1
  let J : SimpleGraph (Fin l.length) := ⊥
  let G := attach J (fun i => (z i).n) fun i => (z i).G
  have hG : 𝒢.mem G := 𝒢.attach_mem _ _ _
    (𝒢.of_embed ⟨some, Option.some_injective _⟩ (fun _ _ h => h.elim) (h l.length)) fun i => (z i).mem
  refine ⟨_, inferInstance, G, hG, ?_⟩
  have hadj : ∀ {x x'}, G.Adj x x' → x.1 = x'.1 := by
    rintro _ _ (h | h)
    · rfl
    · exact h.elim
  have hreach : ∀ {x x'}, G.Reachable x x' → x.1 = x'.1 := by
    rintro x x' ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  have hin : ∀ i j, G.Reachable ⟨i, j⟩ ⟨i, 0⟩ := fun i j => by
    let f : (z i).G →g G := ⟨fun j => ⟨i, j⟩, fun h => .color h⟩
    exact ((z i).conn.preconnected j 0).map f
  let f : Fin l.length → G.ConnectedComponent := fun i => G.connectedComponentMk ⟨i, 0⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i i' h => hreach (SimpleGraph.ConnectedComponent.exact h), fun c => ?_⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h x => exact ⟨x.1, SimpleGraph.ConnectedComponent.sound (hin x.1 x.2).symm⟩
  rw [comps_eq hG (Equiv.ofBijective f hf) y fun i => ?_, hy]
  let g : Fin ((z i).n + 1) → (Equiv.ofBijective f hf i).supp := fun j =>
    ⟨⟨i, j⟩, SimpleGraph.ConnectedComponent.sound (hin i j)⟩
  suffices hg : Function.Bijective g from
    let ψ : (z i).G ≃g G.induce (Equiv.ofBijective f hf i).supp :=
      ⟨Equiv.ofBijective g hg, fun {a b} => attach_fiber⟩
    ⟨ψ.symm.trans (hz i).some⟩
  refine ⟨fun j j' h => ?_, ?_⟩
  · exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨i', j⟩, hj⟩
    obtain rfl : i' = i := hreach (SimpleGraph.ConnectedComponent.exact hj)
    exact ⟨j, rfl⟩

/-- Graphs with `n` vertices correspond to multisets of total size `n`. -/
theorem card_multisets (h : 𝒢.Stars) (n : ℕ) :
    Nonempty (GCl 𝒢 n ≃ {M : Multiset (CT 𝒢) // wtot Sigma.fst M = n}) := by
  let F : GCl 𝒢 n → {M : Multiset (CT 𝒢) // wtot Sigma.fst M = n} :=
    Quotient.lift (fun G => ⟨comps G.2, (comps_size G.2).trans (by simp)⟩) fun G H h =>
      Subtype.ext ((comps_iso G.2 H.2).2 h)
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro x y
    induction x using Quotient.inductionOn with | h G => ?_
    induction y using Quotient.inductionOn with | h H => ?_
    exact fun h => Quotient.sound ((comps_iso G.2 H.2).1 (congrArg Subtype.val h))
  · rintro ⟨M, hM⟩
    obtain ⟨V, _, G, hG, rfl⟩ := exists_graph_of_comps h M
    have hn : Nat.card V = n := (comps_size hG).symm.trans hM
    let e : V ≃ Fin n := Finite.equivFinOfCardEq hn
    let Φ : G ≃g G.comap e.symm := (SimpleGraph.Iso.comap e.symm G).symm
    have hG' : 𝒢.mem (G.comap e.symm) := 𝒢.of_embed e.symm.toEmbedding (fun _ _ h => h) hG
    exact ⟨Quotient.mk _ ⟨_, hG'⟩, Subtype.ext ((comps_iso hG' hG).2 ⟨Φ.symm⟩)⟩

/-- **[Theorem 1(b)]** The count of the connected graphs follows from the count of all graphs, with
the same growth constant. -/
theorem connected_of_all (h : 𝒢.Stars) (hfin : ∀ n, Finite (GCl 𝒢 n)) {K γ : ℝ} (hK : 0 < K)
    (hγ : 1 < γ)
    (hlim : Tendsto (fun n : ℕ => (Nat.card (GCl 𝒢 n) : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n))
      atTop (𝓝 K)) :
    ∃ K' : ℝ, 0 < K' ∧
      Tendsto (fun n : ℕ => (Nat.card (CCl 𝒢 n) : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n)) atTop
        (𝓝 K') := by
  classical
  have hE := fun n => (card_multisets h n).some
  -- a connected graph is a graph
  let j : ∀ n, CCl 𝒢 n → GCl 𝒢 n := fun n =>
    Quotient.lift (fun G => Quotient.mk _ ⟨G.1, G.2.1⟩) fun _ _ h => Quotient.sound h
  have hj : ∀ n, Function.Injective (j n) := fun n x y => by
    induction x using Quotient.inductionOn with | h G => ?_
    induction y using Quotient.inductionOn with | h H => ?_
    intro h
    have h1 : (⟨G.1, G.2.1⟩ : {G : SimpleGraph (Fin n) // 𝒢.mem G}) ≈ ⟨H.1, H.2.1⟩ :=
      Quotient.exact h
    exact Quotient.sound h1
  have hcf : ∀ n, Finite (CCl 𝒢 n) := fun n => have := hfin n; Finite.of_injective _ (hj n)
  have hfib : ∀ d, Nonempty (CCl 𝒢 d ≃ {x : CT 𝒢 // x.1 = d}) := fun d =>
    ⟨(Equiv.sigmaSubtype d).symm⟩
  refine transfer (c := fun n => Nat.card (CCl 𝒢 n)) (g := fun n => Nat.card (GCl 𝒢 n)) ?_
    (fun n => have := hfin n; Nat.card_le_card_of_injective _ (hj n)) ?_ hK hγ hlim
  · have : Unique (GCl 𝒢 0) :=
      { default := Quotient.mk _ ⟨⊥, 𝒢.of_embed ⟨fun _ => none, fun a => a.elim0⟩
          (fun _ _ h => h.elim) (h 0)⟩
        uniq := fun x => by
          induction x using Quotient.inductionOn with
          | h G => exact congrArg _ (Subtype.ext (Subsingleton.elim _ _)) }
    exact Nat.card_unique
  · refine multiset_identity (T := CT 𝒢) Sigma.fst (fun d => ?_) (fun n => ?_) ?_
    · have := hcf d
      exact ⟨Finite.of_equiv _ (hfib d).some, (Nat.card_congr (hfib d).some).symm⟩
    · have := hfin n
      exact ⟨Finite.of_equiv _ (hE n), (Nat.card_congr (hE n)).symm⟩
    · rintro ⟨d, x⟩
      obtain ⟨b⟩ := x.out.2.2.nonempty
      exact b.pos

end BTW
