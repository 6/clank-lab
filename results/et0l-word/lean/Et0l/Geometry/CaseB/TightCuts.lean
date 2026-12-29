import Et0l.Geometry.CaseB

/-!
# From cuts as sets of edges to cuts as sets of vertices

`TightCutsInput` speaks about the space spanned by the tight cuts of size at most `n`. The paper uses
all cuts of size at most `n`. In a connected graph every finite cut is a disjoint union of tight cuts
(`sums_cob`): if a side is not connected, it is the union of two parts without edges between them,
and the cut is the disjoint union of the cuts of the parts.
-/

namespace Et0l.Cuts

variable {V : Type*} {X : SimpleGraph V} {A A' : Set V}

theorem mem_cob {u v : V} : s(u, v) ∈ cob X A ↔ X.Adj u v ∧ ¬ (u ∈ A ↔ v ∈ A) := by
  constructor
  · rintro ⟨a, ha, b, hb, hab, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, fun h => hb (h.1 ha)⟩
    · exact ⟨hab.symm, fun h => hb (h.2 ha)⟩
  · rintro ⟨h, hn⟩
    by_cases hu : u ∈ A
    · exact ⟨u, hu, v, fun hv => hn ⟨fun _ => hv, fun _ => hu⟩, h, rfl⟩
    · exact ⟨v, by tauto, u, hu, h.symm, Sym2.eq_swap⟩

theorem cob_compl : cob X Aᶜ = cob X A := by
  ext e; induction e with | _ u v => rw [mem_cob, mem_cob]; simp only [Set.mem_compl_iff]; tauto

theorem cob_empty : cob X ∅ = ∅ := by
  ext e; induction e with | _ u v => rw [mem_cob]; simp

theorem cob_symmDiff : cob X (symmDiff A A') = symmDiff (cob X A) (cob X A') := by
  ext e
  induction e with
  | _ u v => simp only [Set.mem_symmDiff, mem_cob]; tauto

/-- A set that is closed under adjacency is empty or everything. -/
theorem closed_eq (hX : X.Connected) (h : ∀ u v, X.Adj u v → u ∈ A → v ∈ A) : A = ∅ ∨ A = Set.univ := by
  rcases A.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · exact .inl h0
  · refine .inr (Set.eq_univ_of_forall fun v => ?_)
    obtain ⟨w⟩ := hX.preconnected a v
    induction w with
    | nil => exact ha
    | cons e _ ih => exact ih (h _ _ e ha)

/-- A cut of a connected graph determines its bipartition. -/
theorem cob_inj (hX : X.Connected) (h : cob X A = cob X A') : A = A' ∨ A = A'ᶜ := by
  have key : ∀ u v, X.Adj u v → ((u ∈ A ↔ u ∈ A') ↔ (v ∈ A ↔ v ∈ A')) := fun u v e => by
    have h1 : s(u, v) ∈ cob X A ↔ s(u, v) ∈ cob X A' := by rw [h]
    rw [mem_cob, mem_cob] at h1
    tauto
  rcases closed_eq (A := {v | v ∈ A ↔ v ∈ A'}) hX fun u v e hu => (key u v e).1 hu with h1 | h1
  · right; ext v
    have : v ∉ {v | v ∈ A ↔ v ∈ A'} := by rw [h1]; exact id
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at this ⊢; tauto
  · left; ext v
    have : v ∈ {v | v ∈ A ↔ v ∈ A'} := by rw [h1]; trivial
    exact this

/-! ## Two components -/

theorem adj_del {u v : V} : (X.deleteEdges (cob X A)).Adj u v ↔ X.Adj u v ∧ (u ∈ A ↔ v ∈ A) := by
  rw [SimpleGraph.deleteEdges_adj, mem_cob]; tauto

theorem side_of_reach {u v : V} (h : (X.deleteEdges (cob X A)).Reachable u v) : u ∈ A ↔ v ∈ A := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons e _ ih => exact (adj_del.1 e).2.trans ih

theorem reach_of_induce (h : (X.induce A).Preconnected) {u v : V} (hu : u ∈ A) (hv : v ∈ A) :
    (X.deleteEdges (cob X A)).Reachable u v :=
  (h ⟨u, hu⟩ ⟨v, hv⟩).map (⟨Subtype.val, fun {a b} e => adj_del.2 ⟨e, by simp [a.2, b.2]⟩⟩ :
    X.induce A →g X.deleteEdges (cob X A))

theorem induce_of_reach {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (h : (X.deleteEdges (cob X A)).Reachable u v) : (X.induce A).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons e _ ih =>
    have h1 := adj_del.1 e
    have h2 := h1.2.1 hu
    exact (SimpleGraph.Adj.reachable (G := X.induce A) (u := ⟨_, hu⟩) (v := ⟨_, h2⟩) h1.1).trans
      (ih h2 hv)

/-- The side of a component. -/
def side (X : SimpleGraph V) (A : Set V) : (X.deleteEdges (cob X A)).ConnectedComponent → Prop :=
  fun c => c.lift (· ∈ A) fun _ _ p _ => propext (side_of_reach p.reachable)

theorem tightCut_of (h1 : (X.induce A).Connected) (h2 : (X.induce Aᶜ).Connected) :
    TightCut X (cob X A) := by
  refine ⟨⟨A, rfl⟩, ?_⟩
  have hb : Function.Bijective (side X A) := by
    constructor
    · intro c d
      induction c using SimpleGraph.ConnectedComponent.ind with | _ u =>
      induction d using SimpleGraph.ConnectedComponent.ind with | _ v =>
      intro h
      have h : (u ∈ A) = (v ∈ A) := h
      refine SimpleGraph.ConnectedComponent.sound ?_
      by_cases hu : u ∈ A
      · exact reach_of_induce h1.preconnected hu (h ▸ hu)
      · have := reach_of_induce h2.preconnected (u := u) (v := v) hu fun hv => hu (h ▸ hv)
        rwa [cob_compl] at this
    · intro p
      by_cases hp : p
      · obtain ⟨⟨a, ha⟩⟩ := h1.nonempty
        exact ⟨SimpleGraph.connectedComponentMk _ a, propext ⟨fun _ => hp, fun _ => ha⟩⟩
      · obtain ⟨⟨a, ha⟩⟩ := h2.nonempty
        exact ⟨SimpleGraph.connectedComponentMk _ a, propext ⟨fun h => (ha h).elim, fun h => (hp h).elim⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hb)]; simp

theorem connected_of_tightCut (hX : X.Connected) (h : TightCut X (cob X A)) :
    (X.induce A).Connected ∧ (X.induce Aᶜ).Connected := by
  have hne : ∀ A : Set V, Nat.card (X.deleteEdges (cob X A)).ConnectedComponent = 2 → A.Nonempty := by
    intro A h
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    subst h0
    rw [cob_empty, SimpleGraph.deleteEdges_empty] at h
    have := hX.preconnected.subsingleton_connectedComponent
    have := Finite.card_le_one_iff_subsingleton (α := X.ConnectedComponent) |>.2 this
    omega
  have hA := hne A h.2
  have hA' := hne Aᶜ (by rw [cob_compl]; exact h.2)
  have hfin : Finite (X.deleteEdges (cob X A)).ConnectedComponent :=
    Nat.finite_of_card_ne_zero (by rw [h.2]; decide)
  have hs : Function.Surjective (side X A) := by
    intro p
    by_cases hp : p
    · obtain ⟨a, ha⟩ := hA
      exact ⟨SimpleGraph.connectedComponentMk _ a, propext ⟨fun _ => hp, fun _ => ha⟩⟩
    · obtain ⟨a, ha⟩ := hA'
      exact ⟨SimpleGraph.connectedComponentMk _ a, propext ⟨fun h => (ha h).elim, fun h => (hp h).elim⟩⟩
  have hi : Function.Injective (side X A) :=
    ((Nat.bijective_iff_surjective_and_card _).2 ⟨hs, by rw [h.2]; simp⟩).1
  have key : ∀ u v, (u ∈ A ↔ v ∈ A) → (X.deleteEdges (cob X A)).Reachable u v := fun u v huv =>
    SimpleGraph.ConnectedComponent.exact (hi (propext huv : side X A
      (SimpleGraph.connectedComponentMk _ u) = side X A (SimpleGraph.connectedComponentMk _ v)))
  constructor
  · have := hA.to_subtype
    exact ⟨fun u v => induce_of_reach u.2 v.2 (key _ _ ⟨fun _ => v.2, fun _ => u.2⟩)⟩
  · have := hA'.to_subtype
    refine ⟨fun u v => induce_of_reach u.2 v.2 ?_⟩
    rw [cob_compl]
    exact key _ _ ⟨fun h => (u.2 h).elim, fun h => (v.2 h).elim⟩

/-! ## Every finite cut is a sum of tight cuts -/

theorem Sums.symmDiff {T : Set (Set (Sym2 V))} {B C : Set (Sym2 V)} (hB : Sums T B) (hC : Sums T C) :
    Sums T (symmDiff B C) := by
  induction hB with
  | zero => rw [← Set.bot_eq_empty, bot_symmDiff]; exact hC
  | add h _ ih => rw [symmDiff_assoc]; exact .add h ih

/-- A set that is not connected is the union of two parts without edges between them. -/
theorem split (hA : A.Nonempty) (h : ¬ (X.induce A).Connected) : ∃ A₁ A₂ : Set V, A₁.Nonempty ∧
    A₂.Nonempty ∧ Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A ∧ ∀ u ∈ A₁, ∀ v ∈ A₂, ¬ X.Adj u v := by
  have := hA.to_subtype
  have : ¬ (X.induce A).Preconnected := fun h' => h ⟨h'⟩
  simp only [SimpleGraph.Preconnected, not_forall] at this
  obtain ⟨a, b, hab⟩ := this
  refine ⟨{v | ∃ h : v ∈ A, (X.induce A).Reachable a ⟨v, h⟩},
    {v | ∃ h : v ∈ A, ¬ (X.induce A).Reachable a ⟨v, h⟩}, ⟨a, a.2, .refl _⟩, ⟨b, b.2, hab⟩, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro v ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1
  · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h1 : (X.induce A).Reachable a ⟨v, h⟩
      exacts [.inl ⟨h, h1⟩, .inr ⟨h, h1⟩]
  · rintro u ⟨hu, h1⟩ v ⟨hv, h2⟩ e
    exact h2 (h1.trans (SimpleGraph.Adj.reachable (G := X.induce A) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) e))

/-- The cut of a nonempty proper subset of a connected graph is nonempty. -/
theorem cob_nonempty (hX : X.Connected) (h1 : A.Nonempty) (h2 : A ≠ Set.univ) : (cob X A).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rcases closed_eq (A := A) hX fun u v e hu => by
    by_contra hv
    have : s(u, v) ∈ cob X A := mem_cob.2 ⟨e, fun h => hv (h.1 hu)⟩
    rw [h] at this; exact this with h3 | h3
  exacts [h1.ne_empty h3, h2 h3]

theorem sums_cob (hX : X.Connected) {n : ℕ} : ∀ (m : ℕ) (A : Set V), (cob X A).encard = m → m ≤ n →
    Sums {C | TightCut X C ∧ C.encard ≤ n} (cob X A) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  -- the case of a side that is not connected
  have key : ∀ A : Set V, (cob X A).encard = m → m ≤ n → A.Nonempty → A ≠ Set.univ →
      ¬ (X.induce A).Connected → Sums {C | TightCut X C ∧ C.encard ≤ n} (cob X A) := by
    intro A hm hn h1 h2 h3
    obtain ⟨A₁, A₂, hA₁, hA₂, hd, rfl, he⟩ := split h1 h3
    have hu : cob X (A₁ ∪ A₂) = symmDiff (cob X A₁) (cob X A₂) := by
      rw [← cob_symmDiff, hd.symmDiff_eq_sup]; rfl
    have hdc : Disjoint (cob X A₁) (cob X A₂) := by
      rw [Set.disjoint_left]
      intro e
      induction e with | _ u v =>
      rw [mem_cob, mem_cob]
      rintro ⟨e, h4⟩ ⟨_, h5⟩
      have h6 : u ∈ A₁ → v ∉ A₂ := fun h1 h2 => he u h1 v h2 e
      have h7 : v ∈ A₁ → u ∉ A₂ := fun h1 h2 => he v h1 u h2 e.symm
      have h9 : ∀ w, w ∈ A₁ → w ∉ A₂ := fun w hw => Set.disjoint_left.1 hd hw
      have := h9 u; have := h9 v
      tauto
    have hc : (cob X A₁).encard + (cob X A₂).encard = m := by
      rw [← hm, hu, hdc.symmDiff_eq_sup]; exact (Set.encard_union_eq hdc).symm
    have hne : ∀ B : Set V, B ⊆ A₁ ∪ A₂ → B ≠ Set.univ := fun B hB h =>
      h2 (Set.univ_subset_iff.1 (h ▸ hB))
    have n1 := cob_nonempty hX hA₁ (hne _ Set.subset_union_left)
    have n2 := cob_nonempty hX hA₂ (hne _ Set.subset_union_right)
    have f1 : (cob X A₁).encard ≠ ⊤ := fun h => by rw [h, top_add] at hc; exact ENat.top_ne_natCast _ hc
    have f2 : (cob X A₂).encard ≠ ⊤ := fun h => by rw [h, add_top] at hc; exact ENat.top_ne_natCast _ hc
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 f1
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 f2
    rw [← ha, ← hb] at hc
    have hab : a + b = m := by exact_mod_cast hc
    have ha0 : a ≠ 0 := fun h => n1.ne_empty (Set.encard_eq_zero.1 (by rw [← ha, h]; rfl))
    have hb0 : b ≠ 0 := fun h => n2.ne_empty (Set.encard_eq_zero.1 (by rw [← hb, h]; rfl))
    rw [hu]
    exact (ih a (by omega) A₁ ha.symm (by omega)).symmDiff (ih b (by omega) A₂ hb.symm (by omega))
  intro A hm hn
  rcases A.eq_empty_or_nonempty with rfl | h1
  · rw [cob_empty]; exact .zero
  by_cases h2 : A = Set.univ
  · rw [h2, ← cob_compl, Set.compl_univ, cob_empty]; exact .zero
  by_cases h3 : (X.induce A).Connected
  · by_cases h4 : (X.induce Aᶜ).Connected
    · have : Sums {C | TightCut X C ∧ C.encard ≤ n} (symmDiff (cob X A) ∅) :=
        .add ⟨tightCut_of h3 h4, by rw [hm]; exact_mod_cast hn⟩ .zero
      rwa [← Set.bot_eq_empty, symmDiff_bot] at this
    · rw [← cob_compl]
      exact key Aᶜ (by rw [cob_compl]; exact hm) hn (Set.nonempty_compl.2 h2)
        (fun h => h1.ne_empty (Set.compl_univ_iff.1 h)) h4
  · exact key A hm hn h1 h2 h3

/-- Automorphisms map cuts to cuts. -/
theorem image_cob (f : X ≃g X) : Sym2.map f '' cob X A = cob X (f '' A) := by
  ext e
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, h, rfl⟩, rfl⟩
    exact ⟨f u, ⟨u, hu, rfl⟩, f v, fun ⟨w, hw, h1⟩ => hv (f.injective h1 ▸ hw), f.map_adj_iff.2 h, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, h, rfl⟩
    obtain ⟨v, rfl⟩ := f.surjective v
    exact ⟨s(u, v), ⟨u, hu, v, fun h1 => hv ⟨v, h1, rfl⟩, f.map_adj_iff.1 h, rfl⟩, rfl⟩

end Et0l.Cuts

namespace Et0l.CaseB

open Cuts Pointwise

theorem BoolGen.symmDiff {V : Type} {E : Set (Set V)} {A B : Set V} (hA : BoolGen E A)
    (hB : BoolGen E B) : BoolGen E (symmDiff A B) := by
  have h : _root_.symmDiff A B = ((A ∩ Bᶜ)ᶜ ∩ (B ∩ Aᶜ)ᶜ)ᶜ := by
    ext v; simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_inter_iff]; tauto
  rw [h]
  exact (((hA.inter hB.compl).compl).inter ((hB.inter hA.compl).compl)).compl

theorem nested_of_cuts {V : Type} {X : SimpleGraph V} (hX : X.Connected) {A B : Set V}
    (h : NestedCuts X (cob X A) (cob X B)) : Nested A B := by
  obtain ⟨A', B', hA, hB, h⟩ := h
  have key : ∀ S T : Set V, (S ⊆ T ∨ S ⊆ Tᶜ ∨ T ⊆ S ∨ Tᶜ ⊆ S) →
      Nested S T ∧ Nested S Tᶜ ∧ Nested Sᶜ T ∧ Nested Sᶜ Tᶜ := fun S T h => by
    have h1 : ∀ S T : Set V, S ∩ T = ∅ ↔ S ⊆ Tᶜ := fun S T => by
      rw [← Set.disjoint_iff_inter_eq_empty, Set.subset_compl_iff_disjoint_right]
    have h2 : Sᶜ ⊆ T ↔ Tᶜ ⊆ S := Set.compl_subset_comm
    simp only [Nested, h1, compl_compl, Set.compl_subset_compl]
    tauto
  obtain ⟨k1, k2, k3, k4⟩ := key _ _ h
  rcases cob_inj hX hA with rfl | rfl <;> rcases cob_inj hX hB with rfl | rfl
  exacts [k1, k2, k3, k4]

/-- The form for sets of vertices, from the theorem for sets of edges. -/
theorem tightCuts (hT : TightCutsInput) : TightCuts := by
  intro V G _ _ X hX hG n
  obtain ⟨E, -, hE⟩ := hT V X hX
  obtain ⟨h1, h2, h3, h4⟩ := hE n
  refine ⟨{A | cob X A ∈ E n}, fun g A hA => ?_, fun A hA => ?_, fun A hA B hB =>
    nested_of_cuts hX (h2 _ hA _ hB), fun A hA => ?_⟩
  · let f : X ≃g X := ⟨MulAction.toPerm g, fun {u v} => ⟨fun h => by
      have := hG g⁻¹ _ _ h
      simpa using this, hG g u v⟩⟩
    have := h1 f _ hA
    rw [image_cob] at this
    exact this
  · obtain ⟨h5, h6⟩ := h3 _ hA
    obtain ⟨h7, h8⟩ := connected_of_tightCut hX h5
    exact ⟨Set.finite_of_encard_le_coe h6, h7, h8⟩
  · have hs : ∀ B, Sums (E n) B → ∃ A', B = cob X A' ∧ BoolGen {A | cob X A ∈ E n} A' := by
      intro B hB
      induction hB with
      | zero => exact ⟨∅, cob_empty.symm, .empty⟩
      | add h _ ih =>
        obtain ⟨A₁, h5⟩ := (h3 _ h).1.1
        obtain ⟨A₂, h6, h7⟩ := ih
        subst h5 h6
        exact ⟨_, cob_symmDiff.symm, BoolGen.symmDiff (.mem h) h7⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hA.ne_top
    have hmn : m < n := by rw [← hm] at hA; exact_mod_cast hA
    obtain ⟨A', h5, h6⟩ := hs _ ((h4 _).2 (sums_cob hX m A hm.symm hmn.le))
    rcases cob_inj hX h5 with rfl | rfl
    exacts [h6, h6.compl]

end Et0l.CaseB
