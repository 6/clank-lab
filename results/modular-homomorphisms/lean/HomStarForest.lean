import HomStarConstraint

open scoped BigOperators

namespace HomStarForest

variable {V I : Type*} {A : I → Type*}

/-- A disjoint union of stars, including isolated stars with no leaves. -/
def Adj (z w : (i : I) × Option (A i)) : Prop :=
  ∃ (i : I) (a b : Option (A i)),
    z = ⟨i, a⟩ ∧ w = ⟨i, b⟩ ∧ HomStarConstraint.Adj a b

abbrev Maps (G : SimpleGraph V) (Q : V → ((i : I) × Option (A i)) → Prop) :=
  {f : V → (i : I) × Option (A i) //
    (∀ ⦃x y⦄, G.Adj x y → Adj (f x) (f y)) ∧ ∀ x, Q x (f x)}

theorem edge_fst {z w : (i : I) × Option (A i)} (h : Adj z w) : z.1 = w.1 := by
  obtain ⟨i, a, b, rfl, rfl, _⟩ := h
  rfl

theorem edge_lift {i : I} {a b : Option (A i)} :
    Adj (⟨i, a⟩ : (i : I) × Option (A i)) ⟨i, b⟩ ↔ HomStarConstraint.Adj a b := by
  constructor
  · rintro ⟨j, c, d, h1, h2, he⟩
    have hij : i = j := congrArg Sigma.fst h1
    subst j
    have ha : a = c := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h1
    have hb : b = d := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h2
    simpa only [ha, hb] using he
  · exact fun he => ⟨i, a, b, rfl, rfl, he⟩

theorem component_constant {G : SimpleGraph V} {Q : V → ((i : I) × Option (A i)) → Prop} (f : Maps G Q)
    {u v : V} (h : G.Reachable u v) : (f.1 u).1 = (f.1 v).1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u v w e p ih => exact (edge_fst (f.2.1 e)).trans ih

def project {i : I} (z : (i : I) × Option (A i)) (h : z.1 = i) : Option (A i) :=
  h ▸ z.2

theorem lift_project {i : I} (z : (i : I) × Option (A i)) (h : z.1 = i) :
    (⟨i, project z h⟩ : (i : I) × Option (A i)) = z := by
  cases z with
  | mk j a => cases h; rfl

def liftMap {G : SimpleGraph V} {Q : V → ((i : I) × Option (A i)) → Prop}
    (f : (i : I) × HomStarConstraint.Maps G (fun x a => Q x ⟨i, a⟩)) : Maps G Q :=
  ⟨fun x => ⟨f.1, f.2.1 x⟩, by
    constructor
    · intro x y e
      exact edge_lift.mpr (f.2.2.1 e)
    · exact f.2.2.2⟩

noncomputable def connectedEquiv {G : SimpleGraph V} (hG : G.Connected)
    (Q : V → ((i : I) × Option (A i)) → Prop) :
    Maps G Q ≃ (i : I) × HomStarConstraint.Maps G (fun x a => Q x ⟨i, a⟩) := by
  classical
  refine (Equiv.ofBijective liftMap ?_).symm
  constructor
  · rintro ⟨i, f⟩ ⟨j, g⟩ h
    obtain ⟨u⟩ := hG.nonempty
    have hij : i = j := congrArg (fun f : Maps G Q => (f.1 u).1) h
    subst j
    have hfg : f = g := by
      apply Subtype.ext
      funext x
      have h' := congrArg (fun f : Maps G Q => f.1 x) h
      simpa only [liftMap, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h'
    subst g
    rfl
  · intro f
    obtain ⟨u⟩ := hG.nonempty
    let i := (f.1 u).1
    have hi : ∀ x, (f.1 x).1 = i := fun x =>
      component_constant f (hG.preconnected x u)
    let g : V → Option (A i) := fun x => project (f.1 x) (hi x)
    have hg : ∀ x, (⟨i, g x⟩ : (i : I) × Option (A i)) = f.1 x :=
      fun x => lift_project (f.1 x) (hi x)
    have he : ∀ ⦃x y⦄, G.Adj x y → HomStarConstraint.Adj (g x) (g y) := by
      intro x y e
      apply edge_lift.mp
      rw [hg x, hg y]
      exact f.2.1 e
    have hq : ∀ x, Q x ⟨i, g x⟩ := by
      intro x
      rw [hg x]
      exact f.2.2 x
    refine ⟨⟨i, ⟨g, he, hq⟩⟩, ?_⟩
    apply Subtype.ext
    funext x
    exact hg x

/-- For a connected bipartite source, sum over target star components and
over both orientations. All factors are single-vertex constraint checks. -/
theorem connected_count [Fintype V] [Fintype I] [∀ i, Fintype (A i)]
    {G : SimpleGraph V} (hG : G.Connected) {b : V → Bool}
    (hb : HomStarConstraint.IsColoring G b)
    (Q : V → ((i : I) × Option (A i)) → Prop) :
    Nat.card (Maps G Q) =
      ∑ i, ((∏ x, Nat.card (HomStarConstraint.Allowed b (fun x a => Q x ⟨i, a⟩) x)) +
        (∏ x, Nat.card (HomStarConstraint.Allowed (fun x => !b x)
          (fun x a => Q x ⟨i, a⟩) x))) := by
  classical
  calc
    _ = ∑ i, Nat.card (HomStarConstraint.Maps G (fun x a => Q x ⟨i, a⟩)) := by
      simpa only [Nat.card_sigma] using Nat.card_congr (connectedEquiv hG Q)
    _ = _ := Finset.sum_congr rfl fun i _ => HomStarConstraint.connected_count hG hb _

def restrictMap {G : SimpleGraph V} {Q : V → ((i : I) × Option (A i)) → Prop}
    (f : Maps G Q) (c : G.ConnectedComponent) :
    Maps (G.induce c.supp) (fun x z => Q x z) :=
  ⟨fun x => f.1 x, (fun _ _ h => f.2.1 h), fun x => f.2.2 x⟩

def assemble {G : SimpleGraph V} {Q : V → ((i : I) × Option (A i)) → Prop}
    (f : ∀ c : G.ConnectedComponent, Maps (G.induce c.supp) (fun x z => Q x z))
    (x : V) : (i : I) × Option (A i) :=
  (f (G.connectedComponentMk x)).1 ⟨x, rfl⟩

theorem assemble_at {G : SimpleGraph V} {Q : V → ((i : I) × Option (A i)) → Prop}
    (f : ∀ c : G.ConnectedComponent, Maps (G.induce c.supp) (fun x z => Q x z))
    {c : G.ConnectedComponent} (x : V) (h : x ∈ c.supp) :
    assemble f x = (f c).1 ⟨x, h⟩ := by
  have hc : G.connectedComponentMk x = c := h
  subst c
  rfl

/-- The source partition here is its actual connected-component quotient. -/
def componentEquiv {G : SimpleGraph V} (Q : V → ((i : I) × Option (A i)) → Prop) :
    Maps G Q ≃
      ∀ c : G.ConnectedComponent, Maps (G.induce c.supp) (fun x z => Q x z) where
  toFun f := restrictMap f
  invFun f := ⟨assemble f, by
    constructor
    · intro x y e
      let c := G.connectedComponentMk x
      have hx : x ∈ c.supp := rfl
      have hy : y ∈ c.supp := (c.mem_supp_congr_adj e).mp hx
      rw [assemble_at f x hx, assemble_at f y hy]
      exact (f c).2.1 (show (G.induce c.supp).Adj ⟨x, hx⟩ ⟨y, hy⟩ from e)
    · intro x
      exact (f (G.connectedComponentMk x)).2.2 ⟨x, rfl⟩⟩
  left_inv f := Subtype.ext rfl
  right_inv f := by
    funext c
    apply Subtype.ext
    funext x
    exact assemble_at f x x.2

noncomputable instance componentFintype [Fintype V] (G : SimpleGraph V) :
    Fintype G.ConnectedComponent := by
  classical
  exact Fintype.ofSurjective G.connectedComponentMk (fun c => c.exists_rep)

open Classical in
/-- The full explicit polynomial formula. The outer product is over actual
source components; the inner sum is over fixed target stars. Each summand
has both bipartite orientations and only single-vertex constraint factors.
An empty source gives the empty product 1; isolated source components and
target stars with no leaves are included without exceptions. -/
theorem forest_count [Fintype V] [Fintype I] [∀ i, Fintype (A i)]
    {G : SimpleGraph V}
    (b : ∀ c : G.ConnectedComponent, c.supp → Bool)
    (hb : ∀ c, HomStarConstraint.IsColoring (G.induce c.supp) (b c))
    (Q : V → ((i : I) × Option (A i)) → Prop) :
    Nat.card (Maps G Q) =
      ∏ c : G.ConnectedComponent, ∑ i,
        ((∏ x : c.supp, Nat.card
          (HomStarConstraint.Allowed (b c) (fun x a => Q x ⟨i, a⟩) x)) +
        (∏ x : c.supp, Nat.card
          (HomStarConstraint.Allowed (fun x => !(b c x)) (fun x a => Q x ⟨i, a⟩) x))) := by
  classical
  calc
    _ = ∏ c : G.ConnectedComponent,
        Nat.card (Maps (G.induce c.supp) (fun x z => Q x z)) := by
      simpa only [Nat.card_pi] using Nat.card_congr (componentEquiv Q)
    _ = _ := Finset.prod_congr rfl fun c _ =>
      connected_count c.connected_induce_supp (hb c) _

abbrev PinConstraints (P : Set V) (pin : P → (i : I) × Option (A i))
    (x : V) (z : (i : I) × Option (A i)) : Prop := ∀ hx : x ∈ P, z = pin ⟨x, hx⟩

abbrev PinnedMaps (G : SimpleGraph V) (P : Set V) (pin : P → (i : I) × Option (A i)) :=
  Maps G (PinConstraints P pin)

open Classical in
/-- Arbitrary pins require no distinctness or consistency assumptions. -/
theorem pinned_forest_count [Fintype V] [Fintype I] [∀ i, Fintype (A i)]
    {G : SimpleGraph V}
    (b : ∀ c : G.ConnectedComponent, c.supp → Bool)
    (hb : ∀ c, HomStarConstraint.IsColoring (G.induce c.supp) (b c))
    (P : Set V) (pin : P → (i : I) × Option (A i)) :
    Nat.card (PinnedMaps G P pin) =
      ∏ c : G.ConnectedComponent, ∑ i,
        ((∏ x : c.supp, Nat.card
          (HomStarConstraint.Allowed (b c)
            (fun x a => PinConstraints P pin x ⟨i, a⟩) x)) +
        (∏ x : c.supp, Nat.card
          (HomStarConstraint.Allowed (fun x => !(b c x))
            (fun x a => PinConstraints P pin x ⟨i, a⟩) x))) :=
  forest_count b hb (PinConstraints P pin)

/-- An odd/non-bipartite source component has zero homomorphisms. -/
theorem noncolorable_zero {G : SimpleGraph V}
    (Q : V → ((i : I) × Option (A i)) → Prop) (c : G.ConnectedComponent)
    (hc : ¬ ∃ b, HomStarConstraint.IsColoring (G.induce c.supp) b) :
    Nat.card (Maps G Q) = 0 := by
  haveI : IsEmpty (Maps G Q) := ⟨fun f => by
    let t := connectedEquiv c.connected_induce_supp
      (fun (x : c.supp) z => Q x z) (restrictMap f c)
    apply hc
    exact ⟨fun x => HomStarConstraint.center (t.2.1 x),
      fun _ _ h => HomStarConstraint.center_edge (t.2.2.1 h)⟩⟩
  simp

/-- Number of target choices at one source vertex. It is either 0, 1,
or the number of leaves in the chosen target star. -/
noncomputable def vertexFactor (P : Set V) (pin : P → (i : I) × Option (A i))
    (i : I) (b : Bool) (x : V) : ℕ := by
  classical
  exact if hx : x ∈ P then
      if ∃ a : Option (A i), (⟨i, a⟩ : (i : I) × Option (A i)) = pin ⟨x, hx⟩ ∧
          HomStarConstraint.center a = b then 1 else 0
    else if b then 1 else Nat.card (A i)

theorem vertex_factor [Fintype (A i)]
    (P : Set V) (pin : P → (i : I) × Option (A i)) (b : Bool) (x : V) :
    Nat.card {a : Option (A i) //
      HomStarConstraint.center a = b ∧ PinConstraints P pin x ⟨i, a⟩} =
      vertexFactor P pin i b x := by
  classical
  let T := {a : Option (A i) //
    HomStarConstraint.center a = b ∧ PinConstraints P pin x ⟨i, a⟩}
  by_cases hx : x ∈ P
  · by_cases h : ∃ a : Option (A i), (⟨i, a⟩ : (i : I) × Option (A i)) =
        pin ⟨x, hx⟩ ∧ HomStarConstraint.center a = b
    · rw [vertexFactor, dif_pos hx, if_pos h]
      apply Nat.card_eq_one_iff_unique.mpr
      constructor
      · constructor
        intro a a'
        apply Subtype.ext
        have he := (a.2.2 hx).trans (a'.2.2 hx).symm
        simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using he
      · obtain ⟨a, ha, hb⟩ := h
        exact ⟨⟨a, hb, fun _ => ha⟩⟩
    · haveI : IsEmpty T := ⟨fun a => h ⟨a.1, a.2.2 hx, a.2.1⟩⟩
      change Nat.card T = _
      simp [vertexFactor, hx, h]
  · have hQ : ∀ a : Option (A i), PinConstraints P pin x ⟨i, a⟩ :=
      fun _ hp => (hx hp).elim
    cases b with
    | false =>
      let e : A i ≃ T := Equiv.ofBijective
        (fun a => ⟨some a, by simp [HomStarConstraint.center], hQ (some a)⟩) (by
          constructor
          · intro a a' h
            exact Option.some.inj (congrArg Subtype.val h)
          · rintro ⟨a, ha, hq⟩
            cases a with
            | none => simp [HomStarConstraint.center] at ha
            | some a => exact ⟨a, Subtype.ext rfl⟩)
      change Nat.card T = _
      simpa only [vertexFactor, dif_neg hx, Bool.false_eq_true, ↓reduceIte] using
        (Nat.card_congr e).symm
    | true =>
      have hT : ∀ a : T, a.1 = none := by
        intro a
        have ha := a.2.1
        simpa [HomStarConstraint.center] using ha
      have hcard : Nat.card T = 1 := Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun a a' => Subtype.ext ((hT a).trans (hT a').symm)⟩,
          ⟨⟨none, by simp [HomStarConstraint.center], hQ none⟩⟩⟩
      change Nat.card T = _
      simpa only [vertexFactor, dif_neg hx, ↓reduceIte] using hcard

open Classical in
/-- Fully arithmetic pinned formula: two vertex products per star per
source component, with factors 0, 1 or the fixed star leaf count. -/
theorem pinned_polynomial_formula [Fintype V] [Fintype I] [∀ i, Fintype (A i)]
    {G : SimpleGraph V}
    (b : ∀ c : G.ConnectedComponent, c.supp → Bool)
    (hb : ∀ c, HomStarConstraint.IsColoring (G.induce c.supp) (b c))
    (P : Set V) (pin : P → (i : I) × Option (A i)) :
    Nat.card (PinnedMaps G P pin) =
      ∏ c : G.ConnectedComponent, ∑ i,
        ((∏ x : c.supp, vertexFactor P pin i (b c x) x) +
          (∏ x : c.supp, vertexFactor P pin i (!(b c x)) x)) := by
  rw [pinned_forest_count b hb]
  apply Finset.prod_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  congr 1 <;> apply Finset.prod_congr rfl <;> intro x _
  · exact vertex_factor P pin (b c x) x
  · exact vertex_factor P pin (!(b c x)) x

/-- The ordinary loopless simple graph represented by the star forest. -/
def graph (A : I → Type*) : SimpleGraph ((i : I) × Option (A i)) where
  Adj := Adj
  symm := by
    intro z w h
    obtain ⟨i, a, b, rfl, rfl, h⟩ := h
    refine ⟨i, b, a, rfl, rfl, ?_⟩
    exact h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)
  loopless := by
    intro z h
    have h' : HomStarConstraint.Adj z.2 z.2 := by
      exact edge_lift.mp h
    exact h'.elim (fun h => h.2 h.1) (fun h => h.1 h.2)

abbrev PinnedGraphHoms (G : SimpleGraph V) (P : Set V)
    (pin : P → (i : I) × Option (A i)) :=
  {f : G →g graph A // ∀ x : P, f x = pin x}

/-- The preceding counts are counts of ordinary pinned graph homomorphisms. -/
def graphHomEquiv {G : SimpleGraph V} (P : Set V)
    (pin : P → (i : I) × Option (A i)) :
    PinnedGraphHoms G P pin ≃ PinnedMaps G P pin where
  toFun f := ⟨f.1, (by intro x y h; exact f.1.map_rel' h), fun x hx => f.2 ⟨x, hx⟩⟩
  invFun f := ⟨⟨f.1, (by intro x y h; exact f.2.1 h)⟩, fun x => f.2.2 x x.2⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv f := rfl

open Classical in
/-- Arithmetic formula stated directly for ordinary pinned graph homomorphisms. -/
theorem graph_pinned_polynomial_formula [Fintype V] [Fintype I] [∀ i, Fintype (A i)]
    {G : SimpleGraph V}
    (b : ∀ c : G.ConnectedComponent, c.supp → Bool)
    (hb : ∀ c, HomStarConstraint.IsColoring (G.induce c.supp) (b c))
    (P : Set V) (pin : P → (i : I) × Option (A i)) :
    Nat.card (PinnedGraphHoms G P pin) =
      ∏ c : G.ConnectedComponent, ∑ i,
        ((∏ x : c.supp, vertexFactor P pin i (b c x) x) +
          (∏ x : c.supp, vertexFactor P pin i (!(b c x)) x)) :=
  (Nat.card_congr (graphHomEquiv P pin)).trans (pinned_polynomial_formula b hb P pin)

theorem empty_source_count [IsEmpty V] {G : SimpleGraph V}
    (P : Set V) (pin : P → (i : I) × Option (A i)) :
    Nat.card (PinnedGraphHoms G P pin) = 1 := by
  rw [Nat.card_congr (graphHomEquiv P pin)]
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro f g
    apply Subtype.ext
    funext x
    exact isEmptyElim x
  · exact ⟨⟨fun x => isEmptyElim x,
      (by intro x; exact isEmptyElim x), fun x => isEmptyElim x⟩⟩

theorem empty_target_count [IsEmpty I] [Nonempty V] {G : SimpleGraph V}
    (P : Set V) (pin : P → (i : I) × Option (A i)) :
    Nat.card (PinnedGraphHoms G P pin) = 0 := by
  haveI : IsEmpty (PinnedGraphHoms G P pin) := ⟨fun f => by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact isEmptyElim (f.1 v).1⟩
  simp

open Classical in
/-- An arbitrary source is handled by the zero branch or the bipartite
formula. The Boolean colorings can be found by component exploration. -/
theorem all_inputs_formula [Fintype V] [Fintype I] [∀ i, Fintype (A i)]
    {G : SimpleGraph V} (P : Set V) (pin : P → (i : I) × Option (A i)) :
    Nat.card (PinnedGraphHoms G P pin) =
      if h : ∃ b : ∀ c : G.ConnectedComponent, c.supp → Bool,
          ∀ c, HomStarConstraint.IsColoring (G.induce c.supp) (b c) then
        ∏ c : G.ConnectedComponent, ∑ i,
          ((∏ x : c.supp, vertexFactor P pin i (h.choose c x) x) +
            (∏ x : c.supp, vertexFactor P pin i (!(h.choose c x)) x))
      else 0 := by
  classical
  split_ifs with h
  · exact graph_pinned_polynomial_formula h.choose h.choose_spec P pin
  · have hc : ∃ c : G.ConnectedComponent,
        ¬ ∃ b, HomStarConstraint.IsColoring (G.induce c.supp) b := by
      by_contra! hc
      exact h ⟨fun c => (hc c).choose, fun c => (hc c).choose_spec⟩
    obtain ⟨c, hc⟩ := hc
    exact (Nat.card_congr (graphHomEquiv P pin)).trans
      (noncolorable_zero (PinConstraints P pin) c hc)

end HomStarForest

#print axioms HomStarForest.all_inputs_formula
#print axioms HomStarForest.empty_source_count
#print axioms HomStarForest.empty_target_count

#print axioms HomStarForest.graph_pinned_polynomial_formula
