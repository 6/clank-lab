import Speed.Data

namespace Forest

def Board.tint (b : Board) (col : Nat → Bool) (t : Bool) : Board :=
  ⟨fun i => b.live i ∧ col i = t,b.row⟩

-- The rows are closed neighbourhoods in a properly two-coloured forest.
-- The active centres can be any subset of the vertices.
structure Wood (b : Board) (col : Nat → Bool) : Prop where
  self : ∀ i, b.live i → b.row i i
  symm : ∀ i j, b.live i → b.live j → b.row i j → b.row j i
  color : ∀ i j, b.live i → b.row i j → i ≠ j → col i ≠ col j
  split : ∀ x, ∃ p : Nat → Nat,
    (∀ i y, b.live i → i ≠ x → b.row i y → y ≠ x → p i = p y) ∧
    (∀ i j, b.live i → b.live j → i ≠ x → j ≠ x →
      b.row i x → b.row j x → p i = p j → i = j)

variable {b : Board} {col : Nat → Bool} {x y z : Nat}

theorem Wood.residual (w : Wood b col) (kill : b.live x → (b.take x).row x y) :
    Wood ((b.take x).block y) col := by
  have ne (i) (l : ((b.take x).block y).live i) : i ≠ x := by
    rintro rfl
    exact l.2 (kill l.1)
  refine ⟨fun i l => ⟨w.self i l.1,ne i l⟩,fun i j l m r =>
    ⟨w.symm i j l.1 m.1 r.1,ne i l⟩,fun i j l r => w.color i j l.1 r.1,?_⟩
  intro z
  obtain ⟨p,h,e⟩ := w.split z
  exact ⟨p,fun i t l d r => h i t l.1 d r.1,
    fun i j l m d f r t => e i j l.1 m.1 d f r.1 t.1⟩

theorem Wood.acyclic (w : Wood b col) (t : Bool) : Acyclic (b.tint col t) := by
  intro x
  by_cases e : col x = t
  · refine ⟨fun _ => 0,fun _ _ _ _ _ _ _ => rfl,?_⟩
    intro i j l m r s _
    have eq (u) (h : (b.tint col t).live u) (g : b.row u x) : u = x :=
      Classical.byContradiction fun ne => w.color u x h.1 g ne (h.2.trans e.symm)
    exact (eq i l r).trans (eq j m s).symm
  · obtain ⟨p,h,v⟩ := w.split x
    have ne (i) (l : (b.tint col t).live i) : i ≠ x := fun eq => e (eq ▸ l.2)
    exact ⟨p,fun i j y l m r s => (h i y l.1 (ne i l) r.1 r.2).trans
      (h j y m.1 (ne j m) s.1 s.2).symm,fun i j l m => v i j l.1 m.1 (ne i l) (ne j m)⟩

-- At a fastest opening x every reply z can be handled on the opposite colour.
theorem colorWin (w : Wood b col) {k : Nat} (win : Win b k) :
    ∃ t, Win (b.tint col t) k := by
  induction k generalizing b with
  | zero =>
    obtain ⟨i,l,h⟩ := win
    exact (h i (w.self i l)).elim
  | succ k ih =>
    by_cases prev : Win b k
    · obtain ⟨t,h⟩ := ih w prev
      exact ⟨t,h.wait⟩
    obtain ⟨x,r⟩ := win
    by_cases one : b.live x ∧ ∀ y, ¬ (b.take x).row x y
    · exact ⟨col x,Win.extend (b := b.tint col (col x))
        ⟨x,fun y => ⟨x,⟨⟨one.1,rfl⟩,one.2 y⟩,one.2⟩⟩ k⟩
    obtain ⟨p,h,e⟩ := w.split x
    refine ⟨!(col x),x,fun z => ?_⟩
    -- Choose a counterfactual reply killing x and any neighbour in z's part.
    have choice : ∃ y, (b.live x → (b.take x).row x y) ∧
        ∀ i, b.live i → i ≠ x → b.row i x → p i = p z → i = y := by
      by_cases q : ∃ i, b.live i ∧ i ≠ x ∧ b.row i x ∧ p i = p z
      · obtain ⟨i,l,d,u,f⟩ := q
        exact ⟨i,fun m => ⟨w.symm i x l m u,d⟩,fun j m g v a =>
          e j i m l g d v u (a.trans f.symm)⟩
      · have y0 : ∃ y, b.live x → (b.take x).row x y := by
          by_cases l : b.live x
          · apply Classical.byContradiction
            exact fun u => one ⟨l,fun y m => u ⟨y,fun _ => m⟩⟩
          · exact ⟨x,fun m => (l m).elim⟩
        obtain ⟨y,g⟩ := y0
        exact ⟨y,g,fun i l d u f => (q ⟨i,l,d,u,f⟩).elim⟩
    obtain ⟨y,kill,q⟩ := choice
    obtain ⟨t,v⟩ := ih (w.residual kill) (r y)
    let c := ((b.take x).block y).tint col t
    have ne (i) (l : c.live i) : i ≠ x := by
      rintro rfl
      exact l.1.2 (kill l.1.1)
    have sep : Separate c p := fun i j u l m a g =>
      (h _ _ l.1.1 (ne i l) a.1 a.2).trans (h _ _ m.1.1 (ne j m) g.1 g.2).symm
    obtain ⟨a,u⟩ := component sep v
    have touch : ∃ i, (c.part p a).live i ∧ b.row i x := by
      apply Classical.byContradiction
      intro no
      apply prev
      refine u.lift fun i l => ⟨l.1.1.1,fun j => ⟨fun r => r.1,fun rr => ⟨rr,?_⟩⟩⟩
      rintro rfl
      exact no ⟨i,l,rr⟩
    obtain ⟨i,l,f⟩ := touch
    have diff := w.color i x l.1.1.1 f (ne i l.1)
    have eq : t = !(col x) := by
      rw [←l.1.2]
      cases a : col i <;> cases b : col x <;> simp_all only [Bool.not_true, Bool.not_false]
    have outside : a ≠ p z := by
      intro m
      have iy := q i l.1.1.1 (ne i l.1) f (l.2.trans m)
      subst y
      exact l.1.1.2 ⟨w.self i l.1.1.1,ne i l.1⟩
    refine u.lift fun j m => ⟨⟨⟨m.1.1.1,m.1.2.trans eq⟩,?_⟩,fun _ => Iff.rfl⟩
    intro v
    exact outside (m.2.symm.trans (h j z m.1.1.1 (ne j m.1) v.1 v.2))

def treeSolve (a : Data) (col : Nat → Bool) (moves : Nat) : Bool :=
  solve ⟨a.rows.filter (fun i => col i),a.vars⟩ moves ||
  solve ⟨a.rows.filter (fun i => !(col i)),a.vars⟩ moves

theorem treeSolveOK {a : Data} (u : a.simple) (w : Wood a.board col) (moves : Nat) :
    treeSolve a col moves = true ↔ Win a.board moves := by
  have single (t : Bool) :
      solve ⟨a.rows.filter (fun i => col i == t),a.vars⟩ moves = true ↔
        Win (a.board.tint col t) moves := by
    have e : (Data.mk (a.rows.filter (fun i => col i == t)) a.vars).board = a.board.tint col t := by
      simp [Data.board,Board.tint]
    rw [solveOK, e]
    · exact fun j v => u j (List.mem_filter.mp v).1
    · rw [e]; exact fun i l => ⟨i,w.self i l.1⟩
    · rw [e]; exact w.acyclic t
  have good := single true
  have bad := single false
  have eq (b : Bool) : (b == false) = !b := by cases b <;> rfl
  simp only [beq_true,eq] at good bad
  rw [treeSolve,Bool.or_eq_true,good,bad]
  constructor
  · rintro (v|v) <;> exact v.lift fun _ l => ⟨l.1,fun _ => Iff.rfl⟩
  · intro h
    obtain ⟨t,v⟩ := colorWin w h
    cases t
    · exact .inr v
    · exact .inl v

end Forest

namespace Forest

/-- A simple graph with vertex labels below `order`. Entries outside the
vertex range are ignored. -/
structure Graph where
  order : Nat
  edge : Nat → Nat → Bool
  symmetric : ∀ i j, edge i j = edge j i
  loopless : ∀ i, edge i i = false

namespace Graph

def Adj (g : Graph) (i j : Nat) : Prop :=
  i < g.order ∧ j < g.order ∧ g.edge i j = true

theorem Adj.symm {g : Graph} {i j : Nat} (h : g.Adj i j) : g.Adj j i :=
  ⟨h.2.1, h.1, (g.symmetric j i).trans h.2.2⟩

theorem Adj.ne {g : Graph} {i j : Nat} (h : g.Adj i j) : i ≠ j := by
  rintro rfl
  exact Bool.false_ne_true ((g.loopless i).symm.trans h.2.2)

/-- A walk lists the vertices after its start, including its end if nonempty. -/
inductive Walk {α : Type} (r : α → α → Prop) : α → List α → α → Prop where
  | nil : Walk r a [] a
  | step : r a b → Walk r b tail c → Walk r a (b :: tail) c

namespace Walk

variable {α : Type} {r s : α → α → Prop} {a b c x : α} {vs ws : List α}

theorem append (u : Walk r a vs b) (v : Walk r b ws c) :
    Walk r a (vs ++ ws) c := by
  induction u with
  | nil => exact v
  | step e _ ih => exact .step e (ih v)

theorem map (w : Walk r a vs b) (h : ∀ i j, r i j → s i j) :
    Walk s a vs b := by
  induction w with
  | nil => exact .nil
  | step e _ ih => exact .step (h _ _ e) ih

theorem all_vertices {keep : α → Prop} (w : Walk r a vs b)
    (h : ∀ i j, r i j → keep j) (ha : keep a) :
    ∀ x ∈ a :: vs, keep x := by
  induction w with
  | nil => simpa
  | step e _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with eq | rest
    · exact eq ▸ ha
    · exact ih (h _ _ e) _ rest

theorem simple_suffix (w : Walk r a vs b) (h : (a :: vs).Nodup)
    (hx : x ∈ a :: vs) : ∃ rest, Walk r x rest b ∧ (x :: rest).Nodup := by
  induction w with
  | @nil v =>
    have eq : x = v := by simpa using hx
    subst x
    exact ⟨[], .nil, h⟩
  | step e w ih =>
    rcases List.mem_cons.mp hx with eq | rest
    · subst x
      exact ⟨_, .step e w, h⟩
    · exact ih (List.nodup_cons.mp h).2 rest

theorem simplify (w : Walk r a vs b) :
    ∃ rest, Walk r a rest b ∧ (a :: rest).Nodup := by
  induction w with
  | nil => exact ⟨[], .nil, by simp⟩
  | @step u v _ _ e _ ih =>
    obtain ⟨rest, path, distinct⟩ := ih
    by_cases h : u ∈ v :: rest
    · exact path.simple_suffix distinct h
    · exact ⟨_, .step e path, List.nodup_cons.mpr ⟨h, distinct⟩⟩

end Walk

/-- There is no simple cycle. The closing edges join the distinct endpoints
of a simple path to a vertex outside that path. -/
def Acyclic (g : Graph) : Prop :=
  ∀ ⦃x a b path⦄, g.Adj x a → g.Adj x b → a ≠ b →
    Walk g.Adj a path b → (a :: path).Nodup → x ∉ a :: path → False

def Induced (g : Graph) (keep : Nat → Prop) (a b : Nat) : Prop :=
  keep a ∧ keep b ∧ g.Adj a b

def Reach (g : Graph) (keep : Nat → Prop) (a b : Nat) : Prop :=
  ∃ vs, Walk (g.Induced keep) a vs b

namespace Reach

variable {g : Graph} {keep : Nat → Prop} {a b c : Nat}

theorem refl : g.Reach keep a a := ⟨[], .nil⟩

theorem edge (ha : keep a) (hb : keep b) (h : g.Adj a b) :
    g.Reach keep a b := ⟨[b], .step ⟨ha, hb, h⟩ .nil⟩

theorem trans (u : g.Reach keep a b) (v : g.Reach keep b c) : g.Reach keep a c := by
  obtain ⟨_, u⟩ := u
  obtain ⟨_, v⟩ := v
  exact ⟨_, u.append v⟩

theorem symm (h : g.Reach keep a b) : g.Reach keep b a := by
  obtain ⟨_, w⟩ := h
  induction w with
  | nil => exact refl
  | step e _ ih => exact ih.trans (edge e.2.1 e.1 e.2.2.symm)

end Reach

/-- In an induced subgraph omitting x, a component has at most one neighbour
of x. Otherwise simplify the connecting walk and close a simple cycle. -/
theorem neighbours_separate {g : Graph} (hf : g.Acyclic) {x a b : Nat}
    {keep : Nat → Prop} (hx : ¬keep x) (ha : keep a) (ea : g.Adj x a)
    (eb : g.Adj x b) (h : g.Reach keep a b) : a = b := by
  by_cases eq : a = b
  · exact eq
  · obtain ⟨_, w⟩ := h
    obtain ⟨path, w, distinct⟩ := w.simplify
    exact False.elim (hf ea eb eq (w.map fun _ _ e => e.2.2) distinct
      (fun mem => hx (w.all_vertices (fun _ _ e => e.2.1) ha _ mem)))

def Proper (g : Graph) (col : Nat → Bool) : Prop :=
  ∀ ⦃a b⦄, g.Adj a b → col a ≠ col b

/-- Two-colour an induced forest, adding one vertex at a time. At a new
vertex, flip each old component whose neighbour has the new vertex's colour. -/
theorem two_colourable {g : Graph} (hf : g.Acyclic) :
    ∃ col, g.Proper col := by
  classical
  have colourList (xs : List Nat) : ∃ col : Nat → Bool,
      ∀ ⦃a b⦄, a ∈ xs → b ∈ xs → g.Adj a b → col a ≠ col b := by
    induction xs with
    | nil => exact ⟨fun _ => false, by simp⟩
    | cons x xs ih =>
      obtain ⟨col, proper⟩ := ih
      by_cases old : x ∈ xs
      · exact ⟨col, fun _ _ ha hb e =>
          proper ((List.mem_cons.mp ha).elim (fun eq => eq ▸ old) id)
            ((List.mem_cons.mp hb).elim (fun eq => eq ▸ old) id) e⟩
      let flip (y : Nat) : Prop :=
        ∃ z ∈ xs, g.Adj x z ∧ g.Reach (· ∈ xs) y z ∧ col z = false
      let newCol (y : Nat) : Bool :=
        if y = x then false else if flip y then !col y else col y
      have near {y} (hy : y ∈ xs) (e : g.Adj x y) : newCol y = true := by
        have ne : y ≠ x := e.ne.symm
        have hflip : flip y ↔ col y = false := by
          constructor
          · rintro ⟨z, _, ez, path, hz⟩
            have eq := neighbours_separate hf old hy e ez path
            exact eq.symm ▸ hz
          · exact fun h => ⟨y, hy, e, Reach.refl, h⟩
        simp [newCol, ne, hflip]
      have atX : newCol x = false := by simp [newCol]
      refine ⟨newCol, fun a b haMem hbMem e => ?_⟩
      rcases List.mem_cons.mp haMem with rfl | ha
      · rcases List.mem_cons.mp hbMem with rfl | hb
        · exact (e.ne rfl).elim
        · rw [atX, near hb e]
          decide
      rcases List.mem_cons.mp hbMem with rfl | hb
      · rw [near ha e.symm, atX]
        decide
      have ab := Reach.edge ha hb e
      have same : flip a ↔ flip b := by
        constructor
        · rintro ⟨z, hz, ez, path, h⟩
          exact ⟨z, hz, ez, ab.symm.trans path, h⟩
        · rintro ⟨z, hz, ez, path, h⟩
          exact ⟨z, hz, ez, ab.trans path, h⟩
      have na : a ≠ x := fun eq => old (eq ▸ ha)
      have nb : b ≠ x := fun eq => old (eq ▸ hb)
      by_cases flipB : flip b <;>
        simpa [newCol, na, nb, same, flipB] using proper ha hb e
  obtain ⟨col, h⟩ := colourList (List.range g.order)
  exact ⟨col, fun _ _ e => h (List.mem_range.mpr e.1) (List.mem_range.mpr e.2.1) e⟩

/-- Equal representatives identify exactly the connected components.
The length-zero walk also gives a representative to any isolated label. -/
private noncomputable def component (g : Graph) (keep : Nat → Prop) (a : Nat) : Nat :=
  Classical.choose (show ∃ b, g.Reach keep a b from ⟨a, Reach.refl⟩)

private theorem component_reach {g : Graph} {keep : Nat → Prop} {a b : Nat} :
    g.component keep a = g.component keep b ↔ g.Reach keep a b := by
  have mem (i : Nat) : g.Reach keep i (g.component keep i) := Classical.choose_spec _
  constructor
  · intro eq
    exact (mem a).trans ((eq.symm ▸ mem b).symm)
  · intro h
    have eq : g.Reach keep a = g.Reach keep b := by
      funext i
      exact propext ⟨h.symm.trans, h.trans⟩
    simp only [component]
    -- Both applications of choice see the same predicate and existential proof.
    classical
    have same := congrArg (fun p : Nat → Prop =>
      if hp : ∃ i, p i then Classical.choose hp else 0) eq
    simpa [show ∃ i, g.Reach keep a i from ⟨a, Reach.refl⟩,
      show ∃ i, g.Reach keep b i from ⟨b, Reach.refl⟩] using same

def closedNbhdBoard (g : Graph) (centres : Nat → Bool) : Board :=
  ⟨fun i => i < g.order ∧ centres i = true,
    fun i j => i < g.order ∧ j < g.order ∧ (i = j ∨ g.edge i j = true)⟩

def closedNbhdData (g : Graph) (centres : Nat → Bool) : Data :=
  ⟨(List.range g.order).filter centres, fun i =>
    if i < g.order then (List.range g.order).filter (fun j => i == j || g.edge i j)
    else []⟩

theorem closedNbhdData_simple (g : Graph) (centres : Nat → Bool) :
    (g.closedNbhdData centres).simple := by
  intro i _
  by_cases hi : i < g.order
  · simp only [closedNbhdData, hi, ↓reduceIte]
    exact List.nodup_range.filter _
  · simp [closedNbhdData, hi]

theorem closedNbhdData_board (g : Graph) (centres : Nat → Bool) :
    (g.closedNbhdData centres).board = g.closedNbhdBoard centres := by
  unfold closedNbhdData Data.board closedNbhdBoard
  congr 1
  · funext i
    simp
  · funext i j
    by_cases hi : i < g.order <;> simp [hi]

theorem closedNbhdBoard_wood {g : Graph} (hf : g.Acyclic)
    {col : Nat → Bool} (hc : g.Proper col) (centres : Nat → Bool) :
    Wood (g.closedNbhdBoard centres) col := by
  refine ⟨fun i hi => ⟨hi.1, hi.1, .inl rfl⟩, ?_, ?_, ?_⟩
  · rintro i j _ _ ⟨hi, hj, eq | e⟩
    · exact ⟨hj, hi, .inl eq.symm⟩
    · exact ⟨hj, hi, .inr ((g.symmetric j i).trans e)⟩
  · intro i j _ e ne
    exact hc ⟨e.1, e.2.1, e.2.2.resolve_left ne⟩
  · intro x
    let keep (i : Nat) := i ≠ x
    refine ⟨g.component keep, ?_, ?_⟩
    · rintro i y _ hi ⟨iBound, yBound, eq | e⟩ hy
      · rw [eq]
      · exact component_reach.mpr (Reach.edge hi hy ⟨iBound, yBound, e⟩)
    · intro i j _ _ hi hj iRow jRow eq
      have ei : g.Adj i x := ⟨iRow.1, iRow.2.1, iRow.2.2.resolve_left hi⟩
      have ej : g.Adj j x := ⟨jRow.1, jRow.2.1, jRow.2.2.resolve_left hj⟩
      exact neighbours_separate hf (fun h => h rfl) hi ei.symm ej.symm
        (component_reach.mp eq)

/-- info: 'Forest.Graph.closedNbhdBoard_wood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closedNbhdBoard_wood

/-- info: 'Forest.Graph.closedNbhdData_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closedNbhdData_simple

end Graph
end Forest
