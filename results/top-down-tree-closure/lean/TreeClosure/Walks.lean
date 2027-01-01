import TreeClosure.CayleyAutomaton
/-! Walks in the automaton: coterminal walks with the same edges act alike, and the edges hanging from a tree can be absorbed. -/
namespace OneLayer
variable {F A Q : Type}

/-- (state, letter, side value) -/
abbrev Edge (F A Q : Type) := Q × (F × Bool) × A

abbrev Wk (δ : Q → F × Bool → Q) : Q → List (Edge F A Q) → Q → Prop :=
  Cited.Walk (fun e => e.1) (fun e => δ e.1 e.2.1)

def mu (op : F → A → A → A) : List (Edge F A Q) → A → A
  | [] => id
  | e :: l => side op e.2.1 e.2.2 ∘ mu op l

theorem mu_append (op : F → A → A → A) (l k : List (Edge F A Q)) :
    mu op (l ++ k) = mu op l ∘ mu op k := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.cons_append, mu, ih]; rfl

theorem wk_append (δ : Q → F × Bool → Q) (l k : List (Edge F A Q)) (r : Q) : ∀ p,
    Wk δ p (l ++ k) r ↔ ∃ q, Wk δ p l q ∧ Wk δ q k r := by
  induction l with
  | nil => intro p; exact ⟨fun h => ⟨p, rfl, h⟩, fun ⟨q, e, h⟩ => by cases (show p = q from e); exact h⟩
  | cons e l ih =>
    intro p
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, a, b⟩ := (ih _).1 h2
      exact ⟨q, ⟨h1, a⟩, b⟩
    · rintro ⟨q, ⟨h1, a⟩, b⟩
      exact ⟨h1, (ih _).2 ⟨q, a, b⟩⟩

theorem Wk.app {δ : Q → F × Bool → Q} {l k : List (Edge F A Q)} {p q r : Q}
    (h : Wk δ p l q) (h' : Wk δ q k r) : Wk δ p (l ++ k) r := (wk_append δ l k r p).2 ⟨q, h, h'⟩

theorem wk_word (op : F → A → A → A) (δ : Q → F × Bool → Q) (l : List (Edge F A Q)) : ∀ p q, Wk δ p l q →
    ∃ v, Phi op v (mu op l) ∧ v.foldl δ p = q := by
  induction l with
  | nil => intro p q h; exact ⟨[], rfl, h⟩
  | cons e l ih =>
    rintro p q ⟨rfl, h⟩
    obtain ⟨v, h1, h2⟩ := ih _ _ h
    exact ⟨e.2.1 :: v, ⟨e.2.2, _, h1, rfl⟩, h2⟩

/-- `m` is the map of some word from the start to `q`. -/
def Rch (op : F → A → A → A) (δ : Q → F × Bool → Q) (q0 q : Q) (m : A → A) : Prop :=
  ∃ v, Phi op v m ∧ v.foldl δ q0 = q

theorem Rch.walk {op : F → A → A → A} {δ : Q → F × Bool → Q} {q0 p q : Q} {m : A → A}
    {l : List (Edge F A Q)} : Rch op δ q0 p m → Wk δ p l q → Rch op δ q0 q (m ∘ mu op l) := by
  rintro ⟨v, h1, rfl⟩ h
  obtain ⟨w, h2, rfl⟩ := wk_word op δ l _ _ h
  exact ⟨v ++ w, (Phi_append op _ _ _).2 ⟨m, _, h1, h2, rfl⟩, by rw [List.foldl_append]⟩

/-- Two walks with the same ends and the same edges act in the same way after any map leading to `q` (Simon's theorem). -/
theorem factF (h2 : Cited.SimonPaths) {op : F → A → A → A} {δ : Q → F × Bool → Q} {q0 : Q}
    (au : Auto op Q δ q0) {p q : Q} {l l' : List (Edge F A Q)} (hl : Wk δ p l q) (hl' : Wk δ p l' q)
    (he : ∀ e, e ∈ l ↔ e ∈ l') {m : A → A} (hm : Rch op δ q0 p m) : m ∘ mu op l = m ∘ mu op l' := by
  refine h2 Q (Edge F A Q) (fun e => e.1) (fun e => δ e.1 e.2.1)
    (fun p _ l l' => ∀ m, Rch op δ q0 p m → m ∘ mu op l = m ∘ mu op l')
    ?_ ?_ ?_ ?_ ?_ ?_ p q l l' hl hl' he m hm
  · intros; rfl
  · intro p q l l' h m hm; exact (h m hm).symm
  · intro p q l l' l'' h h' m hm; exact (h m hm).trans (h' m hm)
  · intro p q r s u l l' w hu _ _ _ h m hm
    have := h _ (hm.walk hu)
    simp only [mu_append]
    exact congrArg (· ∘ mu op w) this
  · rintro p l hl m ⟨v, hv, rfl⟩
    obtain ⟨z, h1, h2⟩ := wk_word op δ l _ _ hl
    rw [mu_append]
    exact (au.L4 v m z z _ _ hv h2 h2 h1 h1).1
  · rintro p l l' hl hl' m ⟨v, hv, rfl⟩
    obtain ⟨z, h1, h2⟩ := wk_word op δ l _ _ hl
    obtain ⟨z', h1', h2'⟩ := wk_word op δ l' _ _ hl'
    rw [mu_append, mu_append]
    exact (au.L4 v m z z' _ _ hv h2 h2' h1 h1').2

/-! ### The strong component of `q` -/

def InK (δ : Q → F × Bool → Q) (q x : Q) : Prop :=
  (∃ w : List (F × Bool), w.foldl δ q = x) ∧ ∃ w : List (F × Bool), w.foldl δ x = q

theorem InK.refl (δ : Q → F × Bool → Q) (q : Q) : InK δ q q := ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩

theorem InK.back {δ : Q → F × Bool → Q} {q x : Q} {u : List (F × Bool)}
    (hx : ∃ w : List (F × Bool), w.foldl δ q = x) (h : InK δ q (u.foldl δ x)) : InK δ q x := by
  obtain ⟨_, w, hw⟩ := h
  exact ⟨hx, u ++ w, by rw [List.foldl_append]; exact hw⟩

/-- `β` is a closed walk at `q` through all edges (x, γ) inside the component. -/
def Full (δ : Q → F × Bool → Q) (q : Q) (β : List (Edge F A Q)) : Prop :=
  Wk δ q β q ∧ ∀ x γ, InK δ q x → InK δ q (δ x γ) → ∃ c, (x, γ, c) ∈ β

theorem Full.conn {δ : Q → F × Bool → Q} {q x y : Q} {β : List (Edge F A Q)} (hβ : Full δ q β)
    (hx : InK δ q x) (hy : InK δ q y) : ∃ l : List (Edge F A Q), Wk δ x l y ∧ ∀ e, e ∈ l → e ∈ β := by
  have key : ∀ (w : List (F × Bool)) x, InK δ q x → InK δ q (w.foldl δ x) →
      ∃ l : List (Edge F A Q), Wk δ x l (w.foldl δ x) ∧ ∀ e, e ∈ l → e ∈ β := by
    intro w
    induction w with
    | nil => intro x _ _; exact ⟨[], rfl, by simp⟩
    | cons γ w ih =>
      intro x hx h
      have hx' : InK δ q (δ x γ) := by
        obtain ⟨u, hu⟩ := hx.1
        exact InK.back (u := w) ⟨u ++ [γ], by rw [List.foldl_append, hu]; rfl⟩ h
      obtain ⟨c, hc⟩ := hβ.2 x γ hx hx'
      obtain ⟨l, h1, h2⟩ := ih _ hx' h
      refine ⟨(x, γ, c) :: l, ⟨rfl, h1⟩, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact hc
      · exact h2 e he
  obtain ⟨w, hw⟩ := hx.2
  obtain ⟨w', hw'⟩ := hy.1
  have e : (w ++ w').foldl δ x = y := by rw [List.foldl_append, hw, hw']
  have := key (w ++ w') x hx (by rw [e]; exact hy)
  rwa [e] at this

theorem lift_word (op : F → A → A → A) (δ : Q → F × Bool → Q) : ∀ (z : List (F × Bool)) (b : A → A) (p : Q),
    Phi op z b → ∃ l : List (Edge F A Q), Wk δ p l (z.foldl δ p) ∧ mu op l = b ∧
      ∀ z₁ γ z₂, z = z₁ ++ γ :: z₂ → ∃ c, (z₁.foldl δ p, γ, c) ∈ l
  | [], b, p, h => ⟨[], rfl, (show b = id from h).symm, by intro z₁ γ z₂ e; simp at e⟩
  | g :: z, _, p, ⟨c, b, h, rfl⟩ => by
      obtain ⟨l, h1, h2, h3⟩ := lift_word op δ z b (δ p g) h
      refine ⟨(p, g, c) :: l, ⟨rfl, h1⟩, by rw [← h2]; rfl, ?_⟩
      intro z₁ γ z₂ e
      cases z₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, _⟩ := e
        exact ⟨c, List.mem_cons_self⟩
      | cons g' z₁ =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, e⟩ := e
        obtain ⟨c', hc⟩ := h3 _ _ _ e
        exact ⟨c', List.mem_cons_of_mem _ hc⟩

/-- A closed walk through all letters of the component that changes nothing. -/
theorem step0 {op : F → A → A → A} {δ : Q → F × Bool → Q} {q0 : Q} (au : Auto op Q δ q0)
    (hQ : Fini Q) (hF : Fini F) {q : Q} {m : A → A} (hm : Rch op δ q0 q m) :
    ∃ β : List (Edge F A Q), Full δ q β ∧ m ∘ mu op β = m := by
  have words : ∀ L : List (Q × (F × Bool)), ∃ z : List (F × Bool), z.foldl δ q = q ∧
      ∀ x γ, (x, γ) ∈ L → InK δ q x → InK δ q (δ x γ) → ∃ z₁ z₂, z = z₁ ++ γ :: z₂ ∧ z₁.foldl δ q = x := by
    intro L
    induction L with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons a L ih =>
      obtain ⟨z, h1, h2⟩ := ih
      obtain ⟨x, γ⟩ := a
      by_cases k : InK δ q x ∧ InK δ q (δ x γ)
      · obtain ⟨⟨⟨u, hu⟩, _⟩, ⟨_, w, hw⟩⟩ := k
        have cl : (u ++ γ :: w).foldl δ q = q := by
          rw [List.foldl_append, hu]; exact hw
        refine ⟨(u ++ γ :: w) ++ z, by rw [List.foldl_append, cl, h1], ?_⟩
        intro x' γ' h kx kx'
        rcases List.mem_cons.1 h with h | h
        · cases h; exact ⟨u, w ++ z, by simp, hu⟩
        · obtain ⟨z₁, z₂, rfl, e⟩ := h2 x' γ' h kx kx'
          exact ⟨(u ++ γ :: w) ++ z₁, z₂, by simp, by rw [List.foldl_append, cl, e]⟩
      · refine ⟨z, h1, ?_⟩
        intro x' γ' h kx kx'
        rcases List.mem_cons.1 h with h | h
        · cases h; exact (k ⟨kx, kx'⟩).elim
        · exact h2 x' γ' h kx kx'
  obtain ⟨L, hL⟩ := hQ.prod (hF.prod Fini.bool)
  obtain ⟨z, h1, h2⟩ := words L
  obtain ⟨v, hv, rfl⟩ := hm
  obtain ⟨b, hb, e⟩ := au.Z v m z hv h1
  obtain ⟨β, w1, w2, w3⟩ := lift_word op δ z b (v.foldl δ q0) hb
  rw [h1] at w1
  refine ⟨β, ⟨w1, fun x γ kx kx' => ?_⟩, by rw [w2, e]⟩
  obtain ⟨z₁, z₂, e, rfl⟩ := h2 x γ (hL _) kx kx'
  exact w3 _ _ _ e

/-! ### Nodes of a tree -/

def ch (d : Bool) (l r : Tree F A) : Tree F A := match d with
  | false => l
  | true => r

theorem val_ch (op : F → A → A → A) (f : F) (d : Bool) (l r : Tree F A) :
    val op (.node f l r) = side op (f, d) (val op (ch (!d) l r)) (val op (ch d l r)) := by
  cases d <;> rfl

/-- `At t p s`: the subtree of `t` at the path `p` is `s`. -/
inductive At : Tree F A → List (F × Bool) → Tree F A → Prop where
  | nil (t) : At t [] t
  | cons (f d l r p s) : At (ch d l r) p s → At (.node f l r) ((f, d) :: p) s

theorem mem_entries_node {f : F} {l r : Tree F A} {w : List (F × Bool)} {a : A} :
    (w, a) ∈ entries (.node f l r) ↔ ∃ d u, w = (f, d) :: u ∧ (u, a) ∈ entries (ch d l r) := by
  simp only [entries, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨u, b⟩, h, rfl, rfl⟩ | ⟨⟨u, b⟩, h, rfl, rfl⟩)
    · exact ⟨false, u, rfl, h⟩
    · exact ⟨true, u, rfl, h⟩
  · rintro ⟨d, u, rfl, h⟩
    cases d
    · exact .inl ⟨_, h, rfl, rfl⟩
    · exact .inr ⟨_, h, rfl, rfl⟩

theorem entry_leaf {a : A} : ∀ {t : Tree F A} {p : List (F × Bool)}, (p, a) ∈ entries t ↔ At t p (.leaf a) := by
  intro t
  induction t with
  | leaf b =>
    intro p
    simp only [entries, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .nil _
    · intro h; cases h; exact ⟨rfl, rfl⟩
  | node f l r ihl ihr =>
    intro p
    rw [mem_entries_node]
    constructor
    · rintro ⟨d, u, rfl, h⟩
      refine .cons _ _ _ _ _ _ ?_
      cases d
      · exact ihl.1 h
      · exact ihr.1 h
    · intro h
      cases h with
      | cons _ d _ _ p _ h =>
        refine ⟨d, p, rfl, ?_⟩
        cases d
        · exact ihl.2 h
        · exact ihr.2 h

theorem entry_node {f : F} {d : Bool} {u : List (F × Bool)} {a : A} : ∀ {p : List (F × Bool)} {t : Tree F A},
    (p ++ (f, d) :: u, a) ∈ entries t ↔ ∃ l r, At t p (.node f l r) ∧ (u, a) ∈ entries (ch d l r) := by
  intro p
  induction p with
  | nil =>
    intro t
    constructor
    · intro h
      cases t with
      | leaf b => simp [entries] at h
      | node g l r =>
        obtain ⟨d', u', e, h⟩ := mem_entries_node.1 h
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
        exact ⟨l, r, .nil _, h⟩
    · rintro ⟨l, r, h, h'⟩
      cases h
      exact mem_entries_node.2 ⟨d, u, rfl, h'⟩
  | cons g p ih =>
    intro t
    constructor
    · intro h
      cases t with
      | leaf b => simp [entries] at h
      | node g' l r =>
        obtain ⟨d', u', e, h⟩ := mem_entries_node.1 h
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨l', r', h1, h2⟩ := ih.1 h
        exact ⟨l', r', .cons _ _ _ _ _ _ h1, h2⟩
    · rintro ⟨l, r, h, h'⟩
      cases h with
      | cons g' d' l' r' _ _ h =>
        exact mem_entries_node.2 ⟨d', _, rfl, ih.2 ⟨l, r, h, h'⟩⟩

/-! ### Hanging edges -/

open Classical in
/-- The hanging edges of `t`, read from the state `x`. -/
noncomputable def H (op : F → A → A → A) (δ : Q → F × Bool → Q) (q : Q) : Tree F A → Q → List (Edge F A Q)
  | .leaf _, _ => []
  | .node f l r, x =>
      (if InK δ q (δ x (f, false)) then (x, (f, false), val op r) :: H op δ q l (δ x (f, false)) else []) ++
      (if InK δ q (δ x (f, true)) then (x, (f, true), val op l) :: H op δ q r (δ x (f, true)) else [])

theorem mem_H {op : F → A → A → A} {δ : Q → F × Bool → Q} {q x : Q} {f : F} {l r : Tree F A} {e : Edge F A Q} :
    e ∈ H op δ q (.node f l r) x ↔ ∃ d, InK δ q (δ x (f, d)) ∧
      (e = (x, (f, d), val op (ch (!d) l r)) ∨ e ∈ H op δ q (ch d l r) (δ x (f, d))) := by
  have aux : ∀ (P : Prop) [Decidable P] (a : Edge F A Q) (L : List (Edge F A Q)),
      e ∈ (if P then a :: L else []) ↔ P ∧ (e = a ∨ e ∈ L) := by
    intro P _ a L; by_cases h : P <;> simp [h]
  simp only [H, List.mem_append, aux]
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨d, h⟩
    cases d
    · exact .inl h
    · exact .inr h

theorem mem_H_path {op : F → A → A → A} {δ : Q → F × Bool → Q} {q : Q} {e : Edge F A Q} :
    ∀ {t : Tree F A} {x : Q}, InK δ q x → (e ∈ H op δ q t x ↔ ∃ p f d l r, At t p (.node f l r) ∧
      InK δ q (p.foldl δ x) ∧ InK δ q (δ (p.foldl δ x) (f, d)) ∧
      e = (p.foldl δ x, (f, d), val op (ch (!d) l r))) := by
  intro t
  induction t with
  | leaf b =>
    intro x _
    constructor
    · intro h; simp [H] at h
    · rintro ⟨p, f, d, l, r, h, _⟩; cases h
  | node f l r ihl ihr =>
    intro x hx
    rw [mem_H]
    constructor
    · rintro ⟨d, k, h | h⟩
      · exact ⟨[], f, d, l, r, .nil _, hx, k, h⟩
      · cases d
        · obtain ⟨p, f', d', l', r', h1, h2⟩ := (ihl k).1 h
          exact ⟨(f, false) :: p, f', d', l', r', .cons _ _ _ _ _ _ h1, h2⟩
        · obtain ⟨p, f', d', l', r', h1, h2⟩ := (ihr k).1 h
          exact ⟨(f, true) :: p, f', d', l', r', .cons _ _ _ _ _ _ h1, h2⟩
    · rintro ⟨p, f', d', l', r', h1, h2, h3, h4⟩
      cases h1 with
      | nil => exact ⟨d', h3, .inl h4⟩
      | cons _ d _ _ p _ h1 =>
        have k : InK δ q (δ x (f, d)) := by
          obtain ⟨u, hu⟩ := hx.1
          exact InK.back (u := p) ⟨u ++ [(f, d)], by rw [List.foldl_append, hu]; rfl⟩ h2
        refine ⟨d, k, .inr ?_⟩
        cases d
        · exact (ihl k).2 ⟨p, f', d', l', r', h1, h2, h3, h4⟩
        · exact (ihr k).2 ⟨p, f', d', l', r', h1, h2, h3, h4⟩

/-- All hanging edges of `t` can be added to a walk without changing the value of `t`. -/
theorem lemma4 (h2 : Cited.SimonPaths) {op : F → A → A → A} {δ : Q → F × Bool → Q} {q0 q : Q}
    (au : Auto op Q δ q0) {β : List (Edge F A Q)} (hβ : Full δ q β) {m : A → A} (hm : Rch op δ q0 q m) :
    ∀ (t : Tree F A) (x : Q) (W : List (Edge F A Q)), Wk δ q W x → (∀ e, e ∈ β → e ∈ W) →
      ∃ L, Wk δ x L x ∧ (∀ e, e ∈ W ++ L ↔ e ∈ W ∨ e ∈ H op δ q t x) ∧
        m (mu op W (mu op L (val op t))) = m (mu op W (val op t)) := by
  intro t
  induction t with
  | leaf a => intro x W _ _; exact ⟨[], rfl, by simp [H], rfl⟩
  | node f l r ihl ihr =>
    have one : ∀ d x (W : List (Edge F A Q)), Wk δ q W x → (∀ e, e ∈ β → e ∈ W) →
        ∃ L, Wk δ x L x ∧ (∀ e, e ∈ W ++ L ↔ e ∈ W ∨ (InK δ q (δ x (f, d)) ∧
          (e = (x, (f, d), val op (ch (!d) l r)) ∨ e ∈ H op δ q (ch d l r) (δ x (f, d))))) ∧
        m (mu op W (mu op L (val op (.node f l r)))) = m (mu op W (val op (.node f l r))) := by
      intro d x W hW hs
      by_cases k : InK δ q (δ x (f, d))
      · let b := val op (ch (!d) l r)
        let E : Edge F A Q := (x, (f, d), b)
        have hx : InK δ q x := by
          obtain ⟨v, _, hv⟩ := wk_word op δ W _ _ hW
          exact InK.back (u := [(f, d)]) ⟨v, hv⟩ k
        have hE : Wk δ x [E] (δ x (f, d)) := ⟨rfl, rfl⟩
        have ih : ∃ L, Wk δ (δ x (f, d)) L (δ x (f, d)) ∧ (∀ e, e ∈ (W ++ [E]) ++ L ↔ e ∈ (W ++ [E]) ∨
            e ∈ H op δ q (ch d l r) (δ x (f, d))) ∧
            m (mu op (W ++ [E]) (mu op L (val op (ch d l r)))) = m (mu op (W ++ [E]) (val op (ch d l r))) := by
          have hs' : ∀ e, e ∈ β → e ∈ W ++ [E] := fun e he => List.mem_append.2 (.inl (hs e he))
          cases d
          · exact ihl _ _ (hW.app hE) hs'
          · exact ihr _ _ (hW.app hE) hs'
        obtain ⟨L₁, w1, e1, v1⟩ := ih
        obtain ⟨ρ, wρ, sρ⟩ := hβ.conn k hx
        refine ⟨[E] ++ (L₁ ++ ρ), hE.app (w1.app wρ), ?_, ?_⟩
        · intro e
          have := e1 e
          simp only [List.mem_append, List.mem_singleton] at this ⊢
          constructor
          · rintro (h | h | h | h)
            · exact .inl h
            · exact .inr ⟨k, .inl h⟩
            · rcases this.1 (.inr h) with (h | h) | h
              · exact .inl h
              · exact .inr ⟨k, .inl h⟩
              · exact .inr ⟨k, .inr h⟩
            · exact .inl (hs e (sρ e h))
          · rintro (h | ⟨_, h | h⟩)
            · exact .inl h
            · exact .inr (.inl h)
            · rcases this.2 (.inr h) with (h | h) | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (.inl h))
        · have F1 := factF h2 au (l := (W ++ [E]) ++ (L₁ ++ (ρ ++ [E]))) (l' := (W ++ [E]) ++ L₁)
            ((hW.app hE).app (w1.app (wρ.app hE))) ((hW.app hE).app w1) (by
              intro e
              have := sρ e
              have := hs e
              simp only [List.mem_append, List.mem_singleton]
              grind) hm
          have F2 := congrFun F1 (val op (ch d l r))
          simp only [mu_append] at F2 v1 ⊢
          rw [val_ch op f d l r]
          exact F2.trans v1
      · exact ⟨[], rfl, by simp [k], rfl⟩
    intro x W hW hs
    obtain ⟨L, a1, a2, a3⟩ := one false x W hW hs
    obtain ⟨L', b1, b2, b3⟩ := one true x (W ++ L) (hW.app a1) (fun e he => List.mem_append.2 (.inl (hs e he)))
    refine ⟨L ++ L', a1.app b1, ?_, ?_⟩
    · intro e
      rw [← List.append_assoc, b2, a2, mem_H, or_assoc]
      apply or_congr Iff.rfl
      constructor
      · rintro (h | h)
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      · rintro ⟨d, h⟩
        cases d
        · exact .inl h
        · exact .inr h
    · rw [mu_append] at b3 ⊢
      exact b3.trans a3

/-! ### Types -/

/-- The path word `w` read from `q` passes the state `x`, takes `γ` and goes on with a word in the class `S`. -/
def Item (op : F → A → A → A) (δ : Q → F × Bool → Q) (q : Q) (w : List (F × Bool))
    (x : Q) (γ : F × Bool) (S : (A → A) → Prop) : Prop :=
  ∃ p u, w = p ++ γ :: u ∧ p.foldl δ q = x ∧ S = Phi op u

def Cl (op : F → A → A → A) (δ : Q → F × Bool → Q) (q : Q) (w w' : List (F × Bool)) : Prop :=
  w.foldl δ q = w'.foldl δ q ∧ ∀ x γ S, Item op δ q w x γ S ↔ Item op δ q w' x γ S

/-- Half of the equality of the types of `t` and `t'` at `q`. -/
def Sub (op : F → A → A → A) (δ : Q → F × Bool → Q) (q : Q) (t t' : Tree F A) : Prop :=
  ∀ w a, (w, a) ∈ entries t → ∃ w', (w', a) ∈ entries t' ∧ Cl op δ q w w'

/-- A leaf below a node of `t` is matched by a leaf below a node of `t'` with the same state and operation. -/
theorem Sub.below {op : F → A → A → A} {δ : Q → F × Bool → Q} {q : Q} {t t' : Tree F A}
    (h : Sub op δ q t t') {p : List (F × Bool)} {f : F} {l r : Tree F A} (ht : At t p (.node f l r))
    (d : Bool) {u : List (F × Bool)} {a : A} (hu : (u, a) ∈ entries (ch d l r)) :
    ∃ p' l' r' u', At t' p' (.node f l' r') ∧ p'.foldl δ q = p.foldl δ q ∧ (u', a) ∈ entries (ch d l' r') ∧
      Phi op u' = Phi op u ∧ Cl op δ q (p ++ (f, d) :: u) (p' ++ (f, d) :: u') := by
  obtain ⟨w', hw, c⟩ := h _ _ (entry_node.2 ⟨l, r, ht, hu⟩)
  obtain ⟨p', u', rfl, e1, e2⟩ := (c.2 (p.foldl δ q) (f, d) (Phi op u)).1 ⟨p, u, rfl, rfl, rfl⟩
  obtain ⟨l', r', h1, h2⟩ := entry_node.1 hw
  exact ⟨p', l', r', u', h1, e1, h2, e2.symm, c⟩

/-- A walk with the hanging edges of `t` also absorbs those of every `t'` with the same type. This uses (N). -/
theorem lemma5 (h2 : Cited.SimonPaths) {op : F → A → A → A} (hN : CondN op) {δ : Q → F × Bool → Q} {q0 q : Q}
    (au : Auto op Q δ q0) {β : List (Edge F A Q)} (hβ : Full δ q β) {m : A → A} (hm : Rch op δ q0 q m)
    {t t' : Tree F A} (hs : Sub op δ q t' t) {W : List (Edge F A Q)} (hW : Wk δ q W q)
    (sβ : ∀ e, e ∈ β → e ∈ W) (sH : ∀ e, e ∈ H op δ q t q → e ∈ W) :
    ∀ e, e ∈ H op δ q t' q → ∃ L, Wk δ q L q ∧ e ∈ L ∧ (∀ e', e' ∈ L → e' ∈ W ∨ e' = e) ∧
      m ∘ mu op W ∘ mu op L = m ∘ mu op W := by
  intro e he
  obtain ⟨p', f, d, l', r', at', kx, kx', rfl⟩ := (mem_H_path (InK.refl δ q)).1 he
  let x := p'.foldl δ q
  obtain ⟨r₁, w1, s1⟩ := hβ.conn (InK.refl δ q) kx
  obtain ⟨r₂, w2, s2⟩ := hβ.conn kx' kx
  obtain ⟨r₃, w3, s3⟩ := hβ.conn kx (InK.refl δ q)
  let M := m ∘ mu op (W ++ r₁)
  have hM : Rch op δ q0 x M := hm.walk (hW.app w1)
  -- edges already used are absorbed
  have abs : ∀ b, (x, (f, d), b) ∈ W → M ∘ side op (f, d) b ∘ mu op r₂ = M := by
    intro b hb
    have := factF h2 au (l := (W ++ r₁) ++ ((x, (f, d), b) :: r₂)) (l' := W ++ r₁)
      ((hW.app w1).app ⟨rfl, w2⟩) (hW.app w1) (by
        intro e
        have := s1 e; have := s2 e; have := sβ e
        simp only [List.mem_append, List.mem_cons]
        grind) hm
    rw [mu_append] at this
    exact this
  obtain ⟨c0, hc0⟩ := hβ.2 x (f, d) kx kx'
  obtain ⟨vM, pM, _⟩ := hM
  obtain ⟨vR, pR, _⟩ := wk_word op δ r₂ _ _ w2
  have new : M ∘ side op (f, d) (val op (ch (!d) l' r')) ∘ mu op r₂ = M := by
    refine hN vM vR (f, d) M (mu op r₂) pM pR ⟨c0, abs c0 (sβ _ hc0)⟩ (ch (!d) l' r') ?_
    rintro ⟨u, a⟩ hu
    obtain ⟨p, l, r, u', h1, h2', h3, h4, _⟩ := hs.below at' (!d) hu
    obtain ⟨θ, hθ, e⟩ := val_of_entry op _ _ _ h3
    refine ⟨θ, by rw [← h4]; exact hθ, ?_⟩
    show M ∘ side op (f, d) (θ a) ∘ mu op r₂ = M
    rw [← e]
    apply abs
    apply sH
    exact (mem_H_path (InK.refl δ q)).2 ⟨p, f, d, l, r, h1, by rw [h2']; exact kx, by rw [h2']; exact kx',
      by rw [h2']⟩
  refine ⟨r₁ ++ ((x, (f, d), val op (ch (!d) l' r')) :: (r₂ ++ r₃)), w1.app ⟨rfl, w2.app w3⟩, by simp [x], ?_, ?_⟩
  · intro e' h
    have := s1 e'; have := s2 e'; have := s3 e'; have := sβ e'
    simp only [List.mem_append, List.mem_cons] at h
    grind
  · have back := factF h2 au (l := (W ++ r₁) ++ r₃) (l' := W) ((hW.app w1).app w3) hW (by
        intro e
        have := s1 e; have := s3 e; have := sβ e
        simp only [List.mem_append]
        grind) hm
    funext y
    have n := congrFun new (mu op r₃ y)
    have b := congrFun back y
    simp only [M, mu_append, mu, Function.comp] at n b ⊢
    exact n.trans b

end OneLayer
