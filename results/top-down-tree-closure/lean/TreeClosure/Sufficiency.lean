import TreeClosure.Necessity
import TreeClosure.Walks
/-! Sufficiency of (S) and (N). -/
namespace OneLayer
variable {F A Q : Type}

/-- One walk `W` that absorbs both trees. -/
theorem absorb (h2 : Cited.SimonPaths) {op : F → A → A → A} (hN : CondN op) {δ : Q → F × Bool → Q} {q0 q : Q}
    (au : Auto op Q δ q0) (hQ : Fini Q) (hF : Fini F) {m : A → A} (hm : Rch op δ q0 q m)
    {t t' : Tree F A} (h : Sub op δ q t t') (h' : Sub op δ q t' t) :
    ∃ β W : List (Edge F A Q), Full δ q β ∧ Wk δ q W q ∧ (∀ e, e ∈ β → e ∈ W) ∧
      (∀ e, e ∈ H op δ q t q → e ∈ W) ∧ (∀ e, e ∈ H op δ q t' q → e ∈ W) ∧
      m (mu op W (val op t)) = m (val op t) ∧ m (mu op W (val op t')) = m (val op t') := by
  obtain ⟨β, hβ, eβ⟩ := step0 au hQ hF hm
  have half : ∀ t t' : Tree F A, Sub op δ q t' t → ∃ W : List (Edge F A Q), Wk δ q W q ∧
      (∀ e, e ∈ W ↔ e ∈ β ∨ e ∈ H op δ q t q ∨ e ∈ H op δ q t' q) ∧
      m (mu op W (val op t)) = m (val op t) := by
    intro t t' hs
    obtain ⟨L, l1, l2, l3⟩ := lemma4 h2 au hβ hm t q β hβ.1 (fun _ h => h)
    have b0 := congrFun eβ (val op t)
    have v0 : m (mu op (β ++ L) (val op t)) = m (val op t) := by
      rw [mu_append]; exact l3.trans b0
    have five := lemma5 h2 hN au hβ hm hs (hβ.1.app l1) (fun e h => (l2 e).2 (.inl h)) (fun e h => (l2 e).2 (.inr h))
    have all : ∀ S : List (Edge F A Q), (∀ e, e ∈ S → e ∈ H op δ q t' q) → ∃ N, Wk δ q N q ∧
        (∀ e, e ∈ S → e ∈ N) ∧ (∀ e, e ∈ N → e ∈ β ++ L ∨ e ∈ S) ∧
        m ∘ mu op (β ++ L) ∘ mu op N = m ∘ mu op (β ++ L) := by
      intro S
      induction S with
      | nil => intro _; exact ⟨[], rfl, by simp, by simp, rfl⟩
      | cons e S ih =>
        intro hS
        obtain ⟨N, n1, n2, n3, n4⟩ := ih (fun e h => hS e (List.mem_cons_of_mem _ h))
        obtain ⟨K, k1, k2, k3, k4⟩ := five e (hS e List.mem_cons_self)
        refine ⟨K ++ N, k1.app n1, ?_, ?_, ?_⟩
        · intro e' h
          rcases List.mem_cons.1 h with rfl | h
          · exact List.mem_append.2 (.inl k2)
          · exact List.mem_append.2 (.inr (n2 _ h))
        · intro e' h
          rcases List.mem_append.1 h with h | h
          · exact (k3 e' h).imp id (fun h => List.mem_cons.2 (.inl h))
          · exact (n3 e' h).imp id (List.mem_cons_of_mem _)
        · rw [mu_append op K N]
          funext y
          exact (congrFun k4 (mu op N y)).trans (congrFun n4 y)
    obtain ⟨N, n1, n2, n3, n4⟩ := all _ (fun _ h => h)
    refine ⟨(β ++ L) ++ N, (hβ.1.app l1).app n1, ?_, ?_⟩
    · intro e
      have := l2 e; have := n2 e; have := n3 e
      rw [List.mem_append]
      grind
    · rw [mu_append]; exact (congrFun n4 (val op t)).trans v0
  obtain ⟨W, w1, w2, w3⟩ := half t t' h'
  obtain ⟨W', w1', w2', w3'⟩ := half t' t h
  have same := factF h2 au w1 w1' (by intro e; rw [w2, w2']; grind) hm
  refine ⟨β, W, hβ, w1, fun e h => (w2 e).2 (.inl h), fun e h => (w2 e).2 (.inr (.inl h)),
    fun e h => (w2 e).2 (.inr (.inr h)), w3, ?_⟩
  exact (congrFun same (val op t')).trans w3'

/-- The walk along the path to a node uses hanging edges only. -/
theorem path_walk {op : F → A → A → A} {δ : Q → F × Bool → Q} {q : Q} {t s : Tree F A}
    {p : List (F × Bool)} (h : At t p s) : ∀ {x : Q}, InK δ q x → InK δ q (p.foldl δ x) →
    ∃ Y : List (Edge F A Q), Wk δ x Y (p.foldl δ x) ∧ (∀ e, e ∈ Y → e ∈ H op δ q t x) ∧
      val op t = mu op Y (val op s) := by
  induction h with
  | nil t => intro x _ _; exact ⟨[], rfl, by simp, rfl⟩
  | cons f d l r p s _ ih =>
    intro x hx hp
    have k : InK δ q (δ x (f, d)) := by
      obtain ⟨u, hu⟩ := hx.1
      exact InK.back (u := p) ⟨u ++ [(f, d)], by rw [List.foldl_append, hu]; rfl⟩ hp
    obtain ⟨Y, y1, y2, y3⟩ := ih k hp
    refine ⟨(x, (f, d), val op (ch (!d) l r)) :: Y, ⟨rfl, y1⟩, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact mem_H.2 ⟨d, k, .inl rfl⟩
      · exact mem_H.2 ⟨d, k, .inr (y2 e he)⟩
    · rw [val_ch op f d l r, y3]; rfl

/-- The deepest node on some path inside the component. -/
theorem terminal (δ : Q → F × Bool → Q) (q : Q) : ∀ (t : Tree F A) (x : Q), InK δ q x →
    ∃ p s, At t p s ∧ InK δ q (p.foldl δ x) ∧ ((∃ a, s = .leaf a) ∨
      ∃ f l r, s = .node f l r ∧ ∀ d, ¬ InK δ q (δ (p.foldl δ x) (f, d))) := by
  intro t
  induction t with
  | leaf a => intro x hx; exact ⟨[], _, .nil _, hx, .inl ⟨a, rfl⟩⟩
  | node f l r ihl ihr =>
    intro x hx
    by_cases k : InK δ q (δ x (f, false))
    · obtain ⟨p, s, h1, h2⟩ := ihl _ k
      exact ⟨(f, false) :: p, s, .cons _ _ _ _ _ _ h1, h2⟩
    by_cases k' : InK δ q (δ x (f, true))
    · obtain ⟨p, s, h1, h2⟩ := ihr _ k'
      exact ⟨(f, true) :: p, s, .cons _ _ _ _ _ _ h1, h2⟩
    · refine ⟨[], _, .nil _, hx, .inr ⟨f, l, r, rfl, fun d => ?_⟩⟩
      cases d
      · exact k
      · exact k'

/-- Some node of `t` inside the component has both children inside. -/
def Branching (δ : Q → F × Bool → Q) (q x : Q) (t : Tree F A) : Prop :=
  ∃ p f l r, At t p (.node f l r) ∧ InK δ q (p.foldl δ x) ∧ ∀ d, InK δ q (δ (p.foldl δ x) (f, d))

/-- Without branching the last node inside the component is unique. -/
theorem unique {δ : Q → F × Bool → Q} {q : Q} {t s : Tree F A} {p : List (F × Bool)} (h : At t p s) :
    ∀ {x p' f l r f' l' r'}, InK δ q x → ¬ Branching δ q x t → s = .node f l r → At t p' (.node f' l' r') →
      InK δ q (p.foldl δ x) → InK δ q (p'.foldl δ x) → (∀ d, ¬ InK δ q (δ (p.foldl δ x) (f, d))) →
      (∀ d, ¬ InK δ q (δ (p'.foldl δ x) (f', d))) → p = p' ∧ s = .node f' l' r' := by
  have step : ∀ {x f d p}, InK δ q x → InK δ q (((f, d) :: p : List (F × Bool)).foldl δ x) → InK δ q (δ x (f, d)) := by
    intro x f d p hx hp
    obtain ⟨u, hu⟩ := hx.1
    exact InK.back (u := p) ⟨u ++ [(f, d)], by rw [List.foldl_append, hu]; rfl⟩ hp
  induction h with
  | nil t =>
    intro x p' f l r f' l' r' hx nb e h' _ k' n _
    subst e
    cases h' with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ d _ _ p _ h' => exact (n d (step hx k')).elim
  | cons g d l0 r0 p s hs ih =>
    intro x p' f l r f' l' r' hx nb e h' k k' n n'
    cases h' with
    | nil => exact (n' d (step hx k)).elim
    | cons _ d' _ _ p' _ h' =>
      by_cases dd : d = d'
      · subst dd
        have := ih (step hx k) (fun ⟨p, f, l, r, a, b⟩ => nb ⟨(g, d) :: p, f, l, r, .cons _ _ _ _ _ _ a, b⟩)
          e h' k k' n n'
        exact ⟨by rw [this.1], this.2⟩
      · refine (nb ⟨[], g, l0, r0, .nil _, hx, fun c => ?_⟩).elim
        have a := step hx k
        have b := step hx k'
        cases c <;> cases d <;> cases d' <;> first | exact a | exact b | exact (dd rfl).elim

theorem cl_restrict {op : F → A → A → A} {δ : Q → F × Bool → Q} {q : Q} {p p' u u' : List (F × Bool)}
    {γ : F × Bool} (hp : InK δ q (p.foldl δ q)) (e : p.foldl δ q = p'.foldl δ q)
    (out : ¬ InK δ q (δ (p.foldl δ q) γ)) (h : Cl op δ q (p ++ γ :: u) (p' ++ γ :: u')) :
    Cl op δ (δ (p.foldl δ q) γ) u u' := by
  have half : ∀ {p p' u u' : List (F × Bool)}, InK δ q (p.foldl δ q) → p.foldl δ q = p'.foldl δ q →
      ¬ InK δ q (δ (p.foldl δ q) γ) →
      (∀ x γ' S, Item op δ q (p ++ γ :: u) x γ' S → Item op δ q (p' ++ γ :: u') x γ' S) →
      ∀ x γ' S, Item op δ (δ (p.foldl δ q) γ) u x γ' S → Item op δ (δ (p.foldl δ q) γ) u' x γ' S := by
    rintro p p' u u' hp e out h y g S ⟨p₁, u₁, rfl, rfl, rfl⟩
    have ny : ¬ InK δ q (p₁.foldl δ (δ (p.foldl δ q) γ)) := fun k =>
      out (InK.back (u := p₁) ⟨p ++ [γ], by rw [List.foldl_append]; rfl⟩ k)
    obtain ⟨p₂, u₂, h1, h2, h3⟩ := h (p₁.foldl δ (δ (p.foldl δ q) γ)) g (Phi op u₁)
      ⟨p ++ γ :: p₁, u₁, by simp, by rw [List.foldl_append]; rfl, rfl⟩
    rcases List.append_eq_append_iff.1 h1 with ⟨as, rfl, h4⟩ | ⟨bs, rfl, h4⟩
    · cases as with
      | nil =>
        rw [List.append_nil, ← e] at h2
        exact (ny (h2 ▸ hp)).elim
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        refine ⟨as, u₂, rfl, ?_, h3⟩
        rw [← h2, List.foldl_append, e]; rfl
    · refine (ny ?_).elim
      rw [← h2]
      rw [e, List.foldl_append] at hp
      exact InK.back (u := bs) ⟨p₂, rfl⟩ hp
  refine ⟨?_, fun x g S => ⟨half hp e out (fun x g S => (h.2 x g S).1) x g S, ?_⟩⟩
  · have := h.1
    rw [List.foldl_append, List.foldl_append, ← e] at this
    exact this
  · have := half (p := p') (p' := p) (u := u') (u' := u) (e ▸ hp) e.symm (e ▸ out) (fun x g S => (h.2 x g S).2) x g S
    rwa [← e] at this

/-- Types restrict to the children of the last node. -/
theorem sub_restrict {op : F → A → A → A} {δ : Q → F × Bool → Q} {q : Q} {t t' : Tree F A}
    (h : Sub op δ q t t') (nb : ¬ Branching δ q q t') {p p' : List (F × Bool)} {f : F} {l r l' r' : Tree F A}
    (ht : At t p (.node f l r)) (ht' : At t' p' (.node f l' r')) (e : p.foldl δ q = p'.foldl δ q)
    (hp : InK δ q (p.foldl δ q)) (out : ∀ d, ¬ InK δ q (δ (p.foldl δ q) (f, d))) (d : Bool) :
    Sub op δ (δ (p.foldl δ q) (f, d)) (ch d l r) (ch d l' r') := by
  intro u a hu
  obtain ⟨p₂, l₂, r₂, u', h1, h2, h3, _, c⟩ := h.below ht d hu
  have := unique h1 (InK.refl δ q) nb rfl ht' (h2 ▸ hp) (e ▸ hp) (h2 ▸ out) (e ▸ out)
  obtain ⟨_, k⟩ := this
  cases k
  exact ⟨u', h3, cl_restrict hp h2.symm (out d) c⟩

def size : Tree F A → Nat
  | .leaf _ => 0
  | .node _ l r => size l + size r + 1

theorem At.size {t s : Tree F A} {p : List (F × Bool)} (h : At t p s) : size s ≤ size t := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons f d l r p s _ ih => cases d <;> simp only [ch, OneLayer.size] at ih ⊢ <;> omega

/-- Trees with the same type at `q` have the same value after every map leading to `q`. Induction on the size of `t`. -/
theorem prop3 (h2 : Cited.SimonPaths) {op : F → A → A → A} (hN : CondN op) {δ : Q → F × Bool → Q} {q0 : Q}
    (au : Auto op Q δ q0) (hQ : Fini Q) (hF : Fini F) : ∀ (n : Nat) (t t' : Tree F A) (q : Q) (m : A → A),
    size t < n → Rch op δ q0 q m → Sub op δ q t t' → Sub op δ q t' t → m (val op t) = m (val op t') := by
  intro n
  induction n with
  | zero => intro t _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro t t' q m hn hm h h'
  obtain ⟨β, W, hβ, hW, sβ, sH, sH', v, v'⟩ := absorb h2 hN au hQ hF hm h h'
  rw [← v, ← v']
  have K0 := InK.refl δ q
  -- values can be read at any two nodes with the same state
  have read : ∀ {p p' s s'}, At t p s → At t' p' s' → InK δ q (p.foldl δ q) → p.foldl δ q = p'.foldl δ q →
      ∃ X : List (Edge F A Q), Wk δ q X (p.foldl δ q) ∧ (∀ e, e ∈ X ↔ e ∈ W) ∧
        m (mu op W (val op t)) = m (mu op X (val op s)) ∧ m (mu op W (val op t')) = m (mu op X (val op s')) := by
    intro p p' s s' a a' k e
    obtain ⟨Y, y1, y2, y3⟩ := path_walk (op := op) a K0 k
    obtain ⟨Y', y1', y2', y3'⟩ := path_walk (op := op) a' K0 (e ▸ k)
    rw [← e] at y1'
    have E : ∀ e, e ∈ W ++ Y ↔ e ∈ W := fun e => by
      have := y2 e; have := sH e; rw [List.mem_append]; grind
    have E' : ∀ e, e ∈ W ++ Y' ↔ e ∈ W := fun e => by
      have := y2' e; have := sH' e; rw [List.mem_append]; grind
    refine ⟨W ++ Y, hW.app y1, E, by rw [y3, mu_append]; rfl, ?_⟩
    have := congrFun (factF h2 au (hW.app y1') (hW.app y1) (fun e => (E' e).trans (E e).symm) hm) (val op s')
    refine Eq.trans ?_ this
    rw [y3', mu_append]; rfl
  -- some node inside the component has both children inside
  have branch : ∀ {p p' f l r l' r'}, At t p (.node f l r) → At t' p' (.node f l' r') → InK δ q (p.foldl δ q) →
      p.foldl δ q = p'.foldl δ q → (∀ d, InK δ q (δ (p.foldl δ q) (f, d))) →
      m (mu op W (val op t)) = m (mu op W (val op t')) := by
    intro p p' f l r l' r' a a' k e kk
    obtain ⟨X, x1, x2, x3, x4⟩ := read a a' k e
    rw [x3, x4]
    have swap : ∀ d z, m (mu op X (side op (f, d) (val op (ch (!d) l r)) z)) =
        m (mu op X (side op (f, d) (val op (ch (!d) l' r')) z)) := by
      intro d z
      have m1 : (p.foldl δ q, (f, d), val op (ch (!d) l r)) ∈ W :=
        sH _ ((mem_H_path K0).2 ⟨p, f, d, l, r, a, k, kk d, rfl⟩)
      have m2 : (p.foldl δ q, (f, d), val op (ch (!d) l' r')) ∈ W :=
        sH' _ ((mem_H_path K0).2 ⟨p', f, d, l', r', a', e ▸ k, e ▸ kk d, by rw [e]⟩)
      have := factF h2 au (l := X ++ [(p.foldl δ q, (f, d), val op (ch (!d) l r))])
        (l' := X ++ [(p.foldl δ q, (f, d), val op (ch (!d) l' r'))]) (q := δ (p.foldl δ q) (f, d))
        (x1.app ⟨rfl, rfl⟩) (x1.app ⟨rfl, rfl⟩) (by
          intro e; have := x2 e
          simp only [List.mem_append, List.mem_singleton]; grind) hm
      have := congrFun this z
      simp only [mu_append] at this
      exact this
    exact (swap true (val op r)).trans (swap false (val op l'))
  by_cases b : Branching δ q q t
  · obtain ⟨p, f, l, r, a, k, kk⟩ := b
    obtain ⟨u, c, hu⟩ := exists_entry (ch false l r)
    obtain ⟨p', l', r', _, a', e, _⟩ := h.below a false hu
    exact branch a a' k e.symm kk
  by_cases b' : Branching δ q q t'
  · obtain ⟨p', f, l', r', a', k, kk⟩ := b'
    obtain ⟨u, c, hu⟩ := exists_entry (ch false l' r')
    obtain ⟨p, l, r, _, a, e, _⟩ := h'.below a' false hu
    exact branch a a' (e ▸ k) e (e ▸ kk)
  -- the nodes inside the component form one path
  obtain ⟨p, s, a, k, ⟨c, rfl⟩ | ⟨f, l, r, rfl, out⟩⟩ := terminal δ q t q K0
  · obtain ⟨p', hp', e, _⟩ := h _ _ (entry_leaf.2 a)
    obtain ⟨X, _, _, x3, x4⟩ := read a (entry_leaf.1 hp') k e
    rw [x3, x4]
  · obtain ⟨u, c, hu⟩ := exists_entry (ch false l r)
    obtain ⟨p', l', r', _, a', e, _⟩ := h.below a false hu
    obtain ⟨X, x1, _, x3, x4⟩ := read a a' k e.symm
    rw [x3, x4]
    have sz := a.size
    simp only [size] at sz
    have mX := hm.walk x1
    have child : ∀ d z, size (ch d l r) < n → m (mu op X (side op (f, d) z (val op (ch d l r)))) =
        m (mu op X (side op (f, d) z (val op (ch d l' r')))) := by
      intro d z hz
      have s1 := sub_restrict h b' a a' e.symm k out d
      have s2 := sub_restrict h' b a' a e (e.symm ▸ k) (e.symm ▸ out) d
      rw [e] at s2
      exact ih _ _ (δ (p.foldl δ q) (f, d)) ((m ∘ mu op X) ∘ side op (f, d) z) hz
        (by
          have := mX.walk (l := [(p.foldl δ q, (f, d), z)]) (q := δ (p.foldl δ q) (f, d)) ⟨rfl, rfl⟩
          exact this) s1 s2
    exact (child false (val op r) (by simp only [ch]; omega)).trans
      (child true (val op l') (by simp only [ch]; omega))

/-- Sufficiency of (S) and (N): the automaton records the state and all items. -/
theorem definable_of_cond (h1 : Cited.StabiliserCover) (h2 : Cited.SimonPaths) (op : F → A → A → A)
    (hF : Fini F) (hA : Fini A) (hS : CondS op) (hN : CondN op) : Definable op := by
  obtain ⟨Q, δ, q0, hQ, au⟩ := exists_auto h1 op hA hS
  let I := Q × (F × Bool) × ((A → A) → Prop) → Prop
  let Δ : Q × I → F × Bool → Q × I := fun s γ => (δ s.1 γ, fun i =>
    (∃ S, s.2 (i.1, i.2.1, S) ∧ i.2.2 = smul S (Phi op [γ])) ∨ (s.1 = i.1 ∧ i.2.1 = γ ∧ i.2.2 = Phi op []))
  have hI : Fini (Q × I) := hQ.prod ((hQ.prod ((hF.prod Fini.bool).prod ((hA.fun hA).fun Fini.prop))).fun Fini.prop)
  have run : ∀ w : List (F × Bool), w.foldl Δ (q0, fun _ => False) =
      (w.foldl δ q0, fun i => Item op δ q0 w i.1 i.2.1 i.2.2) := by
    intro w
    refine snoc_ind (P := fun w => w.foldl Δ (q0, fun _ => False) =
      (w.foldl δ q0, fun i => Item op δ q0 w i.1 i.2.1 i.2.2)) ?_ ?_ w
    · refine Prod.ext rfl (funext fun i => propext ⟨False.elim, ?_⟩)
      rintro ⟨p, u, e, _⟩; simp at e
    · intro z γ ih
      rw [List.foldl_append, ih, List.foldl_append]
      refine Prod.ext rfl (funext fun i => propext ?_)
      obtain ⟨x, g, S⟩ := i
      constructor
      · rintro (⟨S', ⟨p, u, e1, e2, rfl⟩, e3⟩ | ⟨e1, e2, e3⟩)
        · refine ⟨p, u ++ [γ], by rw [e1]; simp, e2, ?_⟩
          rw [Phi_smul]; exact e3
        · cases e2; exact ⟨z, [], rfl, e1, e3⟩
      · rintro ⟨p, u, e1, e2, e3⟩
        revert e1 e3
        refine snoc_ind (P := fun u => z ++ [γ] = p ++ g :: u → S = Phi op u → _) ?_ ?_ u
        · intro e1 e3
          obtain ⟨rfl, k⟩ := List.append_inj' e1 rfl
          cases k; exact .inr ⟨e2, rfl, e3⟩
        · intro u c _ e1 e3
          have : z ++ [γ] = (p ++ g :: u) ++ [c] := by rw [e1]; simp
          obtain ⟨rfl, k⟩ := List.append_inj' this rfl
          cases k
          exact .inl ⟨Phi op u, ⟨p, u, rfl, e2, rfl⟩, by rw [← Phi_smul]; exact e3⟩
  refine definable_of_fini op hI Δ (q0, fun _ => False) (fun t t' ht => ?_)
  have conv : ∀ w w' : List (F × Bool), w'.foldl Δ (q0, fun _ => False) = w.foldl Δ (q0, fun _ => False) →
      Cl op δ q0 w w' := by
    intro w w' e
    rw [run, run] at e
    exact ⟨(congrArg Prod.fst e).symm, fun x γ S =>
      Iff.of_eq (congrFun (congrArg Prod.snd e) (x, γ, S)).symm⟩
  have s1 : Sub op δ q0 t t' := by
    intro w a hw
    obtain ⟨w', h, e⟩ := (ht _ a).1 ⟨w, hw, rfl⟩
    exact ⟨w', h, conv _ _ e⟩
  have s2 : Sub op δ q0 t' t := by
    intro w a hw
    obtain ⟨w', h, e⟩ := (ht _ a).2 ⟨w, hw, rfl⟩
    exact ⟨w', h, conv _ _ e⟩
  exact prop3 h2 hN au hQ hF _ t t' q0 id (Nat.lt_succ_self _) ⟨[], rfl, rfl⟩ s1 s2

end OneLayer

theorem main (h1 : Cited.StabiliserCover) (h2 : Cited.SimonPaths) : OneLayer.MainStatement :=
  fun p n op => ⟨fun h => ⟨OneLayer.condS_of_definable op h, OneLayer.condN_of_definable op h⟩,
    fun h => OneLayer.definable_of_cond h1 h2 op (.fin p) (.fin n) h.1 h.2⟩
