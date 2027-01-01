import TreeClosure.Automata
import TreeClosure.PathMaps
/-! Boolean closure ⇔ membership is determined by the set of (state, constant) pairs at the leaves of one finite
deterministic top-down automaton (Löding and Thomas, Proposition 5). -/
namespace DTD
open OneLayer (Fini)
variable {S : Type} {rk : S → Nat}

/-- `Leaf δ t q p a`: started in `q`, the automaton arrives in state `p` at some leaf of `t` labelled `a`. -/
def Leaf {Q : Type} (δ : Q → (f : S) → Fin (rk f) → Q) : Tree rk → Q → Q → S → Prop
  | .node f c, q, p, a => (rk f = 0 ∧ p = q ∧ a = f) ∨ ∃ i, Leaf δ (c i) (δ q f i) p a

/-- Membership in `L` is determined by the set of pairs (state, constant) at the leaves. -/
def DetBy {Q : Type} (δ : Q → (f : S) → Fin (rk f) → Q) (s : Q) (L : Lang rk) : Prop :=
  ∀ t t', (∀ p a, Leaf δ t s p a ↔ Leaf δ t' s p a) → (L t ↔ L t')

def LeafSet (L : Lang rk) : Prop :=
  ∃ (n : Nat) (δ : Fin n → (f : S) → Fin (rk f) → Fin n) (s : Fin n), DetBy δ s L

/-- A map of automata carries leaf states to leaf states. -/
theorem leaf_map {Q Q' : Type} (δ : Q → (f : S) → Fin (rk f) → Q) (δ' : Q' → (f : S) → Fin (rk f) → Q')
    (g : Q → Q') (hg : ∀ q f i, g (δ q f i) = δ' (g q) f i) (t : Tree rk) :
    ∀ q p a, Leaf δ' t (g q) p a ↔ ∃ p', Leaf δ t q p' a ∧ g p' = p := by
  induction t with
  | node f c ih =>
    intro q p a
    simp only [Leaf, ← hg, ih]
    constructor
    · rintro (⟨h, rfl, rfl⟩ | ⟨i, p', h, e⟩)
      · exact ⟨q, .inl ⟨h, rfl, rfl⟩, rfl⟩
      · exact ⟨p', .inr ⟨i, h⟩, e⟩
    · rintro ⟨p', ⟨h, rfl, rfl⟩ | ⟨i, h⟩, e⟩
      · exact .inl ⟨h, e.symm, rfl⟩
      · exact .inr ⟨i, p', h, e⟩

theorem DetBy.of_map {Q Q' : Type} {δ : Q → (f : S) → Fin (rk f) → Q} {δ' : Q' → (f : S) → Fin (rk f) → Q'}
    (g : Q → Q') (hg : ∀ q f i, g (δ q f i) = δ' (g q) f i) {s : Q} {L : Lang rk} (h : DetBy δ' (g s) L) :
    DetBy δ s L := by
  intro t t' e
  apply h
  intro p a
  simp only [leaf_map δ δ' g hg, e]

/-- Any finite type of states will do. -/
theorem LeafSet.of_fini {Q : Type} (hQ : Fini Q) (δ : Q → (f : S) → Fin (rk f) → Q) (s : Q) {L : Lang rk}
    (h : DetBy δ s L) : LeafSet L := by
  obtain ⟨n, f, g, e⟩ := hQ.retract s
  refine ⟨n, fun q a i => f (δ (g q) a i), f s, DetBy.of_map (δ' := δ) g (fun q a i => e _) ?_⟩
  rw [e]; exact h

theorem reached_iff (M : TopDown rk) (t : Tree rk) :
    ∀ q p, M.Reached t q p ↔ ∃ p' a, Leaf M.down t q p' a ∧ p = M.out p' a := by
  induction t with
  | node f c ih =>
    intro q p
    simp only [TopDown.Reached, Leaf, ih]
    constructor
    · rintro (⟨h, e⟩ | ⟨i, p', a, h, e⟩)
      · exact ⟨q, f, .inl ⟨h, rfl, rfl⟩, e⟩
      · exact ⟨p', a, .inr ⟨i, h⟩, e⟩
    · rintro ⟨p', a, ⟨h, rfl, rfl⟩ | ⟨i, h⟩, e⟩
      · exact .inl ⟨h, e⟩
      · exact .inr ⟨i, p', a, h, e⟩

theorem LeafSet.of_closure {L : Lang rk} (h : BoolClosure L) : LeafSet L := by
  have pair : ∀ {L L' : Lang rk}, LeafSet L → LeafSet L' → ∃ (n m : Nat)
      (δ : Fin n × Fin m → (f : S) → Fin (rk f) → Fin n × Fin m) (s : Fin n × Fin m), DetBy δ s L ∧ DetBy δ s L' := by
    rintro L L' ⟨n, δ, s, h⟩ ⟨m, δ', s', h'⟩
    refine ⟨n, m, fun q f i => (δ q.1 f i, δ' q.2 f i), (s, s'), ?_, ?_⟩
    · exact DetBy.of_map (δ' := δ) Prod.fst (fun _ _ _ => rfl) h
    · exact DetBy.of_map (δ' := δ') Prod.snd (fun _ _ _ => rfl) h'
  induction h with
  | base M =>
    refine ⟨M.n, M.down, M.start, fun t t' e => ?_⟩
    simp only [TopDown.lang, reached_iff, e]
  | compl _ ih =>
    obtain ⟨n, δ, s, h⟩ := ih
    exact ⟨n, δ, s, fun t t' e => not_congr (h t t' e)⟩
  | union _ _ ih ih' =>
    obtain ⟨n, m, δ, s, h, h'⟩ := pair ih ih'
    exact .of_fini (.prod (.fin n) (.fin m)) δ s fun t t' e => or_congr (h t t' e) (h' t t' e)
  | inter _ _ ih ih' =>
    obtain ⟨n, m, δ, s, h, h'⟩ := pair ih ih'
    exact .of_fini (.prod (.fin n) (.fin m)) δ s fun t t' e => and_congr (h t t' e) (h' t t' e)

theorem BoolClosure.full : BoolClosure (fun _ : Tree rk => True) := by
  have := BoolClosure.base (rk := rk) ⟨1, 0, fun _ _ _ => 0, fun _ _ => 0, fun _ => true⟩
  have e : TopDown.lang (rk := rk) ⟨1, 0, fun _ _ _ => 0, fun _ _ => 0, fun _ => true⟩ = fun _ => True :=
    funext fun t => propext ⟨fun _ => trivial, fun _ _ _ => rfl⟩
  exact e ▸ this

/-- The empty language is in the closure, so leaving it out of the definition changes nothing. -/
theorem BoolClosure.empty : BoolClosure (fun _ : Tree rk => False) := by
  have := BoolClosure.compl (BoolClosure.full (rk := rk))
  simpa using this

open Classical in
/-- "The pair (p, a) occurs at a leaf" is the complement of a DTDA language. -/
theorem closure_leaf {n : Nat} (δ : Fin n → (f : S) → Fin (rk f) → Fin n) (s p : Fin n) (a : S) :
    BoolClosure (fun t : Tree rk => Leaf δ t s p a) := by
  let M : TopDown rk := ⟨n + 1, s.castSucc,
    fun q f i => if h : q.val < n then (δ ⟨q, h⟩ f i).castSucc else q,
    fun q b => if q = p.castSucc ∧ b = a then Fin.last n else p.castSucc, fun q => decide (q ≠ Fin.last n)⟩
  have hM : ∀ t q r b, Leaf M.down t (Fin.castSucc q) r b ↔ ∃ r', Leaf δ t q r' b ∧ Fin.castSucc r' = r :=
    fun t => leaf_map δ M.down Fin.castSucc (fun q f i => by simp [M]) t
  have ne : p.castSucc ≠ Fin.last n := fun e => by
    have := congrArg Fin.val e; simp at this; have := p.isLt; omega
  have : (fun t : Tree rk => Leaf δ t s p a) = fun t => ¬ M.lang t := by
    funext t
    apply propext
    simp only [TopDown.lang, reached_iff]
    constructor
    · intro h k
      have := k (Fin.last n) ⟨p.castSucc, a, (hM t s _ a).2 ⟨p, h, rfl⟩, by simp [M]⟩
      simp [M] at this
    · intro h
      apply Classical.byContradiction
      intro k
      apply h
      rintro x ⟨r, b, hl, rfl⟩
      obtain ⟨r', hr, rfl⟩ := (hM t s _ b).1 hl
      have : ¬ (r'.castSucc = p.castSucc ∧ b = a) := by
        rintro ⟨e, rfl⟩
        exact k (Fin.castSucc_inj.1 e ▸ hr)
      simp only [M, this, ite_false]
      exact decide_eq_true ne
  rw [this]
  exact .compl (.base M)

theorem BoolClosure.of_leafSet (hS : Fini S) {L : Lang rk} (h : LeafSet L) : BoolClosure L := by
  obtain ⟨n, δ, s, h⟩ := h
  obtain ⟨l, hl⟩ := Fini.prod (Fini.fin n) hS
  have key : ∀ (l : List (Fin n × S)) (L : Lang rk),
      (∀ t t', (∀ x, x ∈ l → (Leaf δ t s x.1 x.2 ↔ Leaf δ t' s x.1 x.2)) → (L t ↔ L t')) → BoolClosure L := by
    intro l
    induction l with
    | nil =>
      intro L h
      by_cases q : ∃ t, L t
      · obtain ⟨t, ht⟩ := q
        have : L = fun _ => True := funext fun t' => propext ⟨fun _ => trivial, fun _ => (h t t' (by simp)).1 ht⟩
        exact this ▸ .full
      · have : L = fun _ => ¬ True := funext fun t' => propext ⟨fun k => (q ⟨t', k⟩).elim, fun k => (k trivial).elim⟩
        exact this ▸ .compl .full
    | cons x l ih =>
      intro L h
      let H : Lang rk := fun t => Leaf δ t s x.1 x.2
      let Same : Tree rk → Tree rk → Prop := fun t t' => ∀ y, y ∈ l → (Leaf δ t s y.1 y.2 ↔ Leaf δ t' s y.1 y.2)
      have part : ∀ K : Lang rk, BoolClosure (fun t => ∃ t', K t' ∧ Same t t' ∧ L t') := fun K => ih _ (by
        intro t t' e
        constructor
        · rintro ⟨u, a, b, c⟩; exact ⟨u, a, fun y hy => (e y hy).symm.trans (b y hy), c⟩
        · rintro ⟨u, a, b, c⟩; exact ⟨u, a, fun y hy => (e y hy).trans (b y hy), c⟩)
      have hH : BoolClosure H := closure_leaf δ s x.1 x.2
      have : L = fun t => (H t ∧ ∃ t', H t' ∧ Same t t' ∧ L t') ∨ (¬ H t ∧ ∃ t', ¬ H t' ∧ Same t t' ∧ L t') := by
        funext t
        apply propext
        constructor
        · intro k
          by_cases q : H t
          · exact .inl ⟨q, t, q, fun _ _ => Iff.rfl, k⟩
          · exact .inr ⟨q, t, q, fun _ _ => Iff.rfl, k⟩
        · rintro (⟨q, t', q', e, k⟩ | ⟨q, t', q', e, k⟩)
          · refine (h t t' fun y hy => ?_).2 k
            rcases List.mem_cons.1 hy with rfl | hy
            · exact ⟨fun _ => q', fun _ => q⟩
            · exact e y hy
          · refine (h t t' fun y hy => ?_).2 k
            rcases List.mem_cons.1 hy with rfl | hy
            · exact ⟨fun z => (q z).elim, fun z => (q' z).elim⟩
            · exact e y hy
      rw [this]
      exact .union (.inter hH (part H)) (.inter (.compl hH) (part fun t => ¬ H t))
  exact key l L fun t t' e => h t t' fun p a => e (p, a) (hl _)

/-- Proposition 5 of Löding and Thomas, with the constant kept next to the state. -/
theorem closure_iff_leafSet (hS : Fini S) (L : Lang rk) : BoolClosure L ↔ LeafSet L :=
  ⟨.of_closure, .of_leafSet hS⟩

end DTD
