import TreeClosure.PathMaps
/-! Necessity of (S) and (N): explicit pairs of trees with equal types. -/
namespace OneLayer
variable {F A Q : Type}

theorem cassoc {W X Y Z : Type} (f : Y → Z) (g : X → Y) (h : W → X) :
    (f ∘ g) ∘ h = f ∘ g ∘ h := rfl

/-- A context: a path with a side tree at each letter. -/
abbrev Ctx (F A : Type) := List ((F × Bool) × Tree F A)

def plug1 : (F × Bool) × Tree F A → Tree F A → Tree F A
  | ((f, false), s), t => .node f t s
  | ((f, true), s), t => .node f s t

def plug (c : Ctx F A) (t : Tree F A) : Tree F A := c.foldr plug1 t

def word (c : Ctx F A) : List (F × Bool) := c.map (·.1)

def cmap (op : F → A → A → A) : Ctx F A → A → A
  | [] => id
  | x :: c => side op x.1 (val op x.2) ∘ cmap op c

theorem cmap_append (op : F → A → A → A) (c d : Ctx F A) :
    cmap op (c ++ d) = cmap op c ∘ cmap op d := by
  induction c with
  | nil => rfl
  | cons x c ih => simp only [List.cons_append, cmap, ih]; rfl

theorem word_append (c d : Ctx F A) : word (c ++ d) = word c ++ word d := by simp [word]

theorem val_plug (op : F → A → A → A) (c : Ctx F A) (t : Tree F A) :
    val op (plug c t) = cmap op c (val op t) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    obtain ⟨⟨f, d⟩, s⟩ := x
    cases d <;> simp only [plug, List.foldr_cons, plug1, val, cmap, side, Function.comp] <;>
      rw [← ih] <;> rfl

theorem ctx_of_Phi (op : F → A → A → A) : ∀ (v : List (F × Bool)) (m : A → A), Phi op v m →
    ∃ c : Ctx F A, word c = v ∧ cmap op c = m
  | [], m, h => ⟨[], rfl, (show m = id from h).symm⟩
  | γ :: v, _, ⟨b, m', h, e⟩ => by
      obtain ⟨c, hc, hm⟩ := ctx_of_Phi op v m' h
      exact ⟨(γ, .leaf b) :: c, by simp [word] at hc ⊢; exact hc, by rw [e, ← hm]; rfl⟩

/-- Some leaf labelled `a` has state `q`. -/
def Occ (δ : Q → F × Bool → Q) (s : Q) (t : Tree F A) (q : Q) (a : A) : Prop :=
  ∃ u, (u, a) ∈ entries t ∧ u.foldl δ s = q

theorem occ_leaf (δ : Q → F × Bool → Q) (s : Q) (b : A) (q : Q) (a : A) :
    Occ δ s (.leaf b) q a ↔ s = q ∧ a = b := by
  simp only [Occ, entries, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨u, ⟨rfl, rfl⟩, h⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨[], ⟨rfl, rfl⟩, h⟩

theorem occ_node (δ : Q → F × Bool → Q) (s : Q) (f : F) (l r : Tree F A) (q : Q) (a : A) :
    Occ δ s (.node f l r) q a ↔ Occ δ (δ s (f, false)) l q a ∨ Occ δ (δ s (f, true)) r q a := by
  simp only [Occ, entries, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨u, ⟨⟨u', a'⟩, h, rfl, rfl⟩ | ⟨⟨u', a'⟩, h, rfl, rfl⟩, e⟩
    · exact .inl ⟨u', h, e⟩
    · exact .inr ⟨u', h, e⟩
  · rintro (⟨u, h, e⟩ | ⟨u, h, e⟩)
    · exact ⟨_, .inl ⟨_, h, rfl, rfl⟩, e⟩
    · exact ⟨_, .inr ⟨_, h, rfl, rfl⟩, e⟩

def bar (γ : F × Bool) : F × Bool := (γ.1, !γ.2)

/-- Leaves in the side trees of a context. -/
def SOcc (δ : Q → F × Bool → Q) : Q → Ctx F A → Q → A → Prop
  | _, [], _, _ => False
  | s, x :: c, q, a => Occ δ (δ s (bar x.1)) x.2 q a ∨ SOcc δ (δ s x.1) c q a

theorem occ_plug (δ : Q → F × Bool → Q) (t : Tree F A) (q : Q) (a : A) : ∀ (c : Ctx F A) (s : Q),
    Occ δ s (plug c t) q a ↔ SOcc δ s c q a ∨ Occ δ ((word c).foldl δ s) t q a
  | [], s => by simp [SOcc, plug, word]
  | ((f, d), y) :: c, s => by
      have ih := occ_plug δ t q a c (δ s (f, d))
      cases d
      · show Occ δ s (.node f (plug c t) y) q a ↔ _
        rw [occ_node, ih]
        show _ ↔ (Occ δ (δ s (f, true)) y q a ∨ SOcc δ (δ s (f, false)) c q a) ∨ _
        constructor
        · rintro ((h | h) | h)
          · exact .inl (.inr h)
          · exact .inr h
          · exact .inl (.inl h)
        · rintro ((h | h) | h)
          · exact .inr h
          · exact .inl (.inl h)
          · exact .inl (.inr h)
      · show Occ δ s (.node f y (plug c t)) q a ↔ _
        rw [occ_node, ih]
        show _ ↔ (Occ δ (δ s (f, false)) y q a ∨ SOcc δ (δ s (f, true)) c q a) ∨ _
        exact or_assoc.symm

theorem socc_append (δ : Q → F × Bool → Q) (q : Q) (a : A) : ∀ (c d : Ctx F A) (s : Q),
    SOcc δ s (c ++ d) q a ↔ SOcc δ s c q a ∨ SOcc δ ((word c).foldl δ s) d q a
  | [], d, s => by simp [SOcc, word]
  | x :: c, d, s => by
      show (_ ∨ SOcc δ _ (c ++ d) q a) ↔ (_ ∨ _) ∨ _
      rw [socc_append δ q a c d]; exact or_assoc.symm

def pw {X : Type} (v : List X) : Nat → List X
  | 0 => []
  | n + 1 => pw v n ++ v

theorem pw_add {X : Type} (v : List X) (i : Nat) : ∀ j, pw v (i + j) = pw v i ++ pw v j
  | 0 => by simp [pw]
  | j + 1 => by show pw v (i + j) ++ v = _; rw [pw_add v i j]; simp [pw]

/-- Every orbit of a word reaches a cycle. -/
theorem cycle {n : Nat} (δ : Fin n → F × Bool → Fin n) (s : Fin n) (v : List (F × Bool)) :
    ∃ i p, (pw v (p + 1)).foldl δ ((pw v (i + 1)).foldl δ s) = (pw v (i + 1)).foldl δ s := by
  obtain ⟨i, j, h, e⟩ := pigeon n (fun k => (pw v (k + 1)).foldl δ s)
  refine ⟨i, j - i - 1, ?_⟩
  rw [← List.foldl_append, ← pw_add]
  have : i + 1 + (j - i - 1 + 1) = j + 1 := by omega
  rw [this]; exact e.symm

theorem Phi_pw (op : F → A → A → A) (v : List (F × Bool))
    (h : ∀ m, Phi op (v ++ v) m ↔ Phi op v m) : ∀ (n : Nat) (m : A → A), Phi op v m → Phi op (pw v (n + 1)) m
  | 0, m, hm => by simpa [pw] using hm
  | n + 1, m, hm => by
      obtain ⟨a, b, ha, hb, rfl⟩ := (Phi_append op v v m).1 ((h m).2 hm)
      exact (Phi_append op _ _ _).2 ⟨a, b, Phi_pw op v h n a ha, hb, rfl⟩

/-- Necessity of (S). -/
theorem condS_of_definable (op : F → A → A → A) (h : Definable op) : CondS op := by
  obtain ⟨n, δ, s, H⟩ := h
  intro v _ hv e k k' he hk hk'
  obtain ⟨i, p, cyc⟩ := cycle δ s v
  obtain ⟨E, wE, mE⟩ := ctx_of_Phi op _ _ (Phi_pw op v hv i e he)
  obtain ⟨K, wK, mK⟩ := ctx_of_Phi op _ _ (Phi_pw op v hv p k hk)
  obtain ⟨K', wK', mK'⟩ := ctx_of_Phi op _ _ (Phi_pw op v hv p k' hk')
  constructor
  · funext g
    have := H (plug (E ++ (K ++ K)) (.leaf g)) (plug (E ++ K) (.leaf g)) (by
      intro q a
      show Occ δ s _ q a ↔ Occ δ s _ q a
      simp only [occ_plug, socc_append, word_append, List.foldl_append, wE, wK, cyc, or_self])
    simpa only [val_plug, cmap_append, mE, mK, val] using this
  · funext g
    have := H (plug (E ++ (K ++ K')) (.leaf g)) (plug (E ++ (K' ++ K)) (.leaf g)) (by
      intro q a
      show Occ δ s _ q a ↔ Occ δ s _ q a
      simp only [occ_plug, socc_append, word_append, List.foldl_append, wE, wK, wK', cyc]
      rw [or_comm (a := SOcc δ _ K q a)])
    simpa only [val_plug, cmap_append, mE, mK, mK', val] using this

theorem entry_plug_leaf (a : A) : ∀ c : Ctx F A, (word c, a) ∈ entries (plug c (.leaf a))
  | [] => by simp [word, plug, entries]
  | ((f, d), y) :: c => by
      have ih := entry_plug_leaf a c
      cases d
      · show _ ∈ entries (.node f (plug c (.leaf a)) y)
        simp only [entries, List.mem_append, List.mem_map]
        exact .inl ⟨_, ih, rfl⟩
      · show _ ∈ entries (.node f y (plug c (.leaf a)))
        simp only [entries, List.mem_append, List.mem_map]
        exact .inr ⟨_, ih, rfl⟩

/-- Necessity of (N). -/
theorem condN_of_definable (op : F → A → A → A) (h : Definable op) : CondN op := by
  obtain ⟨n, δ, s, H⟩ := h
  rintro v w γ M R hM hR ⟨b, hb⟩ t ht
  obtain ⟨CM, wM, mM⟩ := ctx_of_Phi op _ _ hM
  obtain ⟨CR, wR, mR⟩ := ctx_of_Phi op _ _ hR
  let loop : Tree F A → Ctx F A := fun y => (γ, y) :: CR
  have wl : ∀ y, word (loop y) = γ :: w := fun y => by simp [loop, word, ← wR]
  have ml : ∀ y, cmap op (loop y) = side op γ (val op y) ∘ R := fun y => by simp [loop, cmap, mR]
  obtain ⟨i, p, cyc⟩ := cycle δ (v.foldl δ s) (γ :: w)
  let L : Nat → Ctx F A := pw (loop (.leaf b))
  have wL : ∀ k, word (L k) = pw (γ :: w) k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => show word (L k ++ _) = _; rw [word_append, ih, wl]; rfl
  have mL : ∀ k, M ∘ cmap op (L k) = M := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      show M ∘ cmap op (L k ++ _) = M
      rw [cmap_append, ← cassoc, ih, ml]; exact hb
  let blk : Tree F A → Ctx F A := fun y => L p ++ loop y
  have wb : ∀ y, word (blk y) = pw (γ :: w) (p + 1) := fun y => by
    show word (L p ++ _) = _; rw [word_append, wL, wl]; rfl
  have mb : ∀ y, M ∘ cmap op (blk y) = M ∘ side op γ (val op y) ∘ R := fun y => by
    show M ∘ cmap op (L p ++ _) = _
    rw [cmap_append, ← cassoc, mL, ml]
  let q0 := (pw (γ :: w) (i + 1)).foldl δ (v.foldl δ s)
  have cy : ∀ y, (word (blk y)).foldl δ q0 = q0 := fun y => by rw [wb]; exact cyc
  -- a product of absorbed blocks showing all entries in a list
  have build : ∀ es : List (List (F × Bool) × A),
      (∀ e, e ∈ es → Reach op (fun b => M ∘ side op γ b ∘ R = M) e.1 e.2) →
      ∃ P : Ctx F A, M ∘ cmap op P = M ∧ (word P).foldl δ q0 = q0 ∧
        ∀ e, e ∈ es → ∃ r : Tree F A, e ∈ entries r ∧
          ∀ q a, SOcc δ q0 (blk r) q a → SOcc δ q0 P q a := by
    intro es
    induction es with
    | nil => intro _; exact ⟨[], rfl, rfl, by simp⟩
    | cons e es ih =>
      intro he
      obtain ⟨P, p1, p2, p3⟩ := ih (fun e h => he e (List.mem_cons_of_mem _ h))
      obtain ⟨m, hm, hB⟩ := he e List.mem_cons_self
      obtain ⟨c, wc, mc⟩ := ctx_of_Phi op _ _ hm
      let r := plug c (.leaf e.2)
      have vr : val op r = m e.2 := by show val op (plug c _) = _; rw [val_plug, mc]; rfl
      have er : e ∈ entries r := by have := entry_plug_leaf e.2 c; rw [wc] at this; exact this
      refine ⟨blk r ++ P, ?_, ?_, ?_⟩
      · rw [cmap_append, ← cassoc, mb, vr]
        have : M ∘ side op γ (m e.2) ∘ R = M := hB
        rw [this, p1]
      · rw [word_append, List.foldl_append, cy, p2]
      · intro e' h'
        rcases List.mem_cons.1 h' with rfl | h'
        · exact ⟨r, er, fun q a h => (socc_append δ q a _ _ _).2 (.inl h)⟩
        · obtain ⟨r', h1, h2⟩ := p3 e' h'
          exact ⟨r', h1, fun q a h => (socc_append δ q a _ _ _).2 (.inr (by rw [cy]; exact h2 q a h))⟩
  obtain ⟨P, p1, p2, p3⟩ := build (entries t) ht
  -- the block with side t shows nothing new
  have new : ∀ q a, SOcc δ q0 (blk t) q a → SOcc δ q0 P q a := by
    intro q a hq
    have split : ∀ y, SOcc δ q0 (blk y) q a ↔ SOcc δ q0 (L p) q a ∨
        Occ δ (δ ((word (L p)).foldl δ q0) (bar γ)) y q a ∨
        SOcc δ (δ ((word (L p)).foldl δ q0) γ) CR q a := fun y => socc_append δ q a _ _ _
    rcases (split t).1 hq with h | ⟨u, hu, h⟩ | h
    · obtain ⟨u, a', hu⟩ := exists_entry t
      obtain ⟨r, _, h2⟩ := p3 _ hu
      exact h2 q a ((split r).2 (.inl h))
    · obtain ⟨r, h1, h2⟩ := p3 _ hu
      exact h2 q a ((split r).2 (.inr (.inl ⟨u, h1, h⟩)))
    · obtain ⟨u, a', hu⟩ := exists_entry t
      obtain ⟨r, _, h2⟩ := p3 _ hu
      exact h2 q a ((split r).2 (.inr (.inr h)))
  show M ∘ side op γ (val op t) ∘ R = M
  funext g
  have e0 : (word (CM ++ L (i + 1))).foldl δ s = q0 := by
    rw [word_append, List.foldl_append, wM, wL]
  have := H (plug ((CM ++ L (i + 1)) ++ (P ++ blk t)) (.leaf g)) (plug ((CM ++ L (i + 1)) ++ P) (.leaf g)) (by
    intro q a
    show Occ δ s _ q a ↔ Occ δ s _ q a
    rw [occ_plug, occ_plug, word_append, word_append (CM ++ L (i + 1)) P, List.foldl_append,
      List.foldl_append, socc_append δ q a (CM ++ L (i + 1)) (P ++ blk t),
      socc_append δ q a (CM ++ L (i + 1)) P, e0, socc_append δ q a P (blk t), word_append P,
      List.foldl_append, p2, cy]
    constructor
    · rintro ((h | h | h) | h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inl (.inr (new q a h))
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inr h)
  simp only [val_plug, cmap_append, mM] at this
  have a1 : M ∘ cmap op (L (i + 1)) ∘ cmap op P = M := by
    rw [← cassoc, mL, p1]
  have a2 : M ∘ cmap op (L (i + 1)) ∘ cmap op P ∘ cmap op (blk t) = M ∘ side op γ (val op t) ∘ R := by
    rw [← cassoc, mL, ← cassoc, p1, mb]
  have b1 := congrFun a1 g
  have b2 := congrFun a2 g
  exact b2.symm.trans (this.trans b1)

end OneLayer
