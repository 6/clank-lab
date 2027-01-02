import TreeClosure.Procedure
import TreeClosure.CriterionExamples

/-!
# The theorems of the paper and the definitions of trees, automata, languages and algebraic conditions

The decision function calls `DTD.decideClosure` in `TreeClosure.Procedure`, using the tests in `TreeClosure.Search`. The statements are
`Challenge.closure_decidable` (Theorem 1), `Challenge.criterion` (Theorem 2), `Challenge.reduction` (Proposition 3)
and `Challenge.example_not_closure` (Proposition 4), with remarks on the examples at the end. The proofs are in the folder `TreeClosure`. Only core Lean is used.
-/

namespace Challenge

/-! ## Trees and automata -/

/-- Trees over the ranked alphabet with symbols `0, …, s-1` and ranks `rk`. A symbol of rank 0 is a constant. -/
inductive Tree {s : Nat} (rk : Fin s → Nat) where
  | node (f : Fin s) (children : Fin (rk f) → Tree rk) : Tree rk

/-- Deterministic bottom-up tree automata with states `0, …, n-1`: a transition table and a set of final states. -/
structure BottomUp {s : Nat} (rk : Fin s → Nat) where
  n : Nat
  step : (f : Fin s) → (Fin (rk f) → Fin n) → Fin n
  final : Fin n → Bool

/-- Deterministic top-down tree automata. `down q f i` is the state sent to child `i` of a node with symbol `f` and
state `q`; `out q a` is the state after a leaf with constant `a` and state `q`. -/
structure TopDown {s : Nat} (rk : Fin s → Nat) where
  n : Nat
  start : Fin n
  down : Fin n → (f : Fin s) → Fin (rk f) → Fin n
  out : Fin n → Fin s → Fin n
  final : Fin n → Bool

variable {s : Nat} {rk : Fin s → Nat}

/-- The state at the root. -/
def BottomUp.run (A : BottomUp rk) : Tree rk → Fin A.n
  | .node f c => A.step f fun i => A.run (c i)

/-- The language of a bottom-up automaton. -/
def BottomUp.lang (A : BottomUp rk) (t : Tree rk) : Prop := A.final (A.run t) = true

/-- Started in `q` at the root of `t`, the automaton `M` reaches `p` after some leaf. -/
def TopDown.Reaches (M : TopDown rk) : Tree rk → Fin M.n → Fin M.n → Prop
  | .node f c, q, p => (rk f = 0 ∧ p = M.out q f) ∨ ∃ i, M.Reaches (c i) (M.down q f i) p

/-- A tree is accepted when all states reached after its leaves are final. -/
def TopDown.lang (M : TopDown rk) (t : Tree rk) : Prop := ∀ p, M.Reaches t M.start p → M.final p = true

/-- Boolean combinations of languages of deterministic top-down tree automata. -/
inductive BoolClosure : (Tree rk → Prop) → Prop where
  | base (M : TopDown rk) : BoolClosure M.lang
  | compl {L} : BoolClosure L → BoolClosure fun t => ¬ L t
  | union {L L'} : BoolClosure L → BoolClosure L' → BoolClosure fun t => L t ∨ L' t
  | inter {L L'} : BoolClosure L → BoolClosure L' → BoolClosure fun t => L t ∧ L' t

/-- The decision procedure: number of symbols, ranks, automaton ↦ answer. -/
def decideClosure (s : Nat) (rk : Fin s → Nat) (A : BottomUp rk) : Bool :=
  DTD.decideClosure s rk ⟨A.n, A.step, A.final⟩

/-! ## The criterion for a finite algebra with binary operations -/

section
variable {F A : Type}

/-- Binary trees with inner nodes labelled by operations and leaves labelled by elements. -/
inductive BinTree (F A : Type) where
  | leaf : A → BinTree F A
  | node : F → BinTree F A → BinTree F A → BinTree F A

/-- The value of a tree. -/
def value (op : F → A → A → A) : BinTree F A → A
  | .leaf a => a
  | .node f l r => op f (value op l) (value op r)

/-- The leaves, each with its path word from the root and its label. In a letter, `false` is left and `true` right. -/
def leaves : BinTree F A → List (List (F × Bool) × A)
  | .leaf a => [([], a)]
  | .node f l r =>
      (leaves l).map (fun e => ((f, false) :: e.1, e.2)) ++ (leaves r).map (fun e => ((f, true) :: e.1, e.2))

/-- Some finite automaton on path words determines the value of every tree by the set of its pairs
(state at the leaf, label of the leaf). -/
def PathDefinable (op : F → A → A → A) : Prop :=
  ∃ (n : Nat) (δ : Fin n → F × Bool → Fin n) (s : Fin n), ∀ t t' : BinTree F A,
    (∀ q a, (∃ u, (u, a) ∈ leaves t ∧ u.foldl δ s = q) ↔ (∃ u, (u, a) ∈ leaves t' ∧ u.foldl δ s = q)) →
    value op t = value op t'

/-- The map of a letter with side value `b`. -/
def side (op : F → A → A → A) : F × Bool → A → A → A
  | (f, false), b => fun x => op f x b
  | (f, true), b => fun x => op f b x

/-- `Phi op v` is the set of maps of the path word `v`, over all side values. -/
def Phi (op : F → A → A → A) : List (F × Bool) → (A → A) → Prop
  | [], m => m = id
  | γ :: v, m => ∃ b m', Phi op v m' ∧ m = side op γ b ∘ m'

/-- Condition (S). -/
def CondS (op : F → A → A → A) : Prop :=
  ∀ v, v ≠ [] → (∀ m, Phi op (v ++ v) m ↔ Phi op v m) → ∀ e k k', Phi op v e → Phi op v k → Phi op v k' →
    e ∘ k ∘ k = e ∘ k ∧ e ∘ k ∘ k' = e ∘ k' ∘ k

/-- `B` contains the value of every tree each of whose leaves occurs, with the same path word and label, in some
tree with value in `B`. -/
def PathClosed (op : F → A → A → A) (B : A → Prop) : Prop :=
  ∀ t, (∀ u a, (u, a) ∈ leaves t → ∃ t', (u, a) ∈ leaves t' ∧ B (value op t')) → B (value op t)

/-- Condition (N). -/
def CondN (op : F → A → A → A) : Prop :=
  ∀ v w γ M R, Phi op v M → Phi op w R → (∃ b, M ∘ side op γ b ∘ R = M) →
    PathClosed op fun b => M ∘ side op γ b ∘ R = M

end

/-! ## The binary algebra of a minimal automaton -/

/-- The pairs of states obtained from `(q, q')` by putting both into the same context. -/
inductive Together (A : BottomUp rk) (q q' : Fin A.n) : Fin A.n → Fin A.n → Prop where
  | here : Together A q q' q q'
  | up {p p'} (f : Fin s) (i : Fin (rk f)) (c : Fin (rk f) → Fin A.n) : Together A q q' p p' →
      Together A q q' (A.step f fun j => if j = i then p else c j) (A.step f fun j => if j = i then p' else c j)

/-- The states that are values of trees. By `value_iff` below, `IsValue A q` says that `A.run t = q` for some tree `t`. -/
inductive IsValue (A : BottomUp rk) : Fin A.n → Prop where
  | node (f : Fin s) (c : Fin (rk f) → Fin A.n) : (∀ i, IsValue A (c i)) → IsValue A (A.step f c)

theorem value_iff (A : BottomUp rk) (q : Fin A.n) : IsValue A q ↔ ∃ t, A.run t = q := by
  constructor
  · intro h
    induction h with
    | node f c _ ih => exact ⟨.node f fun i => (ih i).choose, congrArg (A.step f) (funext fun i => (ih i).choose_spec)⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | node f c ih => exact .node f _ ih

/-- Every state is the value of a tree, and different states are separated by some context. -/
def Minimal (A : BottomUp rk) : Prop :=
  (∀ q, IsValue A q) ∧ ∀ q q', (∀ p p', Together A q q' p p' → A.final p = A.final p') → q = q'

/-- The operations on vectors `(x_0, …, x_r)` of states, where the vectors are numbered by `enc` and `dec`. Operation
`0` gives `(x_0, y_0, …, y_(r-1))`. Operation `f+1` gives the vector with all entries
`f(x_0, …, x_(k-2), y_0)`, where `k` is the rank of `f`. -/
def vecOp (A : BottomUp rk) (r : Nat) (hr : ∀ f, rk f ≤ r + 2) {N : Nat} (enc : (Fin (r+1) → Fin A.n) → Fin N)
    (dec : Fin N → Fin (r+1) → Fin A.n) (g : Fin (s+1)) (x y : Fin N) : Fin N :=
  Fin.cases
    (enc fun j => if h : j.val = 0 then dec x 0 else dec y ⟨j.val - 1, by omega⟩)
    (fun f => enc fun _ => A.step f fun i =>
      if h : i.val + 1 = rk f then dec y 0 else dec x ⟨i.val, by have := hr f; omega⟩) g

/-! ## The copies of the definitions agree with those used in the proofs -/

private def toT : Tree rk → DTD.Tree rk
  | .node f c => .node f fun i => toT (c i)

private def ofT : DTD.Tree rk → Tree rk
  | .node f c => .node f fun i => ofT (c i)

private theorem ofT_toT (t : Tree rk) : ofT (toT t) = t := by
  induction t with | node f c ih => simp only [toT, ofT, ih]

private theorem toT_ofT (t : DTD.Tree rk) : toT (ofT t) = t := by
  induction t with | node f c ih => simp only [toT, ofT, ih]

private def up (A : BottomUp rk) : DTD.BottomUp rk := ⟨A.n, A.step, A.final⟩

private theorem run_eq (A : BottomUp rk) (t : Tree rk) : (up A).run (toT t) = A.run t := by
  induction t with
  | node f c ih =>
    simp only [toT, DTD.BottomUp.run, BottomUp.run]
    exact congrArg (A.step f) (funext ih)

private def down (M : TopDown rk) : DTD.TopDown rk := ⟨M.n, M.start, M.down, M.out, M.final⟩
private def lift (M : DTD.TopDown rk) : TopDown rk := ⟨M.n, M.start, M.down, M.out, M.final⟩

private theorem reaches_eq (M : TopDown rk) (t : Tree rk) :
    ∀ q p, (down M).Reached (toT t) q p ↔ M.Reaches t q p := by
  induction t with
  | node f c ih =>
    intro q p
    simp only [toT, DTD.TopDown.Reached, TopDown.Reaches]
    exact or_congr Iff.rfl (exists_congr fun i => ih i _ _)

private theorem lang_eq (M : TopDown rk) (t : Tree rk) : (down M).lang (toT t) ↔ M.lang t :=
  forall_congr' fun p => imp_congr (reaches_eq M t _ p) Iff.rfl

private theorem closure_eq (L : Tree rk → Prop) : BoolClosure L ↔ DTD.BoolClosure fun t => L (ofT t) := by
  constructor
  · intro h
    induction h with
    | base M =>
      have : (fun t => M.lang (ofT t)) = (down M).lang :=
        funext fun t => propext (by rw [← lang_eq, toT_ofT])
      rw [this]; exact .base _
    | compl _ ih => exact .compl ih
    | union _ _ ih ih' => exact .union ih ih'
    | inter _ _ ih ih' => exact .inter ih ih'
  · intro h
    have key : ∀ K : DTD.Tree rk → Prop, DTD.BoolClosure K → BoolClosure fun t => K (toT t) := by
      intro K h
      induction h with
      | base M =>
        have : (fun t => M.lang (toT t)) = (lift M).lang := funext fun t => propext (lang_eq (lift M) t)
        rw [this]; exact .base _
      | compl _ ih => exact .compl ih
      | union _ _ ih ih' => exact .union ih ih'
      | inter _ _ ih ih' => exact .inter ih ih'
    simpa only [ofT_toT] using key _ h

private theorem closure_lang (A : BottomUp rk) : BoolClosure A.lang ↔ DTD.BoolClosure (up A).lang := by
  rw [closure_eq]
  have : (fun t => A.lang (ofT t)) = (up A).lang := funext fun t => propext (by
    show A.final (A.run (ofT t)) = true ↔ A.final ((up A).run t) = true
    rw [← run_eq, toT_ofT])
  rw [this]

section
variable {F A : Type}

private def toB : BinTree F A → OneLayer.Tree F A
  | .leaf a => .leaf a
  | .node f l r => .node f (toB l) (toB r)

private def ofB : OneLayer.Tree F A → BinTree F A
  | .leaf a => .leaf a
  | .node f l r => .node f (ofB l) (ofB r)

private theorem toB_ofB (t : OneLayer.Tree F A) : toB (ofB t) = t := by
  induction t with
  | leaf a => rfl
  | node f l r h h' => simp only [ofB, toB, h, h']

private theorem value_eq (op : F → A → A → A) (t : BinTree F A) : OneLayer.val op (toB t) = value op t := by
  induction t with
  | leaf a => rfl
  | node f l r h h' => simp only [toB, OneLayer.val, value, h, h']

private theorem leaves_eq (t : BinTree F A) : OneLayer.entries (toB t) = leaves t := by
  induction t with
  | leaf a => rfl
  | node f l r h h' => simp only [toB, OneLayer.entries, leaves, h, h']

private theorem definable_eq (op : F → A → A → A) : PathDefinable op ↔ OneLayer.Definable op := by
  constructor
  · rintro ⟨n, δ, s, h⟩
    refine ⟨n, δ, s, fun t t' e => ?_⟩
    have := h (ofB t) (ofB t')
    simp only [← leaves_eq, ← value_eq, toB_ofB] at this
    exact this e
  · rintro ⟨n, δ, s, h⟩
    refine ⟨n, δ, s, fun t t' e => ?_⟩
    simp only [← leaves_eq, ← value_eq] at e ⊢
    exact h _ _ e

private theorem side_eq (op : F → A → A → A) : side op = OneLayer.side op := by
  funext ⟨f, d⟩ b; cases d <;> rfl

private theorem phi_eq (op : F → A → A → A) : Phi op = OneLayer.Phi op := by
  funext v
  induction v with
  | nil => rfl
  | cons γ v ih => funext m; simp only [Phi, OneLayer.Phi, ih, side_eq]

private theorem condS_eq (op : F → A → A → A) : CondS op ↔ OneLayer.CondS op := by
  simp only [CondS, OneLayer.CondS, phi_eq]

private theorem closed_eq (op : F → A → A → A) (B : A → Prop) : PathClosed op B ↔ OneLayer.PathClosed op B := by
  have reach : ∀ u a, (∃ t', (u, a) ∈ leaves t' ∧ B (value op t')) ↔ OneLayer.Reach op B u a := by
    intro u a
    constructor
    · rintro ⟨t, h, hB⟩
      rw [← leaves_eq] at h; rw [← value_eq] at hB
      obtain ⟨m, hm, e⟩ := OneLayer.val_of_entry op _ u a h
      exact ⟨m, hm, e ▸ hB⟩
    · rintro ⟨m, hm, hB⟩
      obtain ⟨c, rfl, rfl⟩ := OneLayer.ctx_of_Phi op u m hm
      refine ⟨ofB (OneLayer.plug c (.leaf a)), ?_, ?_⟩
      · rw [← leaves_eq, toB_ofB]; exact OneLayer.entry_plug_leaf a c
      · rw [← value_eq, toB_ofB, OneLayer.val_plug]; exact hB
  constructor
  · intro h t ht
    have := h (ofB t) (by
      intro u a hu
      rw [← leaves_eq, toB_ofB] at hu
      exact (reach u a).2 (ht _ hu))
    rwa [← value_eq, toB_ofB] at this
  · intro h t ht
    rw [← value_eq]
    refine h _ fun e he => (reach e.1 e.2).1 (ht _ _ ?_)
    rwa [leaves_eq] at he

private theorem condN_eq (op : F → A → A → A) : CondN op ↔ OneLayer.CondN op := by
  simp only [CondN, OneLayer.CondN, phi_eq, side_eq, closed_eq]

end

private theorem together_reach (A : BottomUp rk) (hA : ∀ q, ∃ t, A.run t = q) {q q' p p' : Fin A.n}
    (h : Together A q q' p p') : DTD.PReach A.step q q' p p' := by
  induction h with
  | here => exact .refl
  | up f i c _ ih =>
    have hc : ∀ j, ∃ t, DTD.runT A.step t = c j := fun j => by
      obtain ⟨t, e⟩ := hA (c j)
      exact ⟨toT t, by rw [← e, ← run_eq]; exact DTD.runT_eq (up A) _⟩
    have := ih.step f i fun j => Classical.choose (hc j)
    simp only [fun j => Classical.choose_spec (hc j)] at this
    exact this

private theorem vecOp_eq (A : BottomUp rk) (r : Nat) (hr : ∀ f, rk f ≤ r + 2) {N : Nat}
    (enc : (Fin (r+1) → Fin A.n) → Fin N) (dec : Fin N → Fin (r+1) → Fin A.n) :
    vecOp A r hr enc dec = DTD.opB r hr enc dec A.step id := by
  funext g x y
  refine Fin.cases ?_ (fun f => ?_) g
  · simp only [vecOp, DTD.opB, Fin.cases_zero, id]
    congr 1; funext j
    obtain ⟨j, hj⟩ := j
    cases j <;> rfl
  · rfl

/-! ## The theorems -/

/-- **Theorem 1.** `decideClosure` decides, for every ranked alphabet and every deterministic bottom-up tree automaton,
whether its language is a Boolean combination of languages of deterministic top-down tree automata. -/
theorem closure_decidable (s : Nat) (rk : Fin s → Nat) (A : BottomUp rk) :
    decideClosure s rk A = true ↔ BoolClosure A.lang :=
  (DTD.decideClosure_correct s rk (up A)).trans (closure_lang A).symm

/-- **Theorem 2.** A finite algebra with finitely many binary operations is path-definable iff (S) and (N) hold. -/
theorem criterion (p n : Nat) (op : Fin p → Fin n → Fin n → Fin n) :
    PathDefinable op ↔ CondS op ∧ CondN op := by
  rw [definable_eq, condS_eq, condN_eq]; exact full p n op

/-- **Proposition 3.** The language of a minimal automaton is in the Boolean closure iff its algebra of vectors is
path-definable. -/
theorem reduction (A : BottomUp rk) (hA : Minimal A) (r : Nat) (hr : ∀ f, rk f ≤ r + 2) {N : Nat}
    (enc : (Fin (r+1) → Fin A.n) → Fin N) (dec : Fin N → Fin (r+1) → Fin A.n) (hed : ∀ v, dec (enc v) = v) :
    BoolClosure A.lang ↔ PathDefinable (vecOp A r hr enc dec) := by
  have lang : (up A).lang = fun t => A.final (DTD.runT A.step t) = true :=
    funext fun t => by rw [show DTD.runT A.step t = (up A).run t from DTD.runT_eq (up A) t]; rfl
  have run : ∀ q, ∃ t, DTD.runT A.step t = q := fun q => by
    obtain ⟨t, e⟩ := (value_iff A q).1 (hA.1 q)
    exact ⟨toT t, by rw [← e, ← run_eq]; exact DTD.runT_eq (up A) _⟩
  rw [closure_lang, definable_eq, vecOp_eq, lang]
  by_cases v : Nonempty (Fin N)
  · obtain ⟨v⟩ := v
    refine DTD.closure_iff_definable r hr enc dec A.step A.final id ⟨fun x => run x, fun t => ⟨t, rfl⟩,
      fun t => DTD.Eqv.rfl' A.step A.final, fun t t' h => ?_⟩ hed v
    exact hA.2 _ _ fun p p' k => h p p' (together_reach A (fun q => (value_iff A q).1 (hA.1 q)) k)
  · have no : DTD.Tree rk → False := fun t => v ⟨enc fun _ => DTD.runT A.step t⟩
    have none : OneLayer.Tree (Fin (s+1)) (Fin N) → False := fun t => v ⟨OneLayer.val (DTD.opB r hr enc dec A.step id) t⟩
    have e : (fun t => A.final (DTD.runT A.step t) = true) = fun _ : DTD.Tree rk => True :=
      funext fun t => (no t).elim
    rw [e]
    exact ⟨fun _ => ⟨1, fun q _ => q, 0, fun t => (none t).elim⟩, fun _ => .full⟩

/-! ## The example -/

/-- One operation on `{0, 1, 2}`: `1 · 1 = 1`, `2 · 0 = 2 · 2 = 2`, and all other products are 0. -/
def exampleOp (x y : Fin 3) : Fin 3 :=
  match x, y with
  | 1, 1 => 1
  | 2, 0 => 2
  | 2, 2 => 2
  | _, _ => 0

/-- Symbol 0 is binary, the symbols 1, 2, 3 are constants. -/
abbrev exampleRank (i : Fin 4) : Nat := if i = 0 then 2 else 0

/-- The automaton that evaluates `exampleOp`, where symbol `i+1` is the constant with value `i`. It accepts the trees
with value 2. -/
def exampleAut : BottomUp exampleRank where
  n := 3
  step f c := if h : f = 0 then exampleOp (c ⟨0, by subst h; decide⟩) (c ⟨1, by subst h; decide⟩) else Fin.ofNat 3 (f.val - 1)
  final q := q == 2

private theorem example_minimal : Minimal exampleAut := by
  constructor
  · have c : ∀ f : Fin 4, f ≠ 0 → ∃ t, exampleAut.run t = (Fin.ofNat 3 (f.val - 1) : Fin 3) := fun f h =>
      ⟨.node f fun i => absurd i.isLt (by simp [exampleRank, h]), by simp [BottomUp.run, exampleAut, h]⟩
    have : ∀ q : Fin 3, ∃ f : Fin 4, f ≠ 0 ∧ (Fin.ofNat 3 (f.val - 1) : Fin 3) = q := by decide
    intro q
    refine (value_iff _ q).2 ?_
    obtain ⟨f, h, e⟩ := this q
    obtain ⟨t, k⟩ := c f h
    exact ⟨t, k.trans e⟩
  · intro q q' h
    have a := h _ _ .here
    have b := h _ _ (.up (0 : Fin 4) (⟨1, by decide⟩ : Fin 2) (fun _ => (2 : Fin 3)) .here)
    have key : ∀ q q' : Fin 3, (q == 2) = (q' == 2) → (exampleOp 2 q == 2) = (exampleOp 2 q' == 2) → q = q' := by
      decide
    exact key q q' a b

private def relabel : BinTree (Fin 1) (Fin 3) → BinTree (Fin 5) (Fin 3)
  | .leaf a => .leaf a
  | .node _ l r => .node 1 (relabel l) (relabel r)

/-- **The example.** The operation satisfies (S) and fails (N), and the language of the trees with value 2 isn't in the
Boolean closure. -/
theorem example_not_closure :
    CondS (fun _ : Fin 1 => exampleOp) ∧ ¬ CondN (fun _ : Fin 1 => exampleOp) ∧ ¬ BoolClosure exampleAut.lang := by
  have same : (fun _ : Fin 1 => exampleOp) = OneLayer.ex := rfl
  refine ⟨(condS_eq _).2 (same ▸ OneLayer.ex_S), fun h => OneLayer.ex_not_N (same ▸ (condN_eq _).1 h), fun h => ?_⟩
  have h := (reduction exampleAut example_minimal 0 (by decide) (N := 3) (fun v => v 0) (fun x _ => x)
    (fun v => funext fun i => congrArg v (Fin.ext (by omega)))).1 h
  obtain ⟨n, δ, s, h⟩ := h
  refine OneLayer.ex_not_definable (same ▸ (definable_eq _).1 ⟨n, fun q γ => δ q (1, γ.2), s, fun t t' e => ?_⟩)
  have val : ∀ t, value (vecOp exampleAut 0 (by decide) (N := 3) (fun v => v 0) (fun x _ => x)) (relabel t) =
      value (fun _ : Fin 1 => exampleOp) t := by
    intro t
    induction t with
    | leaf a => rfl
    | node f l r h h' => simp only [relabel, value, h, h']; rfl
  have occ : ∀ t (q q' : Fin n) (a : Fin 3), (∃ u, (u, a) ∈ leaves (relabel t) ∧ u.foldl δ q = q') ↔
      ∃ u, (u, a) ∈ leaves t ∧ u.foldl (fun q γ => δ q (1, γ.2)) q = q' := by
    intro t
    induction t with
    | leaf b =>
      intro q q' a
      simp only [relabel, leaves, List.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨u, k, e⟩ => ⟨[], ⟨rfl, k.2⟩, by rw [k.1] at e; exact e⟩,
        fun ⟨u, k, e⟩ => ⟨[], ⟨rfl, k.2⟩, by rw [k.1] at e; exact e⟩⟩
    | node f l r hl hr =>
      intro q q' a
      have L := hl (δ q (1, false)) q' a
      have R := hr (δ q (1, true)) q' a
      simp only [relabel, leaves, List.mem_append, List.mem_map, Prod.mk.injEq] at L R ⊢
      constructor
      · rintro ⟨_, ⟨⟨u, _⟩, k, rfl, rfl⟩ | ⟨⟨u, _⟩, k, rfl, rfl⟩, e⟩
        · obtain ⟨u, k, e⟩ := L.1 ⟨u, k, e⟩
          exact ⟨_, .inl ⟨_, k, rfl, rfl⟩, e⟩
        · obtain ⟨u, k, e⟩ := R.1 ⟨u, k, e⟩
          exact ⟨_, .inr ⟨_, k, rfl, rfl⟩, e⟩
      · rintro ⟨_, ⟨⟨u, _⟩, k, rfl, rfl⟩ | ⟨⟨u, _⟩, k, rfl, rfl⟩, e⟩
        · obtain ⟨u, k, e⟩ := L.2 ⟨u, k, e⟩
          exact ⟨_, .inl ⟨_, k, rfl, rfl⟩, e⟩
        · obtain ⟨u, k, e⟩ := R.2 ⟨u, k, e⟩
          exact ⟨_, .inr ⟨_, k, rfl, rfl⟩, e⟩
  rw [← val t, ← val t']
  exact h _ _ fun q a => (occ t s q a).trans ((e q a).trans (occ t' s q a).symm)

/-! ## Remarks on the example, and the two languages of Löding and Thomas

All trees here have one binary symbol, 0, and three constants, 1, 2 and 3. -/

/-- The set in (N) for `γ = (·, L)`, `M = θ_(γ,0)` and `R = id` is `{0, 2}`. -/
theorem example_set (b : Fin 3) :
    side (fun _ : Fin 1 => exampleOp) (0, false) 0 ∘ side (fun _ : Fin 1 => exampleOp) (0, false) b ∘ id =
      side (fun _ : Fin 1 => exampleOp) (0, false) 0 ↔ b = 0 ∨ b = 2 := by
  constructor
  · intro h
    replace h : exampleOp (exampleOp 2 b) 0 = exampleOp 2 0 := congrFun h 2
    revert h; revert b; decide
  · intro h; funext x; revert x; revert h; revert b; decide

/-- The constants at the leaves, from left to right. -/
def word : Tree exampleRank → List (Fin 4)
  | .node f c => if h : f = 0 then word (c ⟨0, by subst h; decide⟩) ++ word (c ⟨1, by subst h; decide⟩) else [f]

/-- The subtrees that branch off to the right of the leftmost path. -/
def branches : Tree exampleRank → List (Tree exampleRank)
  | .node f c => if h : f = 0 then c ⟨1, by subst h; decide⟩ :: branches (c ⟨0, by subst h; decide⟩) else []

private theorem word_zero (c) : word (.node 0 c) = word (c ⟨0, by decide⟩) ++ word (c ⟨1, by decide⟩) := rfl
private theorem branches_zero (c) : branches (.node 0 c) = c ⟨1, by decide⟩ :: branches (c ⟨0, by decide⟩) := rfl
private theorem word_const (f c) (h : f ≠ 0) : word (.node f c) = [f] := by unfold word; simp [h]
private theorem branches_const (f c) (h : f ≠ 0) : branches (.node f c) = [] := by unfold branches; simp [h]

private theorem word_ne (t : Tree exampleRank) : word t ≠ [] := by
  induction t with
  | node f c ih =>
    unfold word; split
    · intro h; exact ih _ (List.append_eq_nil_iff.1 h).1
    · simp

private theorem example_one (t : Tree exampleRank) : exampleAut.run t = (1 : Fin 3) ↔ ∀ a, a ∈ word t → a = 2 := by
  induction t with
  | node f c ih =>
    by_cases h : f = 0
    · subst h
      have key : ∀ x y : Fin 3, exampleOp x y = 1 ↔ x = 1 ∧ y = 1 := by decide
      refine (key (exampleAut.run (c ⟨0, by decide⟩)) (exampleAut.run (c ⟨1, by decide⟩))).trans ?_
      refine (and_congr (ih _) (ih _)).trans ?_
      simp only [word_zero, List.mem_append]
      exact ⟨fun h a k => k.elim (h.1 a) (h.2 a), fun h => ⟨fun a k => h a (.inl k), fun a k => h a (.inr k)⟩⟩
    · have key : ∀ f : Fin 4, f ≠ 0 → ((Fin.ofNat 3 (f.val - 1) : Fin 3) = 1 ↔ f = 2) := by decide
      simp only [word_const f c h, BottomUp.run, exampleAut, h, dite_false, List.mem_singleton, forall_eq]
      exact key f h

/-- The trees with value 2 are those whose leftmost leaf is the constant with value 2 (symbol 3) and in which no
subtree branching off to the right of the leftmost path has only leaves with value 1 (symbol 2). -/
theorem example_lang (t : Tree exampleRank) :
    exampleAut.lang t ↔ (word t).head? = some 3 ∧ ∀ r, r ∈ branches t → ¬ ∀ a, a ∈ word r → a = 2 := by
  have e : exampleAut.lang t ↔ exampleAut.run t = (2 : Fin 3) := beq_iff_eq
  rw [e]
  clear e
  induction t with
  | node f c ih =>
    by_cases h : f = 0
    · subst h
      have key : ∀ x y : Fin 3, exampleOp x y = 2 ↔ x = 2 ∧ ¬ y = 1 := by decide
      refine (key (exampleAut.run (c ⟨0, by decide⟩)) (exampleAut.run (c ⟨1, by decide⟩))).trans ?_
      refine (and_congr (ih _) (not_congr (example_one _))).trans ?_
      have hd : ∀ l l' : List (Fin 4), l ≠ [] → (l ++ l').head? = l.head? := by
        intro l l' h; cases l with | nil => exact absurd rfl h | cons a l => rfl
      simp only [word_zero, branches_zero, hd _ _ (word_ne _), List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
    · have key : ∀ f : Fin 4, f ≠ 0 → ((Fin.ofNat 3 (f.val - 1) : Fin 3) = 2 ↔ f = 3) := by decide
      simp only [word_const f c h, branches_const f c h, BottomUp.run, exampleAut, h, dite_false, List.head?_cons, Option.some.injEq, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
      exact key f h

/-- The automaton that evaluates `op`, where the constant `f` has the value `val f`. -/
def opAut {n : Nat} (op : Fin n → Fin n → Fin n) (val : Fin 4 → Fin n) (final : Fin n → Bool) : BottomUp exampleRank where
  n := n
  step f c := if h : f = 0 then op (c ⟨0, by subst h; decide⟩) (c ⟨1, by subst h; decide⟩) else val f
  final := final

/-- Counting up to 2. -/
def countOp (x y : Fin 3) : Fin 3 := Fin.ofNat 3 (min 2 (x.val + y.val))

/-- The automaton for "exactly one leaf 2". -/
def countAut : BottomUp exampleRank := opAut countOp (fun f => if f = 2 then 1 else 0) fun q => q == 1

/-- States: 0 neither 2 nor 3, 1 only 2, 2 only 3, 3 both but no 2 left of a 3, 4 some 2 left of a 3. -/
def orderOp (x y : Fin 5) : Fin 5 :=
  if x = 4 ∨ y = 4 ∨ ((x = 1 ∨ x = 3) ∧ (y = 2 ∨ y = 3)) then 4 else if x = 0 then y else if y = 0 then x
  else if x = y then x else 3

/-- The automaton for "some leaf 2 is to the left of some leaf 3". -/
def orderAut : BottomUp exampleRank :=
  opAut orderOp (fun f => if f = 2 then 1 else if f = 3 then 2 else 0) fun q => q == 4

/-- The state of `opAut` at the root, as a number below `n`. -/
private def opRun {n : Nat} (op : Fin n → Fin n → Fin n) (val : Fin 4 → Fin n) (final : Fin n → Bool)
    (t : Tree exampleRank) : Fin n := (opAut op val final).run t

private theorem opRun_zero {n : Nat} (op : Fin n → Fin n → Fin n) (val final c) :
    opRun op val final (.node 0 c) = op (opRun op val final (c ⟨0, by decide⟩)) (opRun op val final (c ⟨1, by decide⟩)) := rfl

private theorem opRun_const {n : Nat} (op : Fin n → Fin n → Fin n) (val final f c) (h : f ≠ 0) :
    opRun op val final (.node f c) = val f := by
  show (if h : f = 0 then _ else val f) = val f
  simp [h]

private theorem opAut_minimal {n : Nat} (op : Fin n → Fin n → Fin n) (val : Fin 4 → Fin n) (final : Fin n → Bool)
    (gen : ∀ S : Fin n → Bool, (∀ f, f ≠ 0 → S (val f) = true) → (∀ x y, S x = true → S y = true → S (op x y) = true) →
      ∀ q, S q = true)
    (sep : ∀ q q', final q = final q' → (∀ x, final (op q x) = final (op q' x)) → (∀ x, final (op x q) = final (op x q')) →
      q = q') : Minimal (opAut op val final) := by
  constructor
  · intro q
    have := gen (fun q => @decide (IsValue (opAut op val final) q) (Classical.propDecidable _)) (fun f h => by
      have : IsValue (opAut op val final) (val f) := by
        have := IsValue.node (A := opAut op val final) f (fun i => absurd i.isLt (by simp [exampleRank, h]))
          (fun i => absurd i.isLt (by simp [exampleRank, h]))
        simpa only [opAut, h, dite_false] using this
      simpa using this) (fun x y hx hy => by
      have hx : IsValue (opAut op val final) x := by simpa using hx
      have hy : IsValue (opAut op val final) y := by simpa using hy
      have := IsValue.node (A := opAut op val final) 0 (fun | ⟨0, _⟩ => x | ⟨i + 1, _⟩ => y)
        (fun | ⟨0, _⟩ => hx | ⟨i + 1, _⟩ => hy)
      have : IsValue (opAut op val final) (op x y) := this
      simpa using this) q
    simpa using this
  · intro q q' h
    exact sep q q' (h _ _ .here)
      (fun x => h (op q x) (op q' x) (Together.up (A := opAut op val final) (q := q) (q' := q') (0 : Fin 4) ⟨0, by decide⟩ (fun _ => x) .here))
      (fun x => h (op x q) (op x q') (Together.up (A := opAut op val final) (q := q) (q' := q') (0 : Fin 4) ⟨1, by decide⟩ (fun _ => x) .here))

/-- For an associative operation with neutral element 0, the word `(·, L)` satisfies the hypothesis of (S). -/
private theorem idem {n : Nat} (op : Fin (n+1) → Fin (n+1) → Fin (n+1)) (as : ∀ x y z, op (op x y) z = op x (op y z))
    (one : ∀ x, op x 0 = x) (m : Fin (n+1) → Fin (n+1)) :
    Phi (fun _ : Fin 1 => op) ([(0, false)] ++ [(0, false)]) m ↔ Phi (fun _ : Fin 1 => op) [(0, false)] m := by
  constructor
  · rintro ⟨b, _, ⟨c, _, rfl, rfl⟩, rfl⟩
    exact ⟨op c b, id, rfl, funext fun x => as x c b⟩
  · rintro ⟨b, _, rfl, rfl⟩
    exact ⟨b, _, ⟨0, id, rfl, rfl⟩, funext fun x => congrArg (fun z => op z b) (one x).symm⟩

/-- **Counting.** The trees with exactly one leaf 2: the automaton is minimal, and its operation violates `ekk = ek`. -/
theorem counting : (∀ t, countAut.lang t ↔ (word t).count 2 = 1) ∧ Minimal countAut ∧
    ∃ v, v ≠ [] ∧ (∀ m, Phi (fun _ : Fin 1 => countOp) (v ++ v) m ↔ Phi (fun _ : Fin 1 => countOp) v m) ∧
      ∃ e k, Phi (fun _ : Fin 1 => countOp) v e ∧ Phi (fun _ : Fin 1 => countOp) v k ∧ e ∘ k ∘ k ≠ e ∘ k := by
  refine ⟨fun t => ?_, opAut_minimal _ _ _ ?_ (by decide), [(0, false)], by simp, idem countOp (by decide) (by decide),
    side (fun _ : Fin 1 => countOp) (0, false) 0, side (fun _ : Fin 1 => countOp) (0, false) 1, ⟨0, id, rfl, rfl⟩, ⟨1, id, rfl, rfl⟩, fun h => absurd (congrFun h 0) (by decide)⟩
  · have run : ∀ t, opRun countOp (fun f => if f = 2 then 1 else 0) (fun q => q == 1) t =
        Fin.ofNat 3 (min 2 ((word t).count 2)) := by
      intro t
      induction t with
      | node f c ih =>
        by_cases h : f = 0
        · subst h
          rw [opRun_zero, ih, ih, word_zero]
          apply Fin.ext
          simp only [countOp, List.count_append, Fin.ofNat]
          omega
        · rw [opRun_const _ _ _ _ _ h, word_const f c h]
          clear ih c
          revert h; revert f; decide
    have e : countAut.lang t ↔ opRun countOp (fun f => if f = 2 then 1 else 0) (fun q => q == 1) t = 1 := beq_iff_eq
    rw [e, run, Fin.ext_iff]
    simp only [Fin.ofNat]
    show min 2 _ % 3 = 1 ↔ _
    omega
  · intro S c o q
    have h0 : S 0 = true := c 1 (by decide)
    have h1 : S 1 = true := c 2 (by decide)
    have h2 : S 2 = true := o 1 1 h1 h1
    match q with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2

/-- **Ordering.** The trees in which some leaf 2 is to the left of some leaf 3: the automaton is minimal, and its
operation violates `ekk' = ek'k`. -/
theorem ordering : (∀ t, orderAut.lang t ↔ [2, 3].Sublist (word t)) ∧ Minimal orderAut ∧
    ∃ v, v ≠ [] ∧ (∀ m, Phi (fun _ : Fin 1 => orderOp) (v ++ v) m ↔ Phi (fun _ : Fin 1 => orderOp) v m) ∧
      ∃ e k k', Phi (fun _ : Fin 1 => orderOp) v e ∧ Phi (fun _ : Fin 1 => orderOp) v k ∧
        Phi (fun _ : Fin 1 => orderOp) v k' ∧ e ∘ k ∘ k' ≠ e ∘ k' ∘ k := by
  refine ⟨fun t => ?_, opAut_minimal _ _ _ ?_ (by decide), [(0, false)], by simp, idem orderOp (by decide) (by decide),
    side (fun _ : Fin 1 => orderOp) (0, false) 0, side (fun _ : Fin 1 => orderOp) (0, false) 1, side (fun _ : Fin 1 => orderOp) (0, false) 2, ⟨0, id, rfl, rfl⟩, ⟨1, id, rfl, rfl⟩,
    ⟨2, id, rfl, rfl⟩, fun h => absurd (congrFun h 0) (by decide)⟩
  · let st : Bool → Bool → Bool → Fin 5 := fun d e s =>
      if s then 4 else if d then (if e then 3 else 1) else if e then 2 else 0
    have two : ∀ l l' : List (Fin 4), [2, 3].Sublist (l ++ l') ↔
        [2, 3].Sublist l ∨ [2, 3].Sublist l' ∨ (2 ∈ l ∧ 3 ∈ l') := by
      intro l l'
      constructor
      · intro h
        obtain ⟨a, b, e, ha, hb⟩ := List.sublist_append_iff.1 h
        match a, e with
        | [], e => exact .inr (.inl (by rw [List.nil_append] at e; exact e ▸ hb))
        | [x], e =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj e
          exact .inr (.inr ⟨List.singleton_sublist.1 ha, List.singleton_sublist.1 hb⟩)
        | [x, y], e =>
          have h := List.cons.inj e
          exact .inl (h.1 ▸ (List.cons.inj h.2).1 ▸ ha)
        | x :: y :: z :: a, e => simp at e
      · rintro (h | h | ⟨h, h'⟩)
        · exact h.trans (List.sublist_append_left _ _)
        · exact h.trans (List.sublist_append_right _ _)
        · exact (List.singleton_sublist.2 h).append (List.singleton_sublist.2 h')
    -- a pair needs both constants
    have both : ∀ l : List (Fin 4), [2, 3].Sublist l → 2 ∈ l ∧ 3 ∈ l := fun l h =>
      ⟨h.subset (by simp), h.subset (by simp)⟩
    have run : ∀ t, opRun orderOp (fun f => if f = 2 then 1 else if f = 3 then 2 else 0) (fun q => q == 4) t =
        st (decide (2 ∈ word t)) (decide (3 ∈ word t)) (decide ([2, 3].Sublist (word t))) := by
      intro t
      induction t with
      | node f c ih =>
        by_cases h : f = 0
        · subst h
          rw [opRun_zero, ih, ih, word_zero]
          simp only [List.mem_append, two, Bool.decide_or, Bool.decide_and]
          have b1 := both (word (c ⟨0, by decide⟩))
          have b2 := both (word (c ⟨1, by decide⟩))
          rw [← decide_eq_true_iff (p := List.Sublist _ _), ← decide_eq_true_iff (p := 2 ∈ _),
            ← decide_eq_true_iff (p := 3 ∈ _)] at b1 b2
          revert b1 b2
          generalize decide (2 ∈ word (c ⟨0, _⟩)) = d1
          generalize decide (3 ∈ word (c ⟨0, _⟩)) = e1
          generalize decide ([2, 3].Sublist (word (c ⟨0, _⟩))) = s1
          generalize decide (2 ∈ word (c ⟨1, _⟩)) = d2
          generalize decide (3 ∈ word (c ⟨1, _⟩)) = e2
          generalize decide ([2, 3].Sublist (word (c ⟨1, _⟩))) = s2
          revert d1 e1 s1 d2 e2 s2
          decide
        · rw [opRun_const _ _ _ _ _ h, word_const f c h]
          clear ih c
          revert h; revert f; decide
    have e : orderAut.lang t ↔
        opRun orderOp (fun f => if f = 2 then 1 else if f = 3 then 2 else 0) (fun q => q == 4) t = 4 := beq_iff_eq
    rw [e, run]
    refine Iff.trans ?_ decide_eq_true_iff
    generalize decide (2 ∈ word t) = d
    generalize decide (3 ∈ word t) = e
    generalize decide ([2, 3].Sublist (word t)) = s
    revert d e s
    decide
  · intro S c o q
    have h0 : S 0 = true := c 1 (by decide)
    have h1 : S 1 = true := c 2 (by decide)
    have h2 : S 2 = true := c 3 (by decide)
    have h3 : S 3 = true := o 2 1 h2 h1
    have h4 : S 4 = true := o 1 2 h1 h2
    match q with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4

-- The procedure gives the same answer, and accepts the language of the trees with value 1.
#guard decideClosure 4 exampleRank exampleAut = false
#guard decideClosure 4 exampleRank { exampleAut with final := fun q => q.val == 1 } = true

end Challenge

/-- info: 'Challenge.closure_decidable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.closure_decidable
/-- info: 'Challenge.decideClosure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Challenge.decideClosure
/-- info: 'Challenge.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.criterion
/-- info: 'Challenge.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.reduction
/-- info: 'Challenge.example_not_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.example_not_closure
/-- info: 'Challenge.example_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Challenge.example_set
/-- info: 'Challenge.example_lang' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Challenge.example_lang
/-- info: 'Challenge.counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.counting
/-- info: 'Challenge.ordering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Challenge.ordering
