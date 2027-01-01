import TreeClosure.LeafSets
/-! Reduction from a bottom-up automaton over any ranked alphabet to path-definability of one finite binary algebra.

The elements of the binary algebra are vectors
`x_0 … x_R` of states (any `R` with all ranks ≤ `R+2`). `cons x y = x_0 :: y_0 … y_(R-1)`, and `f x y` has the state
`f(x_0, …, x_(k-2), y_0)` in every coordinate. *Every* binary tree together with a coordinate decodes to an original tree
(`D`). Padding leaves (`v0`) do occur in the codes `E`, and
the automaton `δM` collects their states along the path, so that the leaves of a tree determine the leaves of its code. -/
namespace DTD
open OneLayer (Fini val entries SameType Definable)

/-! ### Leaves of binary trees, without path words -/

section
variable {F A Q : Type}

def BLeaf (η : Q → F × Bool → Q) : OneLayer.Tree F A → Q → Q → A → Prop
  | .leaf b, q, p, a => p = q ∧ a = b
  | .node f l r, q, p, a => BLeaf η l (η q (f, false)) p a ∨ BLeaf η r (η q (f, true)) p a

theorem bleaf_iff (η : Q → F × Bool → Q) (t : OneLayer.Tree F A) :
    ∀ q p a, (∃ u, (u, a) ∈ entries t ∧ u.foldl η q = p) ↔ BLeaf η t q p a := by
  induction t with
  | leaf b =>
    intro q p a
    simp only [entries, List.mem_singleton, Prod.mk.injEq, BLeaf]
    constructor
    · rintro ⟨u, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
  | node f l r ihl ihr =>
    intro q p a
    simp only [BLeaf, ← ihl, ← ihr, entries, List.mem_append, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨u, ⟨⟨u', _⟩, h, rfl, rfl⟩ | ⟨⟨u', _⟩, h, rfl, rfl⟩, e⟩
      · exact .inl ⟨u', h, e⟩
      · exact .inr ⟨u', h, e⟩
    · rintro (⟨u, h, e⟩ | ⟨u, h, e⟩)
      · exact ⟨_, .inl ⟨_, h, rfl, rfl⟩, e⟩
      · exact ⟨_, .inr ⟨_, h, rfl, rfl⟩, e⟩
end

variable {s : Nat} {rk : Fin s → Nat} {A : Type}

def runT (step : (f : Fin s) → (Fin (rk f) → A) → A) : Tree rk → A
  | .node f c => step f (fun i => runT step (c i))

def upd {k : Nat} (xs : Fin k → A) (i : Fin k) (x : A) : Fin k → A := fun j => if j = i then x else xs j

/-- Pairs got from `(x, y)` by putting both into the same contexts, with side values that are values of trees. -/
inductive PReach (step : (f : Fin s) → (Fin (rk f) → A) → A) (x y : A) : A → A → Prop where
  | refl : PReach step x y x y
  | step {x' y'} (f : Fin s) (i : Fin (rk f)) (c : Fin (rk f) → Tree rk) : PReach step x y x' y' →
      PReach step x y (step f (upd (fun j => runT step (c j)) i x')) (step f (upd (fun j => runT step (c j)) i y'))

/-- No context separates `x` and `y`. -/
def Eqv (step : (f : Fin s) → (Fin (rk f) → A) → A) (fin : A → Bool) (x y : A) : Prop :=
  ∀ x' y', PReach step x y x' y' → fin x' = fin y'

/-- `ρ` picks representatives of the states of the minimal automaton. -/
structure Repr (step : (f : Fin s) → (Fin (rk f) → A) → A) (fin : A → Bool) (ρ : A → A) : Prop where
  onto : ∀ x, ∃ t, ρ (runT step t) = ρ x
  reach : ∀ t, ∃ t', runT step t' = ρ (runT step t)
  eqv : ∀ t, Eqv step fin (ρ (runT step t)) (runT step t)
  eq : ∀ t t', Eqv step fin (runT step t) (runT step t') → ρ (runT step t) = ρ (runT step t')

section
variable (step : (f : Fin s) → (Fin (rk f) → A) → A) (fin : A → Bool)

theorem PReach.trans {x y x' y' x'' y''} (h : PReach step x y x' y') (h' : PReach step x' y' x'' y'') :
    PReach step x y x'' y'' := by
  induction h' with
  | refl => exact h
  | step f i c _ ih => exact .step f i c ih

theorem PReach.symm {x y x' y'} (h : PReach step x y x' y') : PReach step y x y' x' := by
  induction h with
  | refl => exact .refl
  | step f i c _ ih => exact .step f i c ih

theorem Eqv.symm {x y} (h : Eqv step fin x y) : Eqv step fin y x := fun _ _ k => (h _ _ (k.symm step)).symm

theorem PReach.mid {x y x' y'} (h : PReach step x y x' y') : ∀ z, ∃ z', PReach step x z x' z' ∧ PReach step z y z' y' := by
  intro z
  induction h with
  | refl => exact ⟨z, .refl, .refl⟩
  | step f i c _ ih => obtain ⟨z', a, b⟩ := ih; exact ⟨_, .step f i c a, .step f i c b⟩

theorem Eqv.trans {x y z} (h : Eqv step fin x y) (h' : Eqv step fin y z) : Eqv step fin x z := by
  intro x' z' k
  obtain ⟨y', a, b⟩ := k.mid step y
  exact (h _ _ a).trans (h' _ _ b)

theorem Eqv.rfl' {x} : Eqv step fin x x := by
  have : ∀ x' y', PReach step x x x' y' → x' = y' := by
    intro x' y' h
    induction h with
    | refl => rfl
    | step f i c _ ih => rw [ih]
  intro x' y' h; rw [this _ _ h]

/-- Equivalent arguments, all of them values of trees, give equivalent values. -/
theorem Eqv.congr (f : Fin s) (c c' : Fin (rk f) → Tree rk)
    (h : ∀ i, Eqv step fin (runT step (c i)) (runT step (c' i))) :
    Eqv step fin (step f fun i => runT step (c i)) (step f fun i => runT step (c' i)) := by
  have key : ∀ k, k ≤ rk f → Eqv step fin (step f fun i => runT step (c i))
      (step f fun i => runT step (if i.val < k then c' i else c i)) := by
    intro k
    induction k with
    | zero => intro _; simpa using Eqv.rfl' step fin
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans step fin ?_
      let d : Fin (rk f) → Tree rk := fun i => if i.val < k then c' i else c i
      have e1 : (fun i => runT step (d i)) = upd (fun j => runT step (d j)) ⟨k, hk⟩ (runT step (c ⟨k, hk⟩)) := by
        funext j
        by_cases q : j = ⟨k, hk⟩
        · subst q; simp [upd, d]
        · simp [upd, q]
      have e2 : (fun i : Fin (rk f) => runT step (if i.val < k + 1 then c' i else c i)) =
          upd (fun j => runT step (d j)) ⟨k, hk⟩ (runT step (c' ⟨k, hk⟩)) := by
        funext j
        by_cases q : j = ⟨k, hk⟩
        · subst q; simp [upd]
        · have : j.val ≠ k := fun e => q (Fin.ext e)
          have : (j.val < k + 1) ↔ j.val < k := by omega
          simp [upd, q, d, this]
      show Eqv step fin (step f fun i => runT step (d i)) _
      rw [e1, e2]
      exact fun x' y' p => h ⟨k, hk⟩ _ _ ((PReach.step f ⟨k, hk⟩ d .refl).trans step p)
  have := key (rk f) (Nat.le_refl _)
  simpa using this

/-- Trees with the same leaves from every state of an automaton for `L` have equivalent values. -/
theorem eqv_of_leaves {Q : Type} (δ : Q → (f : Fin s) → Fin (rk f) → Q) (q0 : Q)
    (hd : DetBy δ q0 (fun t => fin (runT step t) = true)) (t t' : Tree rk)
    (h : ∀ q p a, Leaf δ t q p a ↔ Leaf δ t' q p a) : Eqv step fin (runT step t) (runT step t') := by
  have key : ∀ x' y', PReach step (runT step t) (runT step t') x' y' →
      ∃ u u', (∀ q p a, Leaf δ u q p a ↔ Leaf δ u' q p a) ∧ runT step u = x' ∧ runT step u' = y' := by
    intro x' y' k
    induction k with
    | refl => exact ⟨t, t', h, rfl, rfl⟩
    | step f i c _ ih =>
      obtain ⟨u, u', e, rfl, rfl⟩ := ih
      refine ⟨.node f (upd c i u), .node f (upd c i u'), fun q p a => ?_, ?_, ?_⟩
      · simp only [Leaf]
        refine or_congr Iff.rfl (exists_congr fun j => ?_)
        by_cases q : j = i
        · simp only [upd, q, ite_true]; exact e _ _ _
        · simp only [upd, q, ite_false]
      · simp only [runT]; congr 1; funext j; unfold upd; split <;> rfl
      · simp only [runT]; congr 1; funext j; unfold upd; split <;> rfl
  intro x' y' k
  obtain ⟨u, u', e, rfl, rfl⟩ := key x' y' k
  exact Bool.eq_iff_iff.2 (hd u u' (e q0))
end

/-! ### The binary algebra -/

section
variable (R : Nat) (hR : ∀ f, rk f ≤ R + 2) {N : Nat}
  (enc : (Fin (R+1) → A) → Fin N) (dec : Fin N → Fin (R+1) → A)
  (step : (f : Fin s) → (Fin (rk f) → A) → A) (ρ : A → A)

/-- Argument `i` of `f`: the last one from the right child, the others from the left child. -/
def pick {B : Type} (f : Fin s) (l : Fin (R+1) → B) (r : B) (i : Fin (rk f)) : B :=
  if h : i.val + 1 = rk f then r else l ⟨i.val, by have := hR f; have := i.isLt; omega⟩

/-- The first component, then the others shifted. -/
def push {B : Type} (x : B) (y : Fin (R+1) → B) : Fin (R+1) → B :=
  fun j => match j with
  | ⟨0, _⟩ => x
  | ⟨k+1, h⟩ => y ⟨k, by omega⟩

/-- Operation `0` is `cons`, operation `f+1` is the symbol `f`. -/
def opB (g : Fin (s+1)) (x y : Fin N) : Fin N :=
  Fin.cases (motive := fun _ => Fin N)
    (enc (push R (ρ (dec x 0)) (fun j => ρ (dec y j))))
    (fun f => enc fun _ => ρ (step f (pick R hR f (fun j => ρ (dec x j)) (ρ (dec y 0))))) g

abbrev BT (s N : Nat) := OneLayer.Tree (Fin (s+1)) (Fin N)

/-- The original tree at coordinate `j` of a binary tree; `rep x` is a tree for the state `x`. -/
def D (rep : A → Tree rk) : BT s N → Fin (R+1) → Tree rk
  | .leaf v => fun j => rep (dec v j)
  | .node g l r => Fin.cases (motive := fun _ => Fin (R+1) → Tree rk)
      (push R (D rep l 0) (D rep r))
      (fun f _ => .node f (pick R hR f (D rep l) (D rep r 0))) g

variable (fin : A → Bool) (hρ : Repr step fin ρ) (hed : ∀ v, dec (enc v) = v)
  (rep : A → Tree rk) (hrep : ∀ x, ρ (runT step (rep x)) = ρ x)
include hρ hed hrep

theorem val_D (t : BT s N) :
    (∀ j, ρ (dec (val (opB R hR enc dec step ρ) t) j) = ρ (runT step (D R hR dec rep t j))) ∧
    ((∃ v, t = .leaf v) ∨ val (opB R hR enc dec step ρ) t = enc fun j => ρ (runT step (D R hR dec rep t j))) := by
  have idem : ∀ t, ρ (ρ (runT step t)) = ρ (runT step t) := by
    intro t
    obtain ⟨t', e⟩ := hρ.reach t
    rw [← e]; exact (hρ.eq t' t (e ▸ hρ.eqv t)).trans e.symm
  induction t with
  | leaf v => exact ⟨fun j => (hrep _).symm, .inl ⟨v, rfl⟩⟩
  | node g l r ihl ihr =>
    have main : val (opB R hR enc dec step ρ) (.node g l r) =
        enc fun j => ρ (runT step (D R hR dec rep (.node g l r) j)) := by
      refine Fin.cases ?_ (fun f => ?_) g
      · simp only [val, opB, D, Fin.cases_zero]
        congr 1; funext j
        obtain ⟨j, hj⟩ := j
        cases j with
        | zero => exact ihl.1 0
        | succ j => exact ihr.1 _
      · simp only [val, opB, D, Fin.cases_succ, runT]
        congr 1; funext _
        let c := pick R hR f (D R hR dec rep l) (D R hR dec rep r 0)
        have hc : ∀ i, ∃ u, runT step u = ρ (runT step (c i)) := fun i => hρ.reach _
        let c' := fun i => Classical.choose (hc i)
        have hc' : ∀ i, runT step (c' i) = ρ (runT step (c i)) := fun i => Classical.choose_spec (hc i)
        have e : (pick R hR f (fun j => ρ (dec (val (opB R hR enc dec step ρ) l) j))
            (ρ (dec (val (opB R hR enc dec step ρ) r) 0))) = fun i => runT step (c' i) := by
          funext i
          rw [hc']
          simp only [c, pick]
          split
          · exact ihr.1 0
          · exact ihl.1 _
        rw [e]
        have := hρ.eq (.node f c') (.node f c)
          (Eqv.congr step fin f c' c fun i => by rw [hc']; exact hρ.eqv _)
        simpa only [runT] using this
    refine ⟨fun j => ?_, .inr main⟩
    rw [main, hed]; exact idem _

/-! ### From the class to `Definable` -/

omit hρ hed hrep in
/-- One step of the automaton on binary path words. A state is a relation: which (state, coordinate) pairs can be current
in the decoded tree, for each start pair. -/
def stepP {Q : Type} (δ : Q → (f : Fin s) → Fin (rk f) → Q) (P : Q → Fin (R+1) → Q → Fin (R+1) → Prop)
    (γ : Fin (s+1) × Bool) : Q → Fin (R+1) → Q → Fin (R+1) → Prop := fun q j p i =>
  Fin.cases (motive := fun _ => Prop)
    (match γ.2 with
      | false => i = 0 ∧ P q j p 0
      | true => ∃ h : i.val + 1 < R + 1, P q j p ⟨i.val + 1, h⟩)
    (fun f => ∃ p0 i0, P q j p0 i0 ∧ ∃ k : Fin (rk f), p = δ p0 f k ∧
      match γ.2 with
      | false => k.val + 1 ≠ rk f ∧ k.val = i.val
      | true => k.val + 1 = rk f ∧ i = 0) γ.1

omit hρ hed hrep in
/-- The second component collects the leaves of the decoded tree that are constants met on the way: a constant `f`
is a node of the binary tree. -/
def stepW {Q : Type} (δ : Q → (f : Fin s) → Fin (rk f) → Q)
    (X : (Q → Fin (R+1) → Q → Fin (R+1) → Prop) × (Q → Fin (R+1) → Q → Fin s → Prop)) (γ : Fin (s+1) × Bool) :
    (Q → Fin (R+1) → Q → Fin (R+1) → Prop) × (Q → Fin (R+1) → Q → Fin s → Prop) :=
  (stepP R δ X.1 γ, fun q j p a => X.2 q j p a ∨ (γ.1 = a.succ ∧ rk a = 0 ∧ ∃ i, X.1 q j p i))

omit hρ hed hrep in
theorem leaves_D {Q : Type} (δ : Q → (f : Fin s) → Fin (rk f) → Q) (q : Q) (j : Fin (R+1)) (p' : Q) (a : Fin s)
    (t : BT s N) : ∀ X, ((∃ p i, X.1 q j p i ∧ Leaf δ (D R hR dec rep t i) p p' a) ∨ X.2 q j p' a) ↔
    ∃ Y v, BLeaf (stepW R δ) t X Y v ∧
      ((∃ p i, Y.1 q j p i ∧ Leaf δ (rep (dec v i)) p p' a) ∨ Y.2 q j p' a) := by
  induction t with
  | leaf v =>
    intro X
    constructor
    · intro h; exact ⟨X, v, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨Y, v', ⟨rfl, rfl⟩, h⟩; exact h
  | node g l r ihl ihr =>
    intro X
    have split : (∃ Y v, BLeaf (stepW R δ) (.node g l r) X Y v ∧
          ((∃ p i, Y.1 q j p i ∧ Leaf δ (rep (dec v i)) p p' a) ∨ Y.2 q j p' a)) ↔
        ((∃ p i, stepP R δ X.1 (g, false) q j p i ∧ Leaf δ (D R hR dec rep l i) p p' a) ∨
        (∃ p i, stepP R δ X.1 (g, true) q j p i ∧ Leaf δ (D R hR dec rep r i) p p' a)) ∨
        (X.2 q j p' a ∨ (g = a.succ ∧ rk a = 0 ∧ ∃ i, X.1 q j p' i)) := by
      have hl := ihl (stepW R δ X (g, false))
      have hr := ihr (stepW R δ X (g, true))
      constructor
      · rintro ⟨Y, v, h | h, k⟩
        · rcases hl.2 ⟨Y, v, h, k⟩ with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · rcases hr.2 ⟨Y, v, h, k⟩ with h | h
          · exact .inl (.inr h)
          · exact .inr h
      · rintro ((h | h) | h)
        · obtain ⟨Y, v, h, k⟩ := hl.1 (.inl h); exact ⟨Y, v, .inl h, k⟩
        · obtain ⟨Y, v, h, k⟩ := hr.1 (.inl h); exact ⟨Y, v, .inr h, k⟩
        · obtain ⟨Y, v, h, k⟩ := hl.1 (.inr h); exact ⟨Y, v, .inl h, k⟩
    rw [split]
    refine Fin.cases ?_ (fun f => ?_) g
    · have : ¬ ((0 : Fin (s+1)) = a.succ ∧ rk a = 0 ∧ ∃ i, X.1 q j p' i) := fun h => (Fin.succ_ne_zero a) h.1.symm
      simp only [D, stepP, Fin.cases_zero, this, or_false]
      refine or_congr ?_ Iff.rfl
      constructor
      · rintro ⟨p, ⟨i, hi⟩, h, k⟩
        cases i with
        | zero => exact .inl ⟨p, 0, ⟨rfl, h⟩, k⟩
        | succ i => exact .inr ⟨p, ⟨i, by omega⟩, ⟨hi, h⟩, k⟩
      · rintro (⟨p, i, ⟨rfl, h⟩, k⟩ | ⟨p, i, ⟨hi, h⟩, k⟩)
        · exact ⟨p, 0, h, k⟩
        · exact ⟨p, ⟨i.val + 1, hi⟩, h, k⟩
    · simp only [D, stepP, Fin.cases_succ]
      constructor
      · rintro (⟨p, i, h, k⟩ | h)
        · simp only [Leaf] at k
          rcases k with ⟨h0, rfl, rfl⟩ | ⟨m, k⟩
          · exact .inr (.inr ⟨rfl, h0, i, h⟩)
          · by_cases hm : m.val + 1 = rk f
            · simp only [pick, hm, dite_true] at k
              exact .inl (.inr ⟨_, 0, ⟨p, i, h, m, rfl, hm, rfl⟩, k⟩)
            · simp only [pick, hm, dite_false] at k
              exact .inl (.inl ⟨_, _, ⟨p, i, h, m, rfl, hm, rfl⟩, k⟩)
        · exact .inr (.inl h)
      · rintro ((⟨p, i, ⟨p0, i0, h, m, rfl, hm, e⟩, k⟩ | ⟨p, i, ⟨p0, i0, h, m, rfl, hm, rfl⟩, k⟩) | h | ⟨e, h0, i, h⟩)
        · refine .inl ⟨p0, i0, h, .inr ⟨m, ?_⟩⟩
          simp only [pick, hm, dite_false]
          have : (⟨m.val, by have := i.isLt; omega⟩ : Fin (R+1)) = i := Fin.ext e
          rw [this]; exact k
        · refine .inl ⟨p0, i0, h, .inr ⟨m, ?_⟩⟩
          simp only [pick, hm, dite_true]; exact k
        · exact .inr h
        · cases Fin.succ_inj.1 e
          exact .inl ⟨p', i, h, .inl ⟨h0, rfl, rfl⟩⟩

theorem definable_of_leafSet (h : LeafSet (fun t : Tree rk => fin (runT step t) = true)) :
    Definable (opB R hR enc dec step ρ) := by
  obtain ⟨n, δ, q0, hd⟩ := h
  let St := (Fin n → Fin (R+1) → Fin n → Fin (R+1) → Prop) × (Fin n → Fin (R+1) → Fin n → Fin s → Prop)
  have hSt : Fini St := .prod (.fun (.fin _) (.fun (.fin _) (.fun (.fin _) (.fun (.fin _) .prop))))
    (.fun (.fin _) (.fun (.fin _) (.fun (.fin _) (.fun (.fin _) .prop))))
  let X0 : St := (fun q j p i => p = q ∧ i = j, fun _ _ _ _ => False)
  -- The Boolean marks the root, so that a tree with one node is recognised.
  let η : Bool × St → Fin (s+1) × Bool → Bool × St := fun x γ => (false, stepW R δ x.2 γ)
  have hfalse : ∀ (t : BT s N) x y v, BLeaf η t (false, x) y v ↔ (y.1 = false ∧ BLeaf (stepW R δ) t x y.2 v) := by
    intro t
    induction t with
    | leaf w =>
      intro x y v
      simp only [BLeaf]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h, rfl, rfl⟩; exact ⟨Prod.ext h rfl, rfl⟩
    | node g l r ihl ihr =>
      intro x y v
      simp only [BLeaf, η, ihl, ihr, ← and_or_left]
  have hroot : ∀ (t : BT s N) x v, BLeaf η t (true, X0) (true, x) v → t = .leaf v := by
    intro t x v h
    cases t with
    | leaf w => rw [h.2]
    | node g l r => simp only [BLeaf, η, hfalse] at h; simp at h
  have hnode : ∀ (t : BT s N), (¬ ∃ v, t = .leaf v) → ∀ y v, BLeaf (stepW R δ) t X0 y v ↔ BLeaf η t (true, X0) (false, y) v := by
    intro t ht y v
    cases t with
    | leaf w => exact (ht ⟨w, rfl⟩).elim
    | node g l r => simp only [BLeaf, η, hfalse, true_and]
  refine OneLayer.definable_of_fini _ (.prod .bool hSt) η (true, X0) fun t t' e => ?_
  replace e : ∀ q a, BLeaf η t (true, X0) q a ↔ BLeaf η t' (true, X0) q a := fun q a => by
    rw [← bleaf_iff, ← bleaf_iff]; exact e q a
  by_cases ht : ∃ v, t = .leaf v
  · obtain ⟨v, rfl⟩ := ht
    rw [hroot t' X0 v ((e _ _).1 ⟨rfl, rfl⟩)]
  by_cases ht' : ∃ v, t' = .leaf v
  · obtain ⟨v, rfl⟩ := ht'
    rw [hroot t X0 v ((e _ _).2 ⟨rfl, rfl⟩)]
  have V := (val_D R hR enc dec step ρ fin hρ hed rep hrep t).2.resolve_left ht
  have V' := (val_D R hR enc dec step ρ fin hρ hed rep hrep t').2.resolve_left ht'
  rw [V, V']
  congr 1; funext j
  refine hρ.eq _ _ (eqv_of_leaves step fin δ q0 hd _ _ fun q p a => ?_)
  have L := leaves_D R hR dec rep δ q j p a t X0
  have L' := leaves_D R hR dec rep δ q j p a t' X0
  have start : ∀ u, ((∃ p1 i, X0.1 q j p1 i ∧ Leaf δ (D R hR dec rep u i) p1 p a) ∨ X0.2 q j p a) ↔
      Leaf δ (D R hR dec rep u j) q p a := by
    intro u
    constructor
    · rintro (⟨_, _, ⟨rfl, rfl⟩, h⟩ | h)
      · exact h
      · exact h.elim
    · intro h; exact .inl ⟨_, _, ⟨rfl, rfl⟩, h⟩
  rw [← start t, ← start t', L, L']
  simp only [hnode t ht, hnode t' ht', e]

/-! ### From `Definable` to the class -/

omit hρ hed hrep in
def chain (v0 : Fin N) : (k : Nat) → (Fin k → BT s N) → BT s N
  | 0, _ => .leaf v0
  | k+1, g => .node 0 (g 0) (chain v0 k fun i => g i.succ)

omit hρ hed hrep in
/-- The code of an original tree. -/
def E (v0 : Fin N) : Tree rk → BT s N
  | .node f c => .node f.succ (chain v0 (rk f - 1) fun i => E v0 (c ⟨i.val, by have := i.isLt; omega⟩))
      (if h : rk f = 0 then .leaf v0 else E v0 (c ⟨rk f - 1, by omega⟩))

omit hρ hed hrep in
theorem D_chain (v0 : Fin N) : ∀ (k : Nat) (g : Fin k → BT s N) (i : Fin (R+1)) (h : i.val < k),
    D R hR dec rep (chain v0 k g) i = D R hR dec rep (g ⟨i.val, h⟩) 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k+1, g, ⟨0, _⟩, _ => rfl
  | k+1, g, ⟨i+1, hi⟩, h => by
      show D R hR dec rep (chain v0 k fun i => g i.succ) ⟨i, _⟩ = _
      rw [D_chain v0 k _ ⟨i, by omega⟩ (by simp at h; omega)]; rfl

omit hρ hed hrep in
theorem D_E (v0 : Fin N) (t : Tree rk) : D R hR dec rep (E v0 t) 0 = t := by
  induction t with
  | node f c ih =>
    simp only [E, D, Fin.cases_succ]
    congr 1; funext i
    have hi := i.isLt
    unfold pick
    split
    · next h =>
      have h0 : rk f ≠ 0 := by omega
      simp only [h0, dite_false, ih]
      congr 1; exact Fin.ext (by simp; omega)
    · next h => rw [D_chain R hR dec rep v0 _ _ _ (by simp; omega), ih]

/-- States of the binary automaton at child `i` of a node `f`, and at the padding leaves of the node. -/
def child {M : Type} (η : M → Fin (s+1) × Bool → M) (r : M) (f : Fin s) (i : Fin (rk f)) : M :=
  if i.val + 1 = rk f then η r (f.succ, true)
  else η (Nat.repeat (fun x => η x (0, true)) i.val (η r (f.succ, false))) (0, false)

def pad {M : Type} (rk : Fin s → Nat) (η : M → Fin (s+1) × Bool → M) (r : M) (f : Fin s) (p : M) : Prop :=
  p = Nat.repeat (fun x => η x (0, true)) (rk f - 1) (η r (f.succ, false)) ∨ (rk f = 0 ∧ p = η r (f.succ, true))

omit hρ hed hrep in
theorem repeat_succ' {M : Type} (g : M → M) : ∀ k x, Nat.repeat g (k+1) x = Nat.repeat g k (g x)
  | 0, _ => rfl
  | k+1, x => congrArg g (repeat_succ' g k x)

omit hρ hed hrep in
theorem bleaf_chain {M : Type} (η : M → Fin (s+1) × Bool → M) (v0 : Fin N) (p : M) :
    ∀ (k : Nat) (g : Fin k → BT s N) (r : M), BLeaf η (chain v0 k g) r p v0 ↔
      p = Nat.repeat (fun x => η x (0, true)) k r ∨
      ∃ i : Fin k, BLeaf η (g i) (η (Nat.repeat (fun x => η x (0, true)) i.val r) (0, false)) p v0 := by
  intro k
  induction k with
  | zero =>
    intro g r
    simp only [chain, BLeaf, Nat.repeat, and_true]
    exact ⟨.inl, fun h => h.elim id fun ⟨i, _⟩ => i.elim0⟩
  | succ k ih =>
    intro g r
    simp only [chain, BLeaf, ih, repeat_succ']
    constructor
    · rintro (h | h | ⟨i, h⟩)
      · exact .inr ⟨0, h⟩
      · exact .inl h
      · exact .inr ⟨i.succ, by simpa only [Fin.val_succ, repeat_succ'] using h⟩
    · rintro (h | ⟨i, h⟩)
      · exact .inr (.inl h)
      · revert h
        refine Fin.cases (fun h => .inl h) (fun i h => .inr (.inr ⟨i, ?_⟩)) i
        simpa only [Fin.val_succ, repeat_succ'] using h

omit hρ hed hrep in
theorem bleaf_E {M : Type} (η : M → Fin (s+1) × Bool → M) (v0 : Fin N) (p : M) (f : Fin s) (c : Fin (rk f) → Tree rk) (r : M) :
    BLeaf η (E v0 (.node f c)) r p v0 ↔ pad rk η r f p ∨ ∃ i, BLeaf η (E v0 (c i)) (child η r f i) p v0 := by
  simp only [E, BLeaf, bleaf_chain, pad]
  by_cases h0 : rk f = 0
  · simp only [h0, dite_true, BLeaf, and_true, true_and]
    constructor
    · rintro ((h | ⟨i, h⟩) | h)
      · exact .inl (.inl (by simpa [h0] using h))
      · exact absurd i.isLt (by omega)
      · exact .inl (.inr h)
    · rintro ((h | h) | ⟨i, h⟩)
      · exact .inl (.inl (by simpa [h0] using h))
      · exact .inr h
      · exact absurd i.isLt (by omega)
  · simp only [h0, dite_false, false_and, or_false]
    constructor
    · rintro ((h | ⟨i, h⟩) | h)
      · exact .inl h
      · have := i.isLt
        refine .inr ⟨⟨i.val, by omega⟩, ?_⟩
        have : ¬ i.val + 1 = rk f := by omega
        simpa only [child, this, ite_false] using h
      · refine .inr ⟨⟨rk f - 1, by omega⟩, ?_⟩
        have : rk f - 1 + 1 = rk f := by omega
        simpa only [child, this, ite_true] using h
    · rintro (h | ⟨i, h⟩)
      · exact .inl (.inl h)
      · have hi := i.isLt
        by_cases q : i.val + 1 = rk f
        · right
          have : i = ⟨rk f - 1, by omega⟩ := Fin.ext (by simp; omega)
          simp only [child, q, ite_true] at h
          exact this ▸ h
        · simp only [child, q, ite_false] at h
          exact .inl (.inr ⟨⟨i.val, by omega⟩, h⟩)

omit hρ hed hrep in
theorem label_E {M : Type} (η : M → Fin (s+1) × Bool → M) (v0 : Fin N) (t : Tree rk) :
    ∀ r p v, BLeaf η (E v0 t) r p v → v = v0 := by
  have hc : ∀ (k : Nat) (g : Fin k → BT s N), (∀ i r p v, BLeaf η (g i) r p v → v = v0) →
      ∀ r p v, BLeaf η (chain v0 k g) r p v → v = v0 := by
    intro k
    induction k with
    | zero => intro g _ r p v h; exact h.2
    | succ k ih =>
      intro g hg r p v h
      rcases h with h | h
      · exact hg _ _ _ _ h
      · exact ih _ (fun i => hg _) _ _ _ h
  induction t with
  | node f c ih =>
    intro r p v h
    simp only [E, BLeaf] at h
    rcases h with h | h
    · exact hc _ _ (fun i => ih _) _ _ _ h
    · by_cases h0 : rk f = 0
      · simp only [h0, dite_true] at h; exact h.2
      · simp only [h0, dite_false] at h; exact ih _ _ _ _ h

theorem leafSet_of_definable (v0 : Fin N) (h : Definable (opB R hR enc dec step ρ)) :
    LeafSet (fun t : Tree rk => fin (runT step t) = true) := by
  obtain ⟨m, η, r0, hd⟩ := h
  let δ : Fin m × (Fin m → Prop) → (f : Fin s) → Fin (rk f) → Fin m × (Fin m → Prop) :=
    fun x f i => (child η x.1 f i, fun p => x.2 p ∨ pad rk η x.1 f p)
  have key : ∀ (p : Fin m) (t : Tree rk) (x : Fin m × (Fin m → Prop)),
      (∃ y a, Leaf δ t x y a ∧ (y.2 p ∨ pad rk η y.1 a p)) ↔ (x.2 p ∨ BLeaf η (E v0 t) x.1 p v0) := by
    intro p t
    induction t with
    | node f c ih =>
      intro x
      rw [bleaf_E]
      constructor
      · rintro ⟨y, a, ⟨h0, rfl, rfl⟩ | ⟨i, h⟩, k⟩
        · exact k.elim .inl fun k => .inr (.inl k)
        · rcases (ih i _).1 ⟨y, a, h, k⟩ with (h | h) | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨i, h⟩)
      · by_cases h0 : rk f = 0
        · rintro (h | h | ⟨i, h⟩)
          · exact ⟨x, f, .inl ⟨h0, rfl, rfl⟩, .inl h⟩
          · exact ⟨x, f, .inl ⟨h0, rfl, rfl⟩, .inr h⟩
          · exact absurd i.isLt (by omega)
        · have go : ∀ i, ((δ x f i).2 p ∨ BLeaf η (E v0 (c i)) (δ x f i).1 p v0) →
              ∃ y a, Leaf δ (.node f c) x y a ∧ (y.2 p ∨ pad rk η y.1 a p) := by
            intro i h
            obtain ⟨y, a, h, k⟩ := (ih i _).2 h
            exact ⟨y, a, .inr ⟨i, h⟩, k⟩
          rintro (h | h | ⟨i, h⟩)
          · exact go ⟨0, by omega⟩ (.inl (.inl h))
          · exact go ⟨0, by omega⟩ (.inl (.inr h))
          · exact go i (.inr h)
  refine .of_fini (.prod (.fin m) (.fun (.fin m) .prop)) δ (r0, fun _ => False) fun t t' e => ?_
  have hv : val (opB R hR enc dec step ρ) (E v0 t) = val (opB R hR enc dec step ρ) (E v0 t') := by
    apply hd
    intro q a
    rw [bleaf_iff, bleaf_iff]
    have k := key q t (r0, fun _ => False)
    have k' := key q t' (r0, fun _ => False)
    simp only [false_or] at k k'
    simp only [e] at k
    constructor
    · intro h; cases label_E η v0 t _ _ _ h; exact k'.1 (k.2 h)
    · intro h; cases label_E η v0 t' _ _ _ h; exact k.1 (k'.2 h)
  have V := (val_D R hR enc dec step ρ fin hρ hed rep hrep (E v0 t)).1 0
  have V' := (val_D R hR enc dec step ρ fin hρ hed rep hrep (E v0 t')).1 0
  rw [D_E] at V V'
  have hr : ρ (runT step t) = ρ (runT step t') := by rw [← V, ← V', hv]
  have a := hρ.eqv t _ _ .refl
  have b := hρ.eqv t' _ _ .refl
  show fin (runT step t) = true ↔ fin (runT step t') = true
  rw [← a, ← b, hr]
end

/-- The reduction: the language is in the Boolean closure iff the binary algebra is path-definable. -/
theorem closure_iff_definable (R : Nat) (hR : ∀ f, rk f ≤ R + 2) {N : Nat} (enc : (Fin (R+1) → A) → Fin N)
    (dec : Fin N → Fin (R+1) → A) (step : (f : Fin s) → (Fin (rk f) → A) → A) (fin : A → Bool) (ρ : A → A)
    (hρ : Repr step fin ρ) (hed : ∀ v, dec (enc v) = v) (v0 : Fin N) :
    BoolClosure (fun t : Tree rk => fin (runT step t) = true) ↔ Definable (opB R hR enc dec step ρ) := by
  rw [closure_iff_leafSet (.fin s)]
  have hrep := fun x => Classical.choose_spec (hρ.onto x)
  exact ⟨definable_of_leafSet R hR enc dec step ρ fin hρ hed _ hrep,
    leafSet_of_definable R hR enc dec step ρ fin hρ hed _ hrep v0⟩

end DTD
