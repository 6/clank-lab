import Speed.Allocation
import Speed.Optimize
open T

theorem roundsOK (k : Nat) (t : T) : Built k t ↔ ∃ m, Fits k t m :=
  ⟨fun h => ⟨_,h.full⟩, fun ⟨_,h⟩ => h.built⟩

theorem solved : Claim :=
  main_of_inputs ⟨branchOK, allocationOK, optimizeOK, roundsOK, forcedOK⟩

inductive Vertex : T → Type
  | base : Vertex tip
  | left : Vertex a → Vertex (add a b)
  | right : Vertex b → Vertex (add a b)

-- f attaches the exterior of the current piece at its old root.
noncomputable def focus (f : T → T) {t : T} (v : Vertex t) : T :=
  Vertex.rec (motive := fun _ _ => (T → T) → T) (fun f => f tip)
    (fun {_ b} _ go f => go fun x => f (add x b))
    (fun {_ a} _ go f => go fun x => add x (f a)) v f

theorem focus_base (f : T → T) : focus f .base = f tip := rfl
theorem focus_left (f : T → T) {a b : T} (v : Vertex a) :
    focus f (@Vertex.left a b v) = focus (fun x => f (add x b)) v := rfl
theorem focus_right (f : T → T) {a b : T} (v : Vertex b) :
    focus f (@Vertex.right b a v) = focus (fun x => add x (f a)) v := rfl

def orientations : T → (T → T) → List T
  | tip, f => [f tip]
  | add a b, f => orientations a (fun x => f (add x b)) ++
    orientations b (fun x => add x (f a))

theorem enumerates (t r : T) (f : T → T) :
    r ∈ orientations t f ↔ ∃ v : Vertex t, focus f v = r := by
  induction t generalizing f with
  | tip =>
    simp only [orientations, List.mem_singleton]
    exact ⟨fun e => ⟨.base,e.symm⟩,fun ⟨v,h⟩ => by cases v; exact h.symm⟩
  | add a b ia ib =>
    rw [orientations,List.mem_append,ia,ib]
    constructor
    · rintro (⟨v,h⟩|⟨v,h⟩)
      · exact ⟨.left v,h⟩
      · exact ⟨.right v,h⟩
    · rintro ⟨v,h⟩
      cases v with
      | left v => exact .inl ⟨v,h⟩
      | right v => exact .inr ⟨v,h⟩

mutual
def black : T → Host
  | tip => .leaf
  | add a b => .more (black a) (white b)
def white : T → Choices
  | tip => .nil
  | add a b => .cons (black b) (white a)
end

def edges : T → Nat
  | tip => 0
  | add a b => edges a + edges b + 1

def feasible (t : T) (k : Nat) : Prop :=
  ∃ v : Vertex t, ∃ u, Keeps (black (focus id v)) u ∧ Built k u

-- The two functions that call each other, together.
abbrev colours : (T → Host) × (T → Choices) := (black, white)

def decision (t : T) (k : Nat) : Bool :=
  wins ((orientations t id).map colours.1) (min k (edges t))

def sd : T → T
  | tip => tip
  | add a b => add (sd a) (add tip (sd b))

def Answer : Prop :=
  (∀ t k, decision t k = true ↔ feasible t k) ∧
  (∀ t k, decision (sd t) k = true ↔ Built k t)

theorem lengths (t : T) (f : T → T) : (orientations t f).length = edges t + 1 := by
  induction t generalizing f <;> simp [orientations, edges, *] <;> omega

theorem original (t : T) (f : T → T) : f t ∈ orientations t f := by
  induction t generalizing f with
  | tip => simp [orientations]
  | add a b ia ib =>
    rw [orientations,List.mem_append]
    exact .inl (ia (fun x => f (add x b)))

theorem sizeFocus {t} (v : Vertex t) (f : T → T) (c : Nat)
    (h : ∀ x, edges (f x) = edges x + c) :
    edges (focus f v) = edges t + c := by
  induction v generalizing f c with
  | base => exact h _
  | @left a b v ih =>
    rw [focus_left, ih _ (edges b + c + 1)]
    · simp only [edges]; omega
    · intro x; rw [h,edges]; omega
  | @right b a v ih =>
    rw [focus_right, ih _ (edges a + c + 1)]
    · simp only [edges]; omega
    · intro x; rw [edges,h]; omega

theorem Keeps.size {h u} (w : Keeps h u) : ∀ t, black t = h → edges u ≤ edges t := by
  induction w using Keeps.rec
      (motive_2 := fun bs u _ => ∀ t, white t = bs → edges u ≤ edges t) with
  | leaf => intro t _; exact Nat.zero_le _
  | more _ _ ia ib =>
    rintro (_|⟨a,b⟩) eq
    · contradiction
    · simp only [black,Host.more.injEq] at eq
      have := ia a eq.1
      have := ib b eq.2
      simp only [edges]; omega
  | first _ ih t eq =>
    cases t with
    | tip => contradiction
    | add a b =>
      simp only [white,Choices.cons.injEq] at eq
      have := ih b eq.1
      rw [edges]; omega
  | later _ ih t eq =>
    cases t with
    | tip => contradiction
    | add a b =>
      simp only [white,Choices.cons.injEq] at eq
      have := ih a eq.2
      rw [edges]; omega

theorem Built.mono (h : Built k t) (l : k ≤ m) : Built m t := by
  induction l with
  | refl => exact h
  | step _ ih => exact .idle ih

theorem enough (t : T) : Built (edges t) t := by
  induction t with
  | tip => exact .tip
  | add a b ia ib =>
    rw [edges]
    exact .join .here (ia.mono (by omega)) (ib.mono (by omega))

theorem correct (t : T) (k : Nat) : decision t k = true ↔ feasible t k := by
  rw [decision,solved.1]
  simp only [BDK,List.mem_map,enumerates,feasible]
  constructor
  · rintro ⟨_,⟨_,⟨v,rfl⟩,rfl⟩,u,w,h⟩
    exact ⟨v,u,w,h.mono (Nat.min_le_left ..)⟩
  · rintro ⟨v,u,w,h⟩
    refine ⟨_,⟨_,⟨v,rfl⟩,rfl⟩,u,w,?_⟩
    have := w.size _ rfl
    have := sizeFocus v id 0 (fun x => rfl)
    rcases Nat.le_total k (edges t) with l|l
    · rwa [Nat.min_eq_left l]
    · rw [Nat.min_eq_right l]
      exact (enough u).mono (by omega)

theorem flipOne (h : Built k t) : ∀ a b, t = add a b → Built k (add b a) := by
  induction h with
  | tip => intro a b e; contradiction
  | idle _ ih => exact fun a b e => .idle (ih a b e)
  | join c hx hy ix iy =>
    rintro a b rfl
    cases c with
    | here => exact .join .here hy hx
    | left s => exact .join (.right s) (ix _ _ rfl) hy
    | right s => exact .join (.left s) (ix _ _ rfl) hy
