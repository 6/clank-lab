import Reduction
namespace Marin

/-- Four possible coordinates tested by an exit letter. -/
inductive Slot where | X | Y | Z | T

def get : Slot → Row → Series
  | .X, p => p.1
  | .Y, p => p.2.1
  | .Z, p => p.2.2.1
  | .T, p => p.2.2.2

theorem active {p : Row} (h : AllNonzero p) (s : Slot) :
    get s p ≠ (fun _ => 0) := by
  obtain ⟨a,b,c,d⟩ := h
  cases s
  · exact a
  · exact b
  · exact c
  · exact d

inductive Core where | I | A | B

def cycle (p : Row) : Nat → Row
  | 0 => p
  | n+1 => rot (cycle p n)

def move (p : Row) (i : Nat) (f : Core) (j : Nat) : Row :=
  cycle (match f with
    | .I => cycle p i
    | .A => stepA (cycle p i)
    | .B => stepB (cycle p i)) j

theorem turn_many {p r : Row} (h : Change p r) (i : Nat) :
    Change p (cycle r i) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact .turn ih

theorem move_valid (p i f j) : Change p (move p i f j) := by
  have h := turn_many (Change.keep (p := p)) i
  apply turn_many
  cases f
  · exact h
  · exact .A h
  · exact .B h

variable {V : Type}

/-- Projective row space with a disjoint zero. A coatom uses the
    projective class of p E_x, an atom its fixed line. Interpret
    series over the Laurent series field so the formulas apply even
    away from polynomial tuples. -/
structure Diagrams (ok : Factor → Factor → Prop) (act : Factor → V → V)
    (zero : V) (ray : Factor → Row → V) : Prop where
  initial : ∀ x, ∃ v, act x v = ray x seed
  injectiveChart : ∀ x p, get .X p ≠ (fun _ => 0) → ray x p ≠ zero
  directOrEntry : ∀ x y, ok x y → x.1 = false →
    ∀ p, act y (ray x p) = ray y seed
  exit : ∀ x y, ok x y → x.1 = true → y.1 = false →
    ∃ s, ∀ p, get s p ≠ (fun _ => 0) → act y (ray x p) = ray y seed
  internal : ∀ x y, ok x y → x.1 = true → y.1 = true →
    ∃ i f j, i < 3 ∧ j < 3 ∧ ∀ p, act y (ray x p) = ray y (move p i f j)

def chartOf (ray : Factor → Row → V) (x : Factor) (p : Row) (v : V) : Prop :=
  Reach p ∧ v = ray x p

theorem charts_of_diagrams {ok act zero} {ray : Factor → Row → V}
    (h : Diagrams ok act zero ray) (pos : Positive) :
    Charts ok act zero (chartOf ray) where
  init x := by
    obtain ⟨v,hv⟩ := h.initial x
    exact ⟨v,.start,hv⟩
  live x p v hv := by
    obtain ⟨hp,rfl⟩ := hv
    exact h.injectiveChart x p (active (pos.nonzero hp) .X)
  step x y p v hxy hv hn := by
    obtain ⟨hp,rfl⟩ := hv
    cases a : x.1 with
    | false => exact ⟨seed,.reset,.start,h.directOrEntry x y hxy a p⟩
    | true =>
      cases b : y.1 with
      | false =>
        obtain ⟨s,hs⟩ := h.exit x y hxy a b
        exact ⟨seed,.reset,.start,hs p (active hn s)⟩
      | true =>
        obtain ⟨i,f,j,_,_,he⟩ := h.internal x y hxy a b
        have m := move_valid p i f j
        exact ⟨_,m,m.preserves hp,he p⟩

#print axioms charts_of_diagrams
end Marin
