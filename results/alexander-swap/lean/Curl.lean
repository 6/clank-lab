import Reduction

/-!
The combinatorics of removing a one-contact circle. The neighboring
circle's runs can start at any cut between runs. A crossing name stands
for its whole signed attachment. Act tracks a single exchange anywhere
in the collection. The only evaluator identity is contraction of a
leaf, with no assumption on the allowed moves.
-/
namespace Curl
open Swaps
abbrev Block := List Nat
abbrev Runs := List Block

def cost (x : Runs) := x.length / 2 - 1

inductive Delete (keep : Nat → Bool) : Runs → Runs → Prop
  | inside (x : Runs) : Delete keep x (x.map (List.filter keep))
  | merge (a b : Block) (v : Nat) (t : Runs) :
      Delete keep (a :: [v] :: b :: t) ((a ++ b) :: t)
  | short {x y : Runs} (small : x.length ≤ 2) (small' : y.length ≤ 2) : Delete keep x y

/-- All adjacent pairs including across the chosen cut, with the output
started at the exchanged pair. -/
def Exchange (x : Runs) (word : Block) : Prop :=
  4 ≤ x.length ∧ ∃ (l r : Runs) (a b : Block) (t : Runs),
    x = l ++ r ∧ r ++ l = a :: b :: t ∧ word = (b :: a :: t).flatten

theorem monotone {keep x y} (del : Delete keep x y) : cost y ≤ cost x := by
  cases del <;> simp [cost] <;> omega

theorem survives {keep x y word} (del : Delete keep x y) (eq : cost y = cost x)
    (ex : Exchange x word) : Exchange y (word.filter keep) := by
  obtain ⟨active,l,r,a,b,t,hx,hr,hw⟩ := ex
  cases del with
  | short => omega
  | merge => simp [cost] at eq active; omega
  | inside x =>
    refine ⟨by simpa using active, l.map (List.filter keep), r.map (List.filter keep),
      a.filter keep, b.filter keep, t.map (List.filter keep), ?_, ?_, ?_⟩
    · rw [hx, List.map_append]
    · rw [← List.map_append, hr]; rfl
    · rw [hw, List.filter_flatten]; rfl

/- A lobe with its separating crossing at both ends gives a nonempty
linear Gauss word. Its matching is fixed-point-free, and every chord
strictly inside a chord stays inside it. This uses the alternating
unknot theorem on the lobe closed at the marked endpoints. -/
structure Gauss where
  size : Nat
  mate : Nat → Nat
  positive : 0 < size
  bound : ∀ i, i < size → mate i < size
  twice : ∀ i, i < size → mate (mate i) = i
  distinct : ∀ i, i < size → mate i ≠ i
  planar : ∀ i j, i < size → i < j → j < mate i → i < mate j ∧ mate j < mate i

def Together (g : Gauss) (i : Nat) := i < g.size ∧ g.mate i = i + 1

theorem adjacent (g : Gauss) : ∃ i, Together g i := by
  suffices go : ∀ n i, i < g.size → i < g.mate i → g.mate i - i ≤ n →
      ∃ j, Together g j by
    exact go g.size 0 g.positive (Nat.pos_of_ne_zero (g.distinct 0 g.positive))
      (by have := g.bound 0 g.positive; omega)
  intro n
  induction n with
  | zero => intro i h hi lt; omega
  | succ n ih =>
    intro i h hi lt
    by_cases e : g.mate i = i+1
    · exact ⟨i,h,e⟩
    have mb := g.bound i h
    have step : i+1 < g.size := by omega
    have hd := g.distinct (i+1) step
    have both := g.planar i (i+1) h (by omega) (by omega)
    exact ih (i+1) step (by omega) (by omega)

abbrev Circles := List Runs
abbrev Marks := List Block

def read (t : Circles) := t.map List.flatten
def weight (t : Circles) := (t.map cost).sum

/-- Reorder one circle, retaining every named contact on the rest. -/
inductive Act : Circles → Marks → Prop
  | here {x b t} : Exchange x b → Act (x :: t) (b :: read t)
  | there {x t u} : Act t u → Act (x :: t) (x.flatten :: u)

structure View where
  circles : Circles
  value : Marks → Coeffs

def View.cpx (p : View) := weight p.circles
def View.move (p : View) (w : Coeffs) :=
  ∃ z, Act p.circles z ∧ p.value z = w

/-- Order the circles as the leaf, its neighbor, and all others.
The numerical evaluator uses the attached signed corners, fixed once.
The evaluation rule is the same Reidemeister I identity for all lists,
with no requirement that the lists be related by a swap. Extend to
invalid inputs by defining the left-hand side via the right-hand side. -/
structure Leaf where
  v : Nat
  x : Runs
  y : Runs
  tail : Circles
  before : Marks → Coeffs
  after : Marks → Coeffs
  edit : Delete (· != v) x y
  order : y.flatten = x.flatten.filter (· != v)
  erase : ∀ b t, before ([v] :: b :: t) = after (b.filter (· != v) :: t)

def Leaf.old (p : Leaf) : View := ⟨[[p.v]] :: p.x :: p.tail, p.before⟩
def Leaf.new (p : Leaf) : View := ⟨p.y :: p.tail, p.after⟩

theorem transported (p : Leaf) (eq : cost p.y = cost p.x) {z}
    (h : Act p.old.circles z) :
    ∃ b t, z = [p.v] :: b :: t ∧ Act p.new.circles (b.filter (· != p.v) :: t) := by
  change Act ([[p.v]] :: p.x :: p.tail) z at h
  cases h with
  | here bad => have := bad.1; simp at this
  | there h =>
    cases h with
    | here ex =>
      exact ⟨_,_,rfl,Act.here (survives p.edit eq ex)⟩
    | there ex =>
      refine ⟨_,_,rfl,?_⟩
      rw [← p.order]
      exact Act.there ex

theorem descent (p : Leaf) :
    p.new.cpx ≤ p.old.cpx ∧ (p.new.cpx = p.old.cpx → ∀ w, p.old.move w → p.new.move w) := by
  have le := monotone p.edit
  have x : p.old.cpx = cost p.x + weight p.tail := by
    simp [View.cpx, Leaf.old, weight, cost]
  have y : p.new.cpx = cost p.y + weight p.tail := by
    simp [View.cpx, Leaf.new, weight]
  refine ⟨by omega, ?_⟩
  rintro eq w ⟨z,h,rfl⟩
  obtain ⟨b,t,rfl,move⟩ := transported p (by omega) h
  exact ⟨_,move,(p.erase b t).symm⟩

end Curl
