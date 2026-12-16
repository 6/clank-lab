import Tables

namespace Marin.Explicit

def pick (i : Ix) : Code := [⟨i,0,0,0,1⟩]
def col : Slot → Ix
  | .X => 0 | .Y => 1 | .Z => 2 | .T => 3
def start : Code :=
  [⟨0,0,1,0,1⟩, ⟨0,1,1,0,1⟩, ⟨0,2,1,0,1⟩, ⟨0,3,0,0,1⟩,
   ⟨0,3,1,0,2⟩, ⟨0,3,2,0,-1⟩, ⟨0,3,3,0,1⟩]
def turn : Code := [⟨1,0,0,0,1⟩, ⟨2,1,0,0,1⟩, ⟨0,2,0,0,1⟩, ⟨3,3,0,0,1⟩]
def op : Core → Code
  | .I => eye
  | .A => [⟨0,0,0,0,1⟩, ⟨1,1,0,0,1⟩, ⟨2,2,0,0,1⟩,
           ⟨0,3,0,0,1⟩, ⟨1,3,0,0,1⟩, ⟨2,3,0,0,1⟩, ⟨0,3,1,0,-1⟩,
           ⟨1,3,1,0,-1⟩, ⟨2,3,1,0,-1⟩, ⟨3,3,2,0,1⟩]
  | .B => [⟨3,0,1,0,1⟩, ⟨2,1,1,0,1⟩, ⟨0,2,0,0,1⟩,
           ⟨0,3,0,0,1⟩, ⟨0,3,1,0,-1⟩, ⟨0,3,2,0,1⟩, ⟨1,3,1,0,-1⟩,
           ⟨2,3,0,0,1⟩, ⟨3,3,1,0,1⟩]

def turns : Nat → Code
  | 0 => eye
  | n+1 => prod (turns n) turn
def transition (i : Nat) (f : Core) (j : Nat) := prod (prod (turns i) (op f)) (turns j)

structure Edge where
  minus : Bool
  power : ℤ
  slot : Slot
  before : Fin 3
  core : Core
  afterRot : Fin 3

def shape (x y : Factor) (e : Edge) : Code :=
  if x.1 then
    if y.1 then transition e.before e.core e.afterRot else pick (col e.slot)
  else if y.1 then start else pick 0

def sign (b : Bool) : ℤ := if b then -1 else 1
def edgeCheck (x y : Factor) (e : Edge) :=
  check (prod (E x) (D y)) (scale e.power 0 (sign e.minus) (prod (shape x y e) (E y)))
end Marin.Explicit
