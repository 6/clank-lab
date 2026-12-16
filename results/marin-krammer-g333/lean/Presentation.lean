import Model
namespace Marin

def atm (i : Fin 9) : Word :=
  let S : Letter := (0,true)
  let T : Letter := (1,true)
  let U : Letter := (2,true)
  let s : Letter := (0,false)
  let t : Letter := (1,false)
  match i.val with
  | 0 => [S]
  | 1 => [T]
  | 2 => [U]
  | 3 => [t,U,T]
  | 4 => [s,T,S]
  | 5 => [s,U,S]
  | 6 => [s,t,U,T,S]
  | _ => [s,t,S,U,s,T,S]

def deltaWord : Word := [(2,true),(1,true),(0,true)]
def inverseWord (l : Word) : Word := l.reverse.map (fun x => (x.1,!x.2))

/-- The four letters S, T, U, V and their inverses satisfy the
    Corran–Picantin relations. The remaining data are abbreviations. -/
structure Presented {G : Type} (m : Model G) : Prop where
  inv : ∀ (i : Fin 4) (b : Bool), m.mul (m.letter (i,b)) (m.letter (i,!b)) = m.one
  braid : ∀ i : Fin 4, i ≠ 0 →
    m.eval [(0,true),(i,true),(0,true)] = m.eval [(i,true),(0,true),(i,true)]
  eqVU : m.eval [(2,true),(1,true)] = m.eval [(3,true),(2,true)]
  eqTV : m.eval [(2,true),(1,true)] = m.eval [(1,true),(3,true)]
  atom : ∀ a, m.simple (false,a) = m.eval (atm a)
  coatom : ∀ a, m.simple (true,a) = m.eval (deltaWord ++ inverseWord (atm a))
  delta : m.delta 1 = m.eval deltaWord
end Marin
