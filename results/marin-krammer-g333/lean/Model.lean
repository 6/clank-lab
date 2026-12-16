import Coverage
namespace Marin

abbrev Letter := Fin 4 × Bool
structure Model (G : Type) where
  one : G
  mul : G → G → G
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  letter : Letter → G
  simple : Factor → G
  delta : Int → G
  power_zero : delta 0 = one
  power_add : ∀ i j, delta (i+j) = mul (delta i) (delta j)

variable {G : Type}

def Model.prod (m : Model G) {α : Type} (f : α → G) : List α → G
  | [] => m.one
  | x::l => m.mul (f x) (m.prod f l)

def Model.eval (m : Model G) : Word → G := m.prod m.letter
def Model.path (m : Model G) : List Factor → G := m.prod m.simple
def Model.normal (m : Model G) (w : Word) (j : Int) (l : List Factor) : Prop :=
  m.eval w = m.mul (m.delta j) (m.path l)

def permitted (x y : Factor) := ¬ dualTransfer x y
structure Local (m : Model G) : Prop where
  pos : ∀ g, m.letter (g,true) = m.simple (dualAtom (dualGenerator g))
  neg : ∀ g, m.letter (g,false) = m.mul (m.delta (-1)) (m.path (dualInverseSuffix g))
  atom : ∀ a b c, dualTriple a b c →
    m.mul (m.simple (false,a)) (m.simple (false,b)) = m.simple (dualCoatom c)
  coatom : ∀ a b, dualLabel a = dualLabel b →
    m.mul (m.simple (true,a)) (m.simple (false,b)) = m.delta 1
  alias : ∀ a b, m.simple (a,b) = m.simple (a,dualLabel b)
  turn : ∀ x, m.mul (m.simple x) (m.delta 1) =
    m.mul (m.delta 1) (m.simple (dualRotate x))
  back : ∀ x, m.mul (m.simple x) (m.delta (-1)) =
    m.mul (m.delta (-1)) (m.simple (dualRotate x))

end Marin
