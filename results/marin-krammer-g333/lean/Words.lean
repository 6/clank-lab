import Inputs
namespace Marin.Explicit
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000
def word : Word → Code
  | [] => eye
  | x::xs => norm (prod (letter x) (word xs))
def simple (x : Factor) := word (if x.1 then deltaWord ++ inverseWord (atm x.2) else atm x.2)
def changeBasis (n : Int) (x : Code) := norm (prod G (norm (prod (scale 0 n 1 x) H)))

def atZero (x : Code) := x.filter fun t => t.b == 0
def integral (x : Code) := x.all fun t => decide (0 ≤ t.b)
def scaled (x : Factor) := changeBasis (4 - degree x) (simple x)
def J := changeBasis 1 (word deltaWord)

theorem gh : check (prod G H) eye = true := by decide +kernel
theorem hg : check (prod H G) eye = true := by decide +kernel
theorem square : check (word (deltaWord ++ deltaWord)) (scale 0 (-2) 1 eye) = true := by
  decide +kernel
theorem j_ok : integral J = true := by decide +kernel

noncomputable section
variable {R : Type} [CommRing R] (v : Vars R)

def eval (w : Word) : Mat R := readM v (word w)
theorem nil : eval v [] = 1 := read_eye v
theorem cons (a : Letter) (w : Word) :
    eval v (a::w) = readM v (letter a) * eval v w := by
  rw [eval, word, read_norm, read_prod]; rfl
theorem append (w z : Word) : eval v (w ++ z) = eval v w * eval v z := by
  induction w <;> simp [nil, cons, *, mul_assoc]

private theorem cancelOK : ∀ i b,
    check (word [(i,b),(i,!b)]) (word []) = true := by decide +kernel
private theorem braidOK : ∀ i : Fin 4, i ≠ 0 →
    check (word [(0,true),(i,true),(0,true)]) (word [(i,true),(0,true),(i,true)]) = true := by
  decide +kernel

theorem respects {w z : Word} (h : Relator w z) : eval v w = eval v z := by
  apply checked
  cases h with
  | cancel i b => exact cancelOK i b
  | braid i hi => exact braidOK i hi
  | eqVU => decide +kernel
  | eqTV => decide +kernel

def onBraid : Braid → Mat R := Braid.lift (eval v) (· * ·) (append v) (respects v)
theorem on_mul (a b : Braid) :
    onBraid v (braid.mul a b) = onBraid v a * onBraid v b :=
  Braid.lift_mul _ _ _ _ a b

theorem delta_sq : eval v deltaWord * eval v deltaWord = v.u (-2) • (1 : Mat R) := by
  rw [← append]
  exact (checked v square).trans (by simp [read_scale, v.q0])

theorem on_simple (x : Factor) :
    onBraid v (braid.simple x) = readM v (simple x) := rfl

theorem on_delta : onBraid v (braid.delta 1) = eval v deltaWord := by
  rw [braid_presented.delta, braid_eval]; rfl
end
end Marin.Explicit
