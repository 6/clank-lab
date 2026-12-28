import Speed.Work
open T

-- Rank budgets start at zero. Closed-form controls from BDK §§3-4.
def line : Nat → T
  | 0 => tip
  | n+1 => add tip (line n)

def star : Nat → T
  | 0 => tip
  | n+1 => add (star n) tip

example : decision tip 0 = true := by decide
example : decision (line 1) 1000000 = false := by decide
example : decision (line 2) 0 = false := by decide
example : decision (line 2) 1 = true := by decide
example : decision (line 4) 1 = false := by decide
example : decision (line 4) 2 = true := by decide
example : decision (sd (star 3)) 2 = false := by decide
example : decision (sd (star 3)) 3 = true := by decide
example : decision (sd (star 4)) 3 = false := by decide
example : decision (sd (star 4)) 4 = true := by decide

-- Centre fails when made black, two leaves suffice when it is white.
example : wins [black (star 3)] 1 = false := by decide
example : decision (star 3) 1 = true := by decide
-- A white child with an impossible first option and a viable second one.
example : wins [black (add tip (add (add tip tip) (line 1)))] 1 = true := by decide
example : price 2 [1,1] = some 3 := by decide
example : price 3 [4,4] = none := by decide
example : price 3 [3,4] = some 7 := by decide
