/- The finite implications of the two-anchor proof. Lean 4.34.0, no
   Mathlib. This is a direct enumeration by the kernel. Importantly, the
   two rejected comparison tables are listed separately. No list from
   a solver or from anchor_check.py is assumed. -/
import Std

namespace TwoAnchors

inductive Letter | O | A | M | Z
deriving DecidableEq, Repr
open Letter

-- At o the three neighbors are in positive order. At each other
-- vertex, true means the pair in increasing order appears after o
-- in this order. The four patterns read +−+−, +−−+, ++++, ++−−.
def left : Letter → Bool
  | O | A => false
  | M | Z => true
def mid : Letter → Bool
  | O | M => true
  | A | Z => false
def right : Letter → Bool
  | O | Z => false
  | M | A => true

structure Comparisons where
  xy : Bool
  xz : Bool
  yz : Bool
deriving DecidableEq, Repr

-- A comparison must describe a total order on three elements.
def Comparisons.ok (r : Comparisons) : Bool :=
  (r.xy != r.yz) || (r.xy == r.xz)

-- Parity of the permutation of the three elements, true if even.
def Comparisons.sign (r : Comparisons) : Bool :=
  (r.xy ^^ r.xz) ^^ r.yz

structure Fans where
  i : Comparisons
  j : Comparisons
  k : Comparisons
  l : Comparisons
deriving DecidableEq, Repr

def fans (a b c d : Letter) : Fans :=
  ⟨⟨left a, left b, left c⟩, ⟨mid a, mid b, left d⟩,
   ⟨right a, mid c, mid d⟩, ⟨right b, right c, right d⟩⟩

-- Only two images of the first forbidden rotation system are needed.
-- Label o i j k l as 1 2 3 4 5, start each other row at 1.
-- Relabel 12345 by 51234, giving 2345 1453 1542 1253 1234.
def obstruction₁ : Fans :=
  ⟨⟨false,false,true⟩, ⟨false,false,false⟩,
   ⟨true,true,false⟩, ⟨true,true,true⟩⟩
-- Relabel 12345 by 15234, giving 2345 1354 1425 1352 1234.
def obstruction₂ : Fans :=
  ⟨⟨true,true,false⟩, ⟨false,true,true⟩,
   ⟨false,false,true⟩, ⟨true,true,true⟩⟩

def Fans.ok (f : Fans) : Bool :=
  f.i.ok && f.j.ok && f.k.ok && f.l.ok &&
  decide (f ≠ obstruction₁) && decide (f ≠ obstruction₂)

-- Apply the four-vertex rule on i,j,k,l. Relative sign at j then
-- relative sign at k separate the four outcomes. Sign at l is redundant.
def Fans.kind (f : Fans) : Letter :=
  if f.i.sign == f.j.sign then
    if f.i.sign == f.k.sign then M else Z
  else
    if f.i.sign == f.k.sign then O else A

def AM (a : Letter) := a = A ∨ a = M
def MZ (a : Letter) := a = M ∨ a = Z
def OM (a : Letter) := a = O ∨ a = M

def Row (a b : Letter) : Prop :=
  ((a = A ∨ a = Z) ∧ (b = O ∨ b = A)) ∨ (OM a ∧ MZ b)

def Column (c d : Letter) : Prop :=
  ((c = O ∨ c = Z) ∧ (d = A ∨ d = Z)) ∨ (AM c ∧ OM d)

def Rules (a b c d e : Letter) : Prop :=
  (b = d → b ≠ O → c = b) ∧
  (b = O → c = O → d = O → OM a) ∧
  (a = O → b = O → c = O → d = O → e = M) ∧
  (OM a → OM b → OM c → OM d → e ≠ A) ∧
  (b = A → MZ c → a = O ∨ a = A) ∧
  (b = A → MZ d → a = A ∨ a = Z) ∧
  (b = A → MZ c → MZ d → a = A) ∧
  (a = M → MZ c → MZ d → b = M) ∧
  (a = M → MZ c → MZ b) ∧
  (a = M → MZ d → OM b) ∧
  (Row a b → Column c d → e ≠ Z)

set_option synthInstance.maxSize 4096 in
instance (a b c d e : Letter) : Decidable (Rules a b c d e) := by
  unfold Rules Row Column AM MZ OM
  infer_instance

def check (a b c d : Letter) : Bool :=
  let f := fans a b c d
  !f.ok || decide (Rules a b c d f.kind)

def allLetters (p : Letter → Bool) : Bool :=
  p O && p A && p M && p Z

theorem each {p : Letter → Bool} (hp : allLetters p) (a : Letter) : p a := by
  simp only [allLetters, Bool.and_eq_true] at hp
  cases a <;> simp [hp.1.1.1, hp.1.1.2, hp.1.2, hp.2]

set_option maxHeartbeats 1000000 in
theorem exhausted :
    allLetters fun a => allLetters fun b =>
      allLetters fun c => allLetters fun d => check a b c d := by
  decide +kernel

theorem local_rules (a b c d : Letter) (h : (fans a b c d).ok) :
    Rules a b c d (fans a b c d).kind := by
  have ht := each (each (each (each exhausted a) b) c) d
  simpa [check, h] using ht

#print axioms local_rules
end TwoAnchors
