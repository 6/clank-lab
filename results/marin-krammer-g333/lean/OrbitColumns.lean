import Mathlib.Tactic.NormNum
import Rigidity
import Columns

namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Code entries)
open Explicit.Columns (columns)

/- Number the orbit basis in the order of the accepted matrix theorem. -/
def slot : Ix → Slot
  | 0 => v
  | 1 => X 0
  | 2 => X 1
  | 3 => X 2
  | 4 => A 0
  | 5 => A 1
  | 6 => A 2
  | 7 => P
  | 8 => Q

theorem distinct : ∀ i j, slot i = slot j ↔ i = j := by decide

private abbrev Entry := Slot × ℤ × ℤ × ℤ
private def atCol (s : Code) (j : Ix) : List Entry :=
  (s.filter fun t => t.j == j).map fun t => (slot t.i, t.a, t.b, t.c)

-- Regroup the sparse list by source vector, preserving term order.
private def sCol : Slot → List Entry
  | v => [(v,0,-3,1)]
  | X i => [(A i,0,0,1)]
  | A i => [(X i,0,0,1),(A i,1,-1,-1),(v,1,-1,1)]
  | P => [(Q,0,1,1)]
  | Q => [(P,0,-1,1),(Q,1,-1,-1),(v,2,-5,1),(v,2,-3,-1),(v,1,-3,1)]

private def tCol (i : Fin 3) : Slot → List Entry
  | v => [(X i,0,0,1)]
  | X j =>
    if j = i then [(v,0,0,1),(X i,1,-1,-1),(A i,1,-4,1)]
    else if j = i-1 then [(P,0,0,1)]
    else [(Q,0,0,1),(X (i+1),1,-1,-1),(v,2,-2,-1),(A (i+1),2,-2,1),
      (A i,1,-2,1),(X i,1,-1,-1),(A (i-1),1,-2,1),(A (i+1),2,-2,-1),(A i,2,-4,1)]
  | A j =>
    if j = i then [(A i,0,-3,1)]
    else if j = i-1 then [(A (i+1),0,1,1)]
    else [(A (i-1),0,-1,1),(A (i+1),1,-1,-1),(A i,1,-3,1)]
  | P => [(X (i-1),0,0,1),(P,1,-1,-1),(A i,1,-3,1)]
  | Q => [(X (i+1),0,0,1),(v,1,-1,1),(A (i+1),1,-1,-1)]

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
private theorem splitS : ∀ j, atCol (columns 0) j = sCol (slot j) := by decide +kernel
private theorem splitT : ∀ i : Fin 3, ∀ j, atCol (columns i.succ) j = tCol i (slot j) := by
  decide +kernel

variable {K : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {d u : K} {B : Basis Slot K V} {S : V →ₗ[K] V} {T : Fin 3 → V →ₗ[K] V}
private noncomputable def value (d u : K) (B : Basis Slot K V) : List Entry → V
  | [] => 0
  | (r,a,b,c) :: xs => ((c : K) * (-d*u)^a.toNat * u^b) • B r + value d u B xs

private lemma coeff (s : Code) (i j : Ix) :
    B.repr (value d u B (atCol s j)) (slot i) = entries (-d*u) (fun b => u^b) s i j := by
  induction s with
  | nil => simp [atCol, value, entries]
  | cons t ts ih =>
    by_cases hj : t.j = j <;>
      simp [atCol, hj, value, entries, Matrix.stdBasisMatrix, Finsupp.single_apply, distinct,
        ← ih] <;> simpa [atCol] using ih

private lemma scolumn (h : Orbit d u B S T) (j : Slot) :
    S (B j) = value d u B (sCol j) := by
  have hu := h.unit
  cases j <;>
    simp [sCol, value, h.Sv, h.SX, h.SP, h.SQ, (h.first _).1] <;>
    match_scalars <;>
      (try simp only [zpow_neg, zpow_ofNat, zpow_one, zpow_zero]) <;>
      norm_num <;> (try field_simp)
  ring

private lemma tcolumn (h : Orbit d u B S T) (i : Fin 3) (j : Slot) :
    T i (B j) = value d u B (tCol i j) := by
  have hu := h.unit
  have cases3 (l : Fin 3) : l = i ∨ l = i-1 ∨ l = i+1 := by
    clear * - i l; revert i l; decide
  have h₁ : i-1 ≠ i := by clear * - i; revert i; decide
  have h₂ : i+1 ≠ i := by clear * - i; revert i; decide
  have h₃ : i+1 ≠ i-1 := by clear * - i; revert i; decide
  cases j
  case' X l | A l => rcases cases3 l with e|e|e <;> subst l
  all_goals
    simp [tCol, value, h₁, h₂, h₃, h.Tv, h.TQ, (h.lastT i).1, (h.lastT i).2,
      h.TAprev, h.TAnext, h.TA, (h.first i).2, h.TXprev] <;>
      match_scalars <;>
        (try simp only [zpow_neg, zpow_ofNat, zpow_one, zpow_zero]) <;>
        norm_num <;> (try field_simp) <;> ring

theorem orbit_columns (h : Orbit d u B S T) (r j : Ix) :
    B.repr (S (B (slot j))) (slot r) = entries (-d*u) (fun b => u^b) (columns 0) r j ∧
    ∀ i : Fin 3, B.repr (T i (B (slot j))) (slot r) =
      entries (-d*u) (fun b => u^b) (columns i.succ) r j := by
  constructor
  · rw [scolumn h, ← coeff (B := B), splitS]
  · intro i
    rw [tcolumn h, ← coeff (B := B), splitT]

#print axioms orbit_columns

/- Encode a monomial action on ζ^h e_k by its axis and phase exponent.
   Axis numbers are 0,1,2. The fixed axis of (a,b) is -a. -/
abbrev Mirror := Fin 3 × Fin 3

def swap (p x : Mirror) : Mirror :=
  (p.1 - x.1, x.2 + if x.1 = -p.1 then 0 else
    if x.1 = -p.1 + 1 then p.2 else -p.2)

def conj (p x : Mirror) : Mirror := (2*p.1-x.1, 2*p.2-x.2)
def mirror : Slot → Mirror
  | v => (0,0)
  | X i => (2,-i)
  | A i => (1,i)
  | P => (0,2)
  | Q => (0,1)

def gen : Fin 4 → Mirror
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (1,1)
  | 3 => (1,2)

def orbitMirror : Slot → Mirror
  | v => gen 0
  | X i => conj (gen i.succ) (gen 0)
  | A i => conj (gen 0) (conj (gen i.succ) (gen 0))
  | P => conj (gen 2) (conj (gen 1) (gen 0))
  | Q => conj (gen 1) (conj (gen 2) (gen 0))

theorem mirrors :
    (∀ p x : Mirror, swap p (swap p x) = x) ∧
    (∀ p x t : Mirror, swap p (swap x (swap p t)) = swap (conj p x) t) ∧
    (∀ p x : Mirror, conj p x = x ↔ p = x) ∧
    (∀ p x y : Mirror, conj p x = y ↔ p = (-(x.1+y.1), -(x.2+y.2))) ∧
    (∀ i, orbitMirror (slot i) = mirror (slot i)) ∧
    (∀ i j, mirror (slot i) = mirror (slot j) ↔ i = j) := by
  decide +kernel

private def reduced (s : Code) (i j : Ix) : ℤ :=
  match s with
  | [] => 0
  | t::ts => (if t.i = i ∧ t.j = j ∧ t.a.toNat = 0 then t.c else 0) + reduced ts i j

private theorem reduced_eq (s : Code) (i j : Ix) :
    entries (0 : K) (fun _ => 1) s i j = (reduced s i j : K) := by
  induction s with
  | nil => simp [entries, reduced]
  | cons t ts ih =>
    by_cases h : t.a.toNat = 0 <;>
      simp [entries, Matrix.stdBasisMatrix, reduced, h, ih, zero_pow, apply_ite]

private theorem check_reduction : ∀ g i j,
    reduced (columns g) i j =
      if conj (gen g) (mirror (slot j)) = mirror (slot i) then 1 else 0 := by
  decide +kernel

theorem reduction (g : Fin 4) (i j : Ix) :
    entries (0 : K) (fun _ => 1) (columns g) i j =
      if conj (gen g) (mirror (slot j)) = mirror (slot i) then 1 else 0 := by
  rw [reduced_eq, check_reduction]
  split <;> simp

#print axioms mirrors
#print axioms reduction
end Marin.Rigidity
