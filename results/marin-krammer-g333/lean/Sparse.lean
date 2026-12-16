import Final
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- Sparse Laurent matrices. No canonical form is assumed of the input.
   An entry (i,j,a,b,c) contributes c q^a u^b at (i,j). -/
namespace Marin.Explicit
open Matrix
noncomputable section
abbrev Ix := Fin 9
abbrev Mat (R : Type) := Matrix Ix Ix R
structure Term where
  i : Ix
  j : Ix
  a : Int
  b : Int
  c : Int

abbrev Code := List Term
variable {R : Type} [CommRing R]
structure Vars (R : Type) [CommRing R] where
  q : ℤ → R
  u : ℤ → R
  q0 : q 0 = 1
  u0 : u 0 = 1
  qa : ∀ i j, q (i+j) = q i * q j
  ua : ∀ i j, u (i+j) = u i * u j

variable (v : Vars R)
def single (t : Term) : Mat R := stdBasisMatrix t.i t.j (t.c * v.q t.a * v.u t.b)

def readM : Code → Mat R
  | [] => 0
  | x :: xs => single v x + readM xs

theorem read_append (x y : Code) : readM v (x ++ y) = readM v x + readM v y := by
  induction x <;> simp [readM, *, add_assoc]

def pair (x y : Term) : Code :=
  if x.j = y.i then [⟨x.i,y.j,x.a+y.a,x.b+y.b,x.c*y.c⟩] else []

def prod (x y : Code) := x.flatMap fun t => y.flatMap (pair t)

theorem read_pair (x y : Term) : readM v (pair x y) = single v x * single v y := by
  unfold pair single
  split
  · rename_i h
    rw [h, StdBasisMatrix.mul_same]
    simp only [readM, single, add_zero, Int.cast_mul, v.qa, v.ua]
    ring
  · rename_i h
    rw [StdBasisMatrix.mul_of_ne _ _ _ _ h, readM]

theorem read_prod (x y : Code) : readM v (prod x y) = readM v x * readM v y := by
  have aux (t : Term) : readM v (y.flatMap (pair t)) = single v t * readM v y := by
    induction y <;> simp [readM, read_append, read_pair, mul_add, *]
  unfold prod
  induction x <;> simp [readM, read_append, aux, add_mul, *]

def scale (a b c : ℤ) (x : Code) : Code :=
  x.map fun t => ⟨t.i,t.j,a+t.a,b+t.b,c*t.c⟩

theorem read_scale (a b c : ℤ) (x : Code) :
    readM v (scale a b c x) = (c * v.q a * v.u b) • readM v x := by
  unfold scale
  induction x with
  | nil => simp [readM]
  | cons t x ih =>
    rw [List.map_cons, readM, ih, readM, smul_add]
    simp only [single, smul_stdBasisMatrix, smul_eq_mul, Int.cast_mul, v.qa, v.ua]
    congr 2
    ring

def collect (x : Term) : Code → Code
  | [] => if x.c = 0 then [] else [x]
  | y::ys =>
    if x.i = y.i ∧ x.j = y.j ∧ x.a = y.a ∧ x.b = y.b then
      if x.c + y.c = 0 then ys else {x with c := x.c + y.c} :: ys
    else y :: collect x ys

theorem read_collect (x : Term) (y : Code) :
    readM v (collect x y) = single v x + readM v y := by
  induction y with
  | nil => simp only [collect]; split <;> simp [readM, single, *]
  | cons t y ih =>
    rw [collect]
    split
    · rename_i h
      obtain ⟨i,j,a,b,c⟩ := x
      obtain ⟨k,l,d,e,f⟩ := t
      simp only at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      have sum : single v ⟨i,j,a,b,c+f⟩ =
          single v ⟨i,j,a,b,c⟩ + single v ⟨i,j,a,b,f⟩ := by
        simp [single, add_mul, stdBasisMatrix_add]
      split
      · rename_i h
        rw [readM, ← add_assoc, ← sum]
        simp only at h
        simp [single,h]
      · rw [readM, readM, sum, add_assoc]
    · rw [readM, ih, readM, add_left_comm]

def norm : Code → Code
  | [] => []
  | x::xs => collect x (norm xs)

theorem read_norm (x : Code) : readM v (norm x) = readM v x := by
  induction x <;> simp [norm,read_collect,readM, *]

def check (x y : Code) : Bool := (norm (x ++ scale 0 0 (-1) y)).isEmpty

theorem checked {x y : Code} (h : check x y = true) : readM v x = readM v y := by
  have t := congrArg (readM v) (List.isEmpty_iff.mp h)
  simpa [read_norm, read_append, read_scale, v.q0, v.u0, readM, ← sub_eq_add_neg,
    sub_eq_zero] using t

def eye : Code := (List.finRange 9).map fun i => ⟨i,i,0,0,1⟩

@[simp] theorem read_eye : readM v eye = 1 := by
  have aux (l : List Ix) : readM v (l.map fun i => ⟨i,i,0,0,1⟩) =
      (l.map fun i => (stdBasisMatrix i i (1 : R) : Mat R)).sum := by
    induction l <;> simp [readM, single,v.q0,v.u0, *]
  rw [eye, aux, ← List.sum_toFinset _ (List.nodup_finRange _)]
  ext i j
  simp only [sum_apply, stdBasisMatrix, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ h; simp [h]
  · simp
end
end Marin.Explicit
