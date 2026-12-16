import ModelChecks
import Exponents
import Mathlib.RingTheory.AdjoinRoot

namespace Marin.Explicit
noncomputable section
open Matrix

-- Evaluate signed letters directly, allowing the chart parameter to be a nonunit.
variable {R S : Type} [CommRing R] [CommRing S]

def entries (r : R) (u : ℤ → R) : Code → Mat R
  | [] => 0
  | t::ts => stdBasisMatrix t.i t.j ((t.c : R) * r ^ t.a.toNat * u t.b) + entries r u ts

def orbit (r : R) (u : ℤ → R) (w : Word) :=
  (w.map fun i => entries r u (letter i)).prod

theorem entries_map (f : R →+* S) (r : R) (u : ℤ → R) (x : Code) :
    f.mapMatrix (entries r u x) = entries (f r) (fun b => f (u b)) x := by
  induction x with
  | nil => exact map_zero _
  | cons t ts ih =>
    rw [entries, map_add, ih, entries, RingHom.mapMatrix_apply, map_stdBasisMatrix,
      map_mul, map_mul, map_pow, map_intCast]

theorem orbit_map (f : R →+* S) (r : R) (u : ℤ → R) (w : Word) :
    f.mapMatrix (orbit r u w) = orbit (f r) (fun b => f (u b)) w := by
  unfold orbit
  induction w with
  | nil => exact map_one _
  | cons a w ih => simp only [List.map_cons, List.prod_cons, map_mul, entries_map, ih]

theorem pos_letters : ∀ i : Letter, (letter i).all (fun t => decide (0 ≤ t.a)) = true := by
  decide +kernel

theorem entries_vars (v : Vars R) (x : Code) (hx : x.all (fun t => decide (0 ≤ t.a)) = true) :
    entries (v.q 1) v.u x = readM v x := by
  induction x with
  | nil => rfl
  | cons t ts ih =>
    simp at hx
    have eq : v.q 1 ^ t.a.toNat = v.q t.a := by
      have aux (n : ℕ) : v.q 1 ^ n = v.q n := by
        induction n with
        | zero => simp [v.q0]
        | succ n ih => rw [pow_succ, ih, ← v.qa, Nat.cast_succ]
      rw [aux, Int.toNat_of_nonneg hx.1]
    rw [entries, readM, ih (by simpa using hx.2), eq]; rfl

theorem orbit_vars (v : Vars R) (w : Word) : orbit (v.q 1) v.u w = eval v w := by
  induction w with
  | nil => exact (nil v).symm
  | cons a w ih =>
    rw [cons, ← ih, ← entries_vars v _ (pos_letters a)]
    rfl

-- The independent pair z,u, with chart parameter -(z-z⁻¹)u.
def formal (w : Word) : Mat Bi :=
  orbit (-(mono 1 0 - mono (-1) 0) * mono 0 1) (mono 0) w

section Extension
open Polynomial
def quadratic (d : L) := C (1:L) * X^2 + C (-d) * X + C (-1)
def inc (d : L) := AdjoinRoot.of (quadratic d)
theorem inc_inj (d : L) : Function.Injective (inc d) := by
  apply AdjoinRoot.of.injective_of_degree_ne_zero
  rw [quadratic, degree_quadratic one_ne_zero]
  decide

def z (d : L) : (AdjoinRoot (quadratic d))ˣ :=
  let a := AdjoinRoot.root (quadratic d)
  Units.mkOfMulEqOne a (a - inc d d) (by
    have h := AdjoinRoot.eval₂_root (quadratic d)
    have aux {B : Type} [CommRing B] (f : L →+* B) (x : B) :
        (quadratic d).eval₂ f x = x^2 + -(f d) * x + -1 := by
      simp [quadratic]
    rw [aux] at h
    change a ^ 2 + -(inc d d) * a + -1 = 0 at h
    apply sub_eq_zero.mp
    convert h using 1
    ring)

theorem z_sub (d : L) : (z d).val - (z d).inv = inc d d := sub_sub_cancel _ _

def branch (d : L) : Multiplicative Index →* AdjoinRoot (quadratic d) where
  toFun i := ((z d ^ i.toAdd.1).val) * inc d (generic.u i.toAdd.2)
  map_one' := by change (z d ^ (0:ℤ)).val * inc d (generic.u 0) = 1; simp [generic.u0]
  map_mul' := by
    intro i j
    simp only [show (i * j).toAdd = i.toAdd + j.toAdd from rfl, Prod.fst_add, Prod.snd_add,
      zpow_add, Units.val_mul, LaurentPolynomial.T_add, generic.ua, map_mul]
    ring

def specialize (d : L) : Bi →+* AdjoinRoot (quadratic d) :=
  (AddMonoidAlgebra.lift ℤ Index _ (branch d)).toRingHom

theorem map_mono (d : L) (a b : ℤ) :
    specialize d (mono a b) = (z d ^ a).val * inc d (generic.u b) := by
  unfold specialize mono
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem formal_faithful (w : Word) (hw : formal w = 1) : braid.eval w = braid.one := by
  let d := -generic.q 1 * generic.u (-1)
  have hu : ∀ b, specialize d (mono 0 b) = inc d (generic.u b) := by
    intro b; simp [map_mono]
  have hd : specialize d (-(mono 1 0 - mono (-1) 0) * mono 0 1) = inc d (generic.q 1) := by
    rw [map_mul, hu, map_neg, map_sub, map_mono, map_mono, generic.u0, map_one, mul_one,
      mul_one, zpow_one, zpow_neg, zpow_one]
    change -( (z d).val - (z d).inv ) * _ = _
    rw [z_sub, ← map_neg, ← map_mul]
    congr 1
    unfold d
    rw [← neg_mul, neg_neg, mul_assoc, ← generic.ua, show (-1+1 : ℤ) = 0 by decide, generic.u0, mul_one]
  have h := congrArg (specialize d).mapMatrix hw
  rw [formal, orbit_map, hd, funext hu, map_one, ← orbit_map, orbit_vars, ← map_one (inc d).mapMatrix] at h
  exact model_faithful w (Matrix.map_injective (inc_inj d) h)
end Extension
end
end Marin.Explicit
