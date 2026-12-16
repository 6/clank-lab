import OrbitColumns

namespace Marin.Rigidity
open Module Explicit
open Braid (ofWord)

private lemma determine {M : Type} [Monoid M] (R R' : Braid → M)
    (one : R Braid.one = 1) (one' : R' Braid.one = 1)
    (mul : ∀ x y, R (Braid.mul x y) = R x * R y)
    (mul' : ∀ x y, R' (Braid.mul x y) = R' x * R' y)
    (genEq : ∀ i, R (ofWord [(i,true)]) = R' (ofWord [(i,true)])) :
    R = R' := by
  have allEq (a : Letter) : R (ofWord [a]) = R' (ofWord [a]) := by
    rcases a with ⟨i,_|_⟩
    · have cancel (b : Bool) :
          Braid.mul (ofWord [(i,b)]) (ofWord [(i,!b)]) = Braid.one :=
        Braid.ofWord_eq_iff.mpr (.rel (.cancel i b))
      apply left_inv_eq_right_inv (a := R (ofWord [(i,true)]))
      · rw [← mul]
        exact (congrArg R (cancel false)).trans one
      · rw [genEq, ← mul']
        exact (congrArg R' (cancel true)).trans one'
    · exact genEq i
  funext x
  refine Quotient.inductionOn x fun w => ?_
  change R (ofWord w) = R' (ofWord w)
  induction w with
  | nil => exact one.trans one'.symm
  | cons a w ih =>
    change R (ofWord ([a] ++ w)) = R' (ofWord ([a] ++ w))
    rw [Braid.ofWord_append, mul, mul', allEq, ih]

variable {K F : Type} [Field K] [Field F] [CharZero F]
variable {V : Type*} [AddCommGroup V] [Module K V]

lemma powers (f : PowerSeries F →+* K) (m : F) (b : ℤ)
    (hu : f (exponential (-m/3)) ≠ 0) :
    f (exponential (-(b : F) * m / 3)) = f (exponential (-m/3)) ^ b := by
  induction b using Int.induction_on with
  | hz => simp [exponential]
  | hp i ih =>
    rw [zpow_add₀ hu, zpow_one, ← ih, ← map_mul]
    simp only [exponential, PowerSeries.exp_mul_exp_eq_exp_add]
    push_cast
    congr 3
    ring
  | hn i ih =>
    rw [zpow_sub₀ hu, zpow_one, eq_div_iff hu, ← ih, ← map_mul]
    simp only [exponential, PowerSeries.exp_mul_exp_eq_exp_add]
    push_cast
    congr 3
    ring

/-- The remaining inputs concern the geometric representation. In its chosen
orbit basis it suffices to know the hypotheses of Orbit and the assignment of
the four positive generators. No negative-letter matching is assumed. -/
theorem faithful_of_orbit (m : F) (hm : ∀ r : ℚ, m ≠ r)
    (f : PowerSeries F →+* K) (hf : Function.Injective f)
    (B : Basis Slot K V) (S : V →ₗ[K] V) (T : Fin 3 → V →ₗ[K] V)
    (h : Orbit (f (exponential 1 - exponential (-1))) (f (exponential (-m/3))) B S T)
    (R : Braid → Mat K) (one : R Braid.one = 1)
    (mul : ∀ x y, R (Braid.mul x y) = R x * R y)
    (s : ∀ r j, R (ofWord [(0,true)]) r j = B.repr (S (B (slot j))) (slot r))
    (t : ∀ i : Fin 3, ∀ r j, R (ofWord [(i.succ,true)]) r j =
      B.repr (T i (B (slot j))) (slot r)) :
    Function.Injective R := by
  have same : R = fun x => f.mapMatrix (representation m x) := by
    apply determine _ _ one _ mul
    · intro x y
      change f.mapMatrix (representation m (braid.mul x y)) = _
      rw [representation_mul, map_mul]
    · intro i
      rw [← braid_eval, Columns.generator_eq, Columns.generator, entries_map, map_mul,
          map_neg, funext (fun b => powers f m b h.unit), braid_eval]
      ext r j
      cases i using Fin.cases with
      | zero => exact (s r j).trans (orbit_columns h r j).1
      | succ i => exact (t i r j).trans ((orbit_columns h r j).2 i)
    · rw [representation_one, map_one]
  rw [same]
  exact (Matrix.map_injective hf).comp (injective m hm)

#print axioms faithful_of_orbit
end Marin.Rigidity
