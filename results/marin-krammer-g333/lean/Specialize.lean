import Orbit

namespace Marin.Explicit
noncomputable section

/-- The second argument gives the powers of u indexed by all integers.
    The sparse entries use the chart variable -d*u. -/
def model {R : Type} [CommRing R] (d : R) (u : ℤ → R) := orbit (-d * u 1) u

variable {F : Type} [Field F] [CharZero F] (m : F)

/-- Here exponential c denotes the power series exp(c h). -/
def atParameter := model (exponential (1 : F) - exponential (-1 : F))
  (fun b => exponential (-(b : F) * m / 3))

theorem subst_formal (w : Word) :
    (substitute m).mapMatrix (formal w) = atParameter m w := by
  have h : ∀ b, substitute m (mono 0 b) = exponential (-(b : F) * m / 3) := by
    intro b; simp [subst_mono, neg_div]
  rw [formal, orbit_map, map_mul, map_neg, map_sub, h, funext h, subst_mono, subst_mono]
  simp [atParameter, model]

theorem irrational_faithful (hm : ∀ r : ℚ, m ≠ r) (w : Word) (h : atParameter m w = 1) :
    braid.eval w = braid.one := by
  apply formal_faithful
  apply Matrix.map_injective (subst_inj m hm)
  change (substitute m).mapMatrix (formal w) = (substitute m).mapMatrix 1
  rw [subst_formal, h, map_one]

abbrev toFrac := algebraMap Bi (FractionRing Bi)
def chartQ := -(mono 1 0 - mono (-1) 0) * mono 0 1

def formalVars : Vars (FractionRing Bi) := by
  let f := toFrac
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let a := chartQ
  have hn : a ≠ 0 := by
    unfold a chartQ
    apply mul_ne_zero
    · apply neg_ne_zero.mpr
      apply sub_ne_zero.mpr
      intro he
      have := congrArg (fun p : Bi => p (1,0)) he
      simp [mono, AddMonoidAlgebra.single_apply] at this
    · intro he
      have := congrArg (fun p : Bi => p (0,1)) he
      simp [mono, AddMonoidAlgebra.single_apply] at this
  have hq : f a ≠ 0 := by rw [← map_zero f]; exact hf.ne hn
  exact
    ⟨fun i => (f a)^i, fun b => f (mono 0 b), zpow_zero _,
      by dsimp only; rw [show mono 0 0 = 1 by rfl, map_one],
      zpow_add₀ hq, by
        intro i j
        rw [← map_mul, mono, mono, AddMonoidAlgebra.single_mul_single, one_mul]; rfl⟩

theorem formal_q : formalVars.q 1 = toFrac chartQ := zpow_one _

theorem formal_respects {w z : Word} (h : Relator w z) : formal w = formal z := by
  have hf : Function.Injective toFrac := IsFractionRing.injective _ _
  have eq (x : Word) : toFrac.mapMatrix (formal x) = eval formalVars x := by
    rw [formal, orbit_map, ← orbit_vars, formal_q]
    rfl
  apply Matrix.map_injective hf
  exact (eq w).trans ((respects formalVars h).trans (eq z).symm)

theorem parameter_respects {w z : Word} (h : Relator w z) :
    atParameter m w = atParameter m z := by
  rw [← subst_formal, ← subst_formal, formal_respects h]

def representation : Braid → Mat (PowerSeries F) :=
  Braid.lift (atParameter m) (· * ·) (by
    intro w z; simp [atParameter, model, orbit]) (parameter_respects m)

theorem representation_mul (x y : Braid) :
    representation m (braid.mul x y) = representation m x * representation m y :=
  Braid.lift_mul _ _ _ _ x y

theorem kernel (hm : ∀ r : ℚ, m ≠ r) (x : Braid) (hx : representation m x = 1) :
    x = braid.one := by
  revert hx
  refine Quotient.inductionOn x fun w => ?_
  intro h
  have he := irrational_faithful m hm w h
  rw [braid_eval] at he
  exact he

theorem representation_one : representation m Braid.one = 1 := rfl

theorem injective (hm : ∀ r : ℚ, m ≠ r) : Function.Injective (representation m) := by
  intro x y h
  have e : Braid.mul x (Braid.inv y) = Braid.one := by
    apply kernel m hm
    change representation m (braid.mul x (Braid.inv y)) = 1
    rw [representation_mul, h, ← representation_mul]
    change representation m (Braid.mul y (Braid.inv y)) = 1
    rw [Braid.mul_inv, representation_one]
  have t := congrArg (fun a => Braid.mul a y) e
  dsimp only at t
  rw [Braid.mul_assoc, Braid.inv_mul, Braid.mul_one, Braid.one_mul] at t
  exact t

#print axioms formal_faithful
#print axioms irrational_faithful
#print axioms representation_mul
#print axioms injective
end
end Marin.Explicit
