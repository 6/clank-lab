import Std
namespace TriangleParity

/- Write the group of rotations near the identity additively. -/
class Rotation (U : Type) extends Add U, Neg U where
  assoc : ∀ a b c : U, a + b + c = a + (b + c)
  comm : ∀ a b : U, a + b = b + a
  cancel : ∀ a b : U, a + (-a + b) = b
  negAdd : ∀ a b : U, -(a + b) = -a + -b
  inv : ∀ a : U, - -a = a

variable {U K : Type} [Rotation U]
open Rotation

instance : Std.Associative (α := U) (· + ·) := ⟨assoc⟩
instance : Std.Commutative (α := U) (· + ·) := ⟨comm⟩

def mirror (a x : U) := (a + a) + -x

theorem twice (a x : U) : mirror a (mirror a x) = x := by
  unfold mirror
  rw [negAdd, inv, cancel]

theorem flip (a b c x : U) :
    mirror c (mirror b (mirror a x)) = mirror a (mirror b (mirror c x)) := by
  simp only [mirror, negAdd, inv]
  ac_rfl

theorem six (a b c x : U) :
    mirror c (mirror b (mirror a (mirror c (mirror b (mirror a x))))) = x := by
  rw [flip a b c x, twice, twice, twice]

variable (z : U → K) (sq : K → K) (u : U → U)

/-- Equal ratios of successive points use one multiplier u r. -/
def Doubles : Prop :=
  ∀ x r, z x ≠ z (x + r) →
    z (x + -u r) = sq (z x) ∧ z (x + r + u r) = sq (z (x + r))

theorem mirror_of_exception (inj : ∀ ⦃x y⦄, sq x = sq y → x = y)
    (dbl : Doubles z sq u) {a x : U} (exc : sq (sq (z a)) ≠ z a)
    (diff : z x ≠ z a) : z (mirror a x) = z a := by
  let r := -x + a
  have xr : x + r = a := cancel x a
  have ar : a + r = mirror a x := by unfold r mirror; ac_rfl
  have h := dbl x r (by rw [xr]; exact diff)
  rw [xr] at h
  apply Classical.byContradiction
  intro bad
  have j := dbl a r (by rw [ar]; exact Ne.symm bad)
  have t : a + u r + r = a + r + u r := by ac_rfl
  have k : z (a + u r) ≠ z (a + u r + r) := by
    rw [t,h.2,j.2]
    intro e
    exact bad (ar ▸ (inj e).symm)
  have l := (dbl _ _ k).1
  rw [comm a (u r), assoc, comm a (-u r), cancel, comm (u r) a, h.2] at l
  exact exc l.symm

theorem rigidity (inj : ∀ ⦃x y⦄, sq x = sq y → x = y)
    (dbl : Doubles z sq u) (a x : U) (diff : z a ≠ z x) :
    sq (sq (z a)) = z a := by
  apply Classical.byContradiction
  intro ea
  have step (v w : U) (ne : z v ≠ z w) : ∃ t, z t = sq (z v) :=
    ⟨_, (dbl v (-v + w) (by rw [cancel]; exact ne)).1⟩
  obtain ⟨b, hb⟩ := step a x diff
  have ba : z b ≠ z a := by
    intro e
    exact ea (by rw [← hb, e, ← hb, e])
  obtain ⟨c, hc⟩ := step b a ba
  have cb : z c ≠ z b := by
    intro e
    exact ba (inj (hc.symm.trans (e.trans hb)))
  have ac : z a ≠ z c := by rw [hc, hb]; exact Ne.symm ea
  have eb : sq (sq (z b)) ≠ z b := by rw [hb]; exact fun e => ea (inj e)
  have ec : sq (sq (z c)) ≠ z c := by rw [hc]; exact fun e => eb (inj e)
  have refl := @mirror_of_exception U K _ z sq u inj dbl
  have h1 := refl ea ba
  have h2 := refl eb (Ne.symm ba ∘ h1.symm.trans : z (mirror a b) ≠ z b)
  have h3 := refl ec (Ne.symm cb ∘ h2.symm.trans)
  have h4 := refl ea (Ne.symm ac ∘ h3.symm.trans)
  have h5 := refl eb (Ne.symm ba ∘ h4.symm.trans)
  have h6 := refl ec (Ne.symm cb ∘ h5.symm.trans)
  rw [six] at h6
  exact cb h6.symm
#print axioms rigidity

/-- Only these laws of the characteristic-two field are used. -/
class BinaryDomain (K : Type) extends Add K, Mul K, OfNat K 0 where
  [oneInst : OfNat K 1]
  plusAssoc : ∀ a b c : K, a + b + c = a + (b + c)
  plusComm : ∀ a b : K, a + b = b + a
  add_twice : ∀ a b : K, a + (a + b) = b
  zero : ∀ a : K, a + 0 = a
  timesComm : ∀ a b : K, a * b = b * a
  one : ∀ a : K, 1 * a = a
  distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  domain : ∀ {a b c : K}, a ≠ b → a * c = b * c → c = 0

attribute [instance_reducible, instance] BinaryDomain.oneInst
section Field
variable [BinaryDomain K]
open BinaryDomain
instance : Std.Associative (α := K) (· + ·) := ⟨plusAssoc⟩
instance : Std.Commutative (α := K) (· + ·) := ⟨plusComm⟩

theorem square_add (a b : K) :
    (a+b)*(a+b) = a*a + b*b := by
  rw [distrib, timesComm (a+b) a, timesComm (a+b) b, distrib, distrib,
      timesComm b a, plusAssoc, add_twice]

theorem sq_inj {a b : K} (e : a*a = b*b) : a = b := by
  apply Classical.byContradiction
  intro ne
  have h := domain ne (c := a+b) (by rw [distrib, distrib, e, timesComm b a, plusComm])
  have r := add_twice a b
  rw [h, zero] at r
  exact ne r

theorem ratio_unique {x y a b : K} (ab : a ≠ b)
    (p : x*b = a*y) (q : (1+x)*(1+b) = (1+a)*(1+y)) :
    x = a ∧ y = b := by
  have expand (s t : K) : (1+s)*(1+t) = (1+s*t) + (s+t) := by
    rw [timesComm, distrib, timesComm (1+t) 1, one, timesComm (1+t) s,
        distrib, timesComm s 1, one]
    ac_rfl
  rw [expand, expand, p] at q
  have r : x+b = a+y := by
    simpa only [add_twice] using congrArg (fun z => (1+a*y)+z) q
  have h : x+a = y+b := by
    calc
      x+a = (a+b)+(x+b) := by
        rw [show a+b+(x+b) = b+(b+(x+a)) by ac_rfl, add_twice]
      _ = y+b := by rw [r, show a+b+(a+y) = a+(a+(y+b)) by ac_rfl, add_twice]
  have d := domain ab (c := x+a) (by
    conv => lhs; rw [h]
    rw [distrib, distrib, ← p, timesComm b x, timesComm b a])
  have xeq := add_twice a x
  rw [plusComm x a] at d
  rw [d,zero] at xeq
  rw [← xeq] at r
  exact ⟨xeq.symm, by simpa only [add_twice] using congrArg (fun z => a+z) r.symm⟩

end Field

/-- For each chord with ends a,b and its double with ends c,d, take
the two cross-multiplied ratios at z and at 1+z. -/
def ChordRatios [BinaryDomain K] (q : U → K) : Prop :=
  ∀ x r, q (x + -u r) * (q (x+r) * q (x+r)) = (q x * q x) * q (x+r+u r)

theorem fourth [BinaryDomain K]
    (rat : ChordRatios u z)
    (rat' : ChordRatios u (fun t => 1 + z t))
    (a x : U) (diff : z a ≠ z x) :
    (z a * z a) * (z a * z a) = z a := by
  apply rigidity z (fun v => v*v) u (fun {_ _} h => sq_inj h) _ a x diff
  intro t r h
  have s := rat' t r
  dsimp only at s
  rw [square_add, square_add, BinaryDomain.one] at s
  exact ratio_unique (fun e => h (sq_inj e)) (rat t r) s

#print axioms fourth
end TriangleParity
