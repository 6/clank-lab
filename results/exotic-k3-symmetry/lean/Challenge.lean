import Gluing

/-!
The statements that Lean checks for the paper, written out once more. Each `example` states a
result and is closed by the theorem of that name, so the build fails if the two differ.

The definitions, all in `Gluing.lean`:

* `Grp G`: an associative product on `G` with a left identity and left inverses.
* `alt n u v`: the word `u v u ...` with `n` letters.
* `pow c n`: the `n`-th power of `c`.
* `Signed x y`: `x = y` or `x = y⁻¹`.
-/

open ExoticK3

/-- Small tests of the definitions. -/
example {G : Type u} [Grp G] (u v : G) : alt 3 u v = u * (v * (u * 1)) := rfl
example {G : Type u} [Grp G] (c : G) : pow c 2 = c * (c * 1) := rfl
example {G : Type u} [Grp G] (x y : G) : Signed x y ↔ (x = y ∨ x = y⁻¹) := Iff.rfl

/-- The group form of the local lemma, for the torus knot `T(2, 2g+1)` and all signs. -/
example {G : Type u} [Grp G] (g : Nat) {p p' A L a z : G} {B S u v l B' S' u' v' l' : G}
    (fiber : ∃ e, Signed e z ∧ a = A*e) (disk : z = p*p')
    (knot : alt (2*g+1) u v = alt (2*g+1) v u)
    (lam : l * pow (u*u) (2*g+1) = alt (2*g+1) u v * alt (2*g+1) u v)
    (glueL : Signed l p) (glueM : Signed u A)
    (mix : Signed B A) (circle : S = L*(B*B)) (commV : S*v = v*S)
    (knot' : alt (2*g+1) u' v' = alt (2*g+1) v' u')
    (lam' : l' * pow (u'*u') (2*g+1) = alt (2*g+1) u' v' * alt (2*g+1) u' v')
    (glueL' : Signed l' p') (glueM' : Signed u' A)
    (mix' : Signed B' A) (circle' : S' = L*(B'*B')) (commV' : S'*v' = v'*S')
    (deadA : a = 1) (deadL : L = 1) :
    p = 1 ∧ p' = 1 ∧ A = 1 ∧ u = 1 ∧ v = 1 ∧ S = 1 ∧ u' = 1 ∧ v' = 1 ∧ S' = 1 :=
  localLemma g fiber disk knot lam glueL glueM mix circle commV knot' lam' glueL' glueM' mix'
    circle' commV' deadA deadL

/-- Clearance from another family, for integers. -/
example {H d d' r x e n : Int} (hx : -d ≤ x ∧ x ≤ d) (he : e = 1 ∨ e = -1)
    (gap : 4*r < d'-d) (half : 2*d' < H) (hd : 0 < d) (hr : 0 < r) :
    2*r < x-(e*d'+n*H) ∨ x-(e*d'+n*H) < -(2*r) :=
  awayOther hx he gap half hd hr

/-- Clearance from the other tori of the same family, for integers. -/
example {H d f r x y e n m : Int} (he : e = 1 ∨ e = -1)
    (hx : 0 ≤ e*x ∧ e*x ≤ d) (hy : 0 ≤ e*y ∧ e*y ≤ f)
    (hd : 4*r < d) (hf : 4*r < f) (halfd : 8*r < H-2*d) (halff : 8*r < H-2*f) (hr : 0 < r)
    (e' : Int) (he' : e' = 1 ∨ e' = -1) (other : ¬(e' = e ∧ n = 0 ∧ m = 0)) :
    (2*r < x-(e'*d+n*H) ∨ x-(e'*d+n*H) < -(2*r)) ∨
    (2*r < y-(e'*f+m*H) ∨ y-(e'*f+m*H) < -(2*r)) :=
  awayOwn he hx hy hd hf halfd halff hr e' he' other

/-- The bound on the coefficients of a basic class. -/
example {b1 b2 b3 k : Int}
    (bound : ∀ c1 c2 c3 : Int, c1 ≠ 0 → c2 ≠ 0 → c3 ≠ 0 →
      b1*c1+b2*c2+b3*c3 ≤ k*(c1.natAbs+c2.natAbs+c3.natAbs)) : b1 ≤ k ∧ -k ≤ b1 :=
  coefficient bound

/-! The axioms used. -/

/-- info: 'ExoticK3.localLemma' depends on axioms: [propext] -/
#guard_msgs in #print axioms localLemma

/-- info: 'ExoticK3.awayOther' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms awayOther

/-- info: 'ExoticK3.awayOwn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms awayOwn

/-- info: 'ExoticK3.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coefficient
