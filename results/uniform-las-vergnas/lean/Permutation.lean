import SetLaws
namespace LV
variable {n : Nat} {A : Board n}

def minor (A : Board n) (s : A.S) (x y : A.E) := A.lt y x ^^ pair A s x y

def Cross (A : Board n) (s : A.S) (x y z t : A.E) :=
  GP (minor A s x y ^^ minor A s z t)
     (minor A s x z ^^ minor A s y t)
     (minor A s x t ^^ minor A s y z)

theorem reversed (law : Laws A) (s : A.S) {x y} (ne : x ≠ y) :
    minor A s y x = !minor A s x y := by
  have e : A.ins (A.ins s y) x = A.ins (A.ins s x) y := by
    apply law.ext
    intro u
    simp only [law.put]
    grind
  unfold minor pair
  rw [e]
  rcases law.linear x y ne with h|h
  · rw [law.asymm _ _ h, h]; simp
  · rw [law.asymm _ _ h, h]; simp

private theorem tailFlip (a b c : Bool) (h : GP a b c) : GP (!a) c b := by
  cases a <;> cases b <;> cases c <;> simp_all [GP]
private theorem midFlip (a b c : Bool) (h : GP a b c) : GP b a (!c) := by
  cases a <;> cases b <;> cases c <;> simp_all [GP]

variable (law : Laws A) {s : A.S} {x y z t : A.E}
include law
theorem sw1 (ne : x ≠ y) (h : Cross A s x y z t) : Cross A s y x z t := by
  unfold Cross
  rw [reversed law s ne, Bool.not_xor, Bool.xor_comm (minor A s y z),
      Bool.xor_comm (minor A s y t)]
  exact tailFlip _ _ _ h

theorem sw2 (ne : y ≠ z) (h : Cross A s x y z t) : Cross A s x z y t := by
  unfold Cross
  rw [reversed law s ne, Bool.xor_not]
  exact midFlip _ _ _ h

theorem sw3 (ne : z ≠ t) (h : Cross A s x y z t) : Cross A s x y t z := by
  unfold Cross
  rw [reversed law s ne, Bool.xor_not]
  exact tailFlip _ _ _ h

theorem sorted (r : Regular A) (g : Grassmann A)
    (xy : A.lt x y) (yz : A.lt y z) (zt : A.lt z t)
    (hx : ¬ A.has s x) (hy : ¬ A.has s y) (hz : ¬ A.has s z) (ht : ¬ A.has s t) :
    Cross A s x y z t := by
  have xz := r.trans _ _ _ xy yz
  have yt := r.trans _ _ _ yz zt
  have xt := r.trans _ _ _ xz zt
  simp only [Cross, minor, law.asymm _ _ xy, law.asymm _ _ xz, law.asymm _ _ xt,
    law.asymm _ _ yz, law.asymm _ _ yt, law.asymm _ _ zt, Bool.false_xor]
  exact g s x y z t xy yz zt hx hy hz ht

theorem shuffle (r : Regular A) (g : Grassmann A)
    (xy : A.lt x y) (zt : A.lt z t)
    (xz : x ≠ z) (xt : x ≠ t) (yz : y ≠ z) (yt : y ≠ t)
    (hx : ¬ A.has s x) (hy : ¬ A.has s y) (hz : ¬ A.has s z) (ht : ¬ A.has s t) :
    Cross A s x y z t := by
  rcases law.linear x z xz with a|a
  · rcases law.linear y z yz with b|b
    · exact sorted law r g xy b zt hx hy hz ht
    rcases law.linear y t yt with c|c
    · exact sw2 law yz.symm (sorted law r g a b c hx hz hy ht)
    exact sw2 law yz.symm (sw3 law yt.symm (sorted law r g a zt c hx hz ht hy))
  rcases law.linear x t xt with b|b
  · rcases law.linear y t yt with c|c
    · exact sw2 law yz.symm (sw1 law xz.symm (sorted law r g a xy c hz hx hy ht))
    exact sw2 law yz.symm (sw1 law xz.symm (sw3 law yt.symm
      (sorted law r g a b c hz hx ht hy)))
  exact sw2 law yz.symm (sw1 law xz.symm (sw3 law yt.symm (sw2 law xt.symm
    (sorted law r g zt b xy hz ht hx hy))))

theorem anyOrder (r : Regular A) (g : Grassmann A)
    (xy : x ≠ y) (zt : z ≠ t)
    (xz : x ≠ z) (xt : x ≠ t) (yz : y ≠ z) (yt : y ≠ t)
    (hx : ¬ A.has s x) (hy : ¬ A.has s y) (hz : ¬ A.has s z) (ht : ¬ A.has s t) :
    Cross A s x y z t := by
  rcases law.linear x y xy with a|a <;> rcases law.linear z t zt with b|b
  · exact shuffle law r g a b xz xt yz yt hx hy hz ht
  · exact sw3 law zt.symm (shuffle law r g a b xt xz yt yz hx hy ht hz)
  · exact sw1 law xy.symm (shuffle law r g a b yz yt xz xt hy hx hz ht)
  exact sw1 law xy.symm (sw3 law zt.symm (shuffle law r g a b yt yz xt xz hy hx ht hz))
end LV
