import Permutation
namespace LV
open Classical
local instance : Std.Commutative (fun x y : Bool => x ^^ y) := ⟨Bool.xor_comm⟩

variable {n : Nat} {A : Board n}
noncomputable def flip (A : Board n) (s : A.S) : Board n :=
  { A with f := fun u => if u = s then !(A.f u) else A.f u }

private theorem forced (a b c : Bool) (h : GP a b c) (k : GP (!a) b c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all [GP]

private theorem exchange (a b c d p q r s : Bool)
    (h : ((a ^^ p) ^^ (b ^^ q)) = ((c ^^ r) ^^ (d ^^ s))) :
    ((a ^^ s) ^^ (b ^^ r)) = ((c ^^ q) ^^ (d ^^ p)) := by
  have move (x y z : Bool) (e : x = y) : (x ^^ z) = (y ^^ z) := congrArg (· ^^ z) e
  have e := move _ _ (p ^^ q ^^ r ^^ s) h
  ac_nf at e
  simp only [Bool.xor_self, Bool.xor_false, dup] at e
  ac_nf at e ⊢

theorem rectangle (law : Laws A) (reg : Regular A) (gp : Grassmann A) (s : A.S)
    (fl : Grassmann (flip A s)) (x y z t : A.E)
    (hx : A.has s x) (hy : A.has s y) (hz : ¬ A.has s z) (ht : ¬ A.has s t) :
    (raw A s x z ^^ raw A s y t) = (raw A s x t ^^ raw A s y z) := by
  by_cases xy : x = y
  · subst y; exact Bool.xor_comm _ _
  by_cases zt : z = t
  · subst t; rfl
  have xz : x ≠ z := fun e => hz (e ▸ hx)
  have xt : x ≠ t := fun e => ht (e ▸ hx)
  have yz : y ≠ z := fun e => hz (e ▸ hy)
  have yt : y ≠ t := fun e => ht (e ▸ hy)
  let u := A.del (A.del s x) y
  have hxu : ¬ A.has u x := by simp [u, law.cut]
  have hyu : ¬ A.has u y := by simp [u, law.cut]
  have hzu : ¬ A.has u z := by simp [u, law.cut, hz]
  have htu : ¬ A.has u t := by simp [u, law.cut, ht]
  have h := anyOrder law reg gp xy zt xz xt yz yt hxu hyu hzu htu
  have law' : Laws (flip A s) :=
    ⟨law.ext, law.put, law.cut, law.linear, law.asymm⟩
  have reg' : Regular (flip A s) :=
    ⟨reg.bound, reg.inward, reg.outward, reg.twice, reg.trans, reg.swap, reg.inside, reg.outside⟩
  have h' := anyOrder law' reg' fl (s := u) (x := x) (y := y) (z := z) (t := t)
    xy zt xz xt yz yt hxu hyu hzu htu
  have ux : A.ins u x = A.del s y := by
    apply law.ext
    intro w
    simp only [u, law.cut, law.put]
    grind
  have uy : A.ins u y = A.del s x := by
    apply law.ext
    intro w
    simp only [u, law.cut, law.put]
    grind
  have uxy : A.ins (A.del s y) y = s := by
    apply law.ext
    intro w
    simp only [law.cut, law.put]
    grind
  have nz (v : A.S) : A.ins v z ≠ s :=
    fun e => hz (e ▸ (law.put v z z).mpr (.inr rfl))
  have nt (v : A.S) : A.ins v t ≠ s :=
    fun e => ht (e ▸ (law.put v t t).mpr (.inr rfl))
  simp only [Cross, minor, pair, flip, ux, uy, uxy, nz, nt, ite_true, ite_false,
    Bool.xor_not, Bool.not_xor] at h h'
  exact exchange _ _ _ _ _ _ _ _ (forced _ _ _ h h')

theorem factor_of_flip (law : Laws A) (reg : Regular A) (gp : Grassmann A)
    (s : A.S) (lo : 0 < A.size s) (hi : A.size s < n)
    (fl : Grassmann (flip A s)) : Factor A s := by
  obtain ⟨x,hx⟩ := reg.inside _ lo
  obtain ⟨y,hy⟩ := reg.outside _ hi
  refine ⟨fun i => raw A s i y, fun j => raw A s x j ^^ raw A s x y, ?_⟩
  intro i j hi hj
  have e := rectangle law reg gp s fl i x j y hi hx hj hy
  have cancel (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
      a = (c ^^ (d ^^ b)) := by
    rw [← Bool.xor_assoc, ← h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  exact cancel _ _ _ _ e
#print axioms factor_of_flip
end LV
