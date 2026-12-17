import Forward
import Indeterminates
import GenericCenter
import Clear
import BinaryWitness

namespace Width.GenericModel
noncomputable section
variable {n : ℕ}

def pointHom (n : ℕ) : genericRing n →ₐ[ℂ] gm n :=
  ((points n).comp (genericRing n).val).codRestrict (gm n) (by
    rintro ⟨A,hA⟩
    obtain ⟨p,rfl⟩ := mem_gen hA
    exact ⟨p, fun x => points_gen x p⟩)

def pointEquiv (n : ℕ) : genericRing n ≃ₐ[ℂ] gm n := by
  apply AlgEquiv.ofBijective (pointHom n)
  constructor
  · exact fun _ _ h => Subtype.ext (points_injective n (congrArg Subtype.val h))
  · rintro ⟨u,p,hp⟩
    exact ⟨⟨_,gen_mem n p⟩,Subtype.ext (funext fun x => (points_gen x p).trans (hp x).symm)⟩

theorem center_iff_points (a : genericRing n) :
    a ∈ Set.center (genericRing n) ↔ pointEquiv n a ∈ Set.center (gm n) := by
  rw [Semigroup.mem_center_iff, Semigroup.mem_center_iff]
  constructor
  · intro h b
    obtain ⟨c,rfl⟩ := (pointEquiv n).surjective b
    rw [← map_mul, ← map_mul, h]
  · intro h b
    apply (pointEquiv n).injective
    rw [map_mul,map_mul,h]

theorem test_of_element {D : Type} [DivisionRing D] [Algebra ℂ D]
    (i : genericRing n →ₐ[ℂ] D) (inj : Function.Injective i)
    (den : ∀ x : D, ∃ a z : genericRing n, z ∈ Set.center (genericRing n) ∧
      z ≠ 0 ∧ i a = i z * x)
    (h : ∃ x : D, x ∉ Set.center D ∧ x ^ 2 ∈ Set.center D) : Challenge.test n := by
  obtain ⟨a,na,sq,nz⟩ := Division.exists_noncentral_sq_central i inj den h
  apply test_of_gm (pointEquiv n a) (na ∘ (center_iff_points a).mpr)
  · rw [← map_pow]
    exact (center_iff_points _).mp sq
  · rw [← map_pow]
    exact fun e => nz ((pointEquiv n).injective (e.trans (map_zero _).symm))

theorem test_of_all (A : AmitsurInputs) (hn : 2 ≤ n) (h : Division.AllQuadratic n) :
    Challenge.test n := by
  obtain ⟨K,D,_,_,_,_,_,_,_,_,dim,i,inj,den⟩ := A.amitsur n hn
  let _ : CharZero K := ⟨fun a b e => Nat.cast_injective (R := ℂ) ((algebraMap ℂ K).injective (by simpa only [map_natCast] using e))⟩
  exact test_of_element i inj den (Division.element_of_quadratic (h K D dim))

/-- A nonidentity cannot have identically zero square. -/
theorem square_nonzero (A : AmitsurInputs) (hn : 2 ≤ n) (p : Poly ℂ)
    (nc : Noncentral n p) : ∃ M : Mat ℂ n, InImage p M ∧ prod M M ≠ scalar 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,i,inj,_⟩ := A.amitsur n hn
  let a : genericRing n := ⟨_,gen_mem n p⟩
  have zero : Matrix.of (scalar (n:=n) (0 : R n)) = (0 : MatR n) := by
    apply Matrix.ext
    intro j k
    simp [scalar,Width.diag]
  by_contra! h
  have sq : a * a = 0 := by
    apply Subtype.ext
    change Matrix.of (gen n p) * Matrix.of (gen n p) = (0 : MatR n)
    rw [← gen_mul, (gen_eq_zero_iff (.mul p p)).mpr (fun x => h _ ⟨x,rfl⟩), zero]
  have ia : i a * i a = 0 := by rw [← map_mul,sq,map_zero]
  have az : a = 0 := inj (by rw [map_zero]; exact (mul_self_eq_zero.mp ia))
  have e : gen n p = scalar 0 := Matrix.of.injective ((congrArg Subtype.val az).trans zero.symm)
  obtain ⟨_,⟨x,rfl⟩,ns⟩ := nc
  exact ns ⟨0,(gen_eq_zero_iff _).mp e x⟩

theorem test_iff_power (A : AmitsurInputs) (hn : 2 ≤ n) :
    Challenge.test n ↔ ∃ p, PowerWitness n p := by
  rw [Challenge.test_iff]
  constructor
  · rintro ⟨p,h,s,_⟩
    exact ⟨p,h,s⟩
  · rintro ⟨p,h,s⟩
    exact ⟨p,h,s,square_nonzero A hn p h⟩
end
end Width.GenericModel

namespace Width.Division
open GenericModel

structure Inputs : Prop extends GSInputs, PrimaryInputs, AmitsurInputs

theorem iff_quadratic (G : GSInputs) (A : AmitsurInputs) {n : ℕ} (hn : 2 ≤ n) :
    (∃ p, PowerWitness n p) ↔ AllQuadratic n :=
  (test_iff_power A hn).symm.trans ⟨all_of_test G,test_of_all A hn⟩

theorem lift_power (I : Inputs) {a m : ℕ} (ha : 0 < a) (hm : Odd m)
    (h : ∃ p, PowerWitness (2^a) p) : ∃ p, PowerWitness (2^a*m) p := by
  have h2 : 2 ≤ 2^a := Nat.le_self_pow (by omega) 2
  have hm' : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
  exact (iff_quadratic I.toGSInputs I.toAmitsurInputs
    (le_trans h2 (Nat.le_mul_of_pos_right _ hm'))).mpr
      (primary_lift I.toPrimaryInputs ha hm
        ((iff_quadratic I.toGSInputs I.toAmitsurInputs h2).mp h))

/-- info: 'Width.Division.iff_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iff_quadratic
/-- info: 'Width.Division.lift_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_power
end Width.Division
