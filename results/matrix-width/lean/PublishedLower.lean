import Answers
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace Challenge.Questions
open Width Width.Moments Matrix
variable {n : ℕ} {g : Poly ℂ}

/-- Špenko, On the image of a noncommutative polynomial, Remark 3.4,
the j = 2 clause over ℂ. The multilinearity discussion follows this clause. -/
structure LowerInputs : Prop where
  kbmr : PowerCentral.KBMR
  spenko34 : ∀ n, 2 ≤ n → ∀ g : Poly ℂ, PowerCentral.TwoCentral n g →
    ∀ x : Subst ℂ n, trace (ev x g ^ 3) = 0

private lemma scalar_eq (c : ℂ) :
    Matrix.of (scalar (n:=n) c) = c • (1 : M ℂ n) := by
  ext i j
  simp [Width.scalar, Width.diag, Matrix.one_apply]

private lemma sq_ev (x : Subst ℂ n) :
    ev x (.mul g g) = ev x g * ev x g := by
  unfold ev
  rw [eval, prod_eq_mul, Equiv.apply_symm_apply]

theorem trace_of_cube {A : MatrixN n} {c : ℂ} (sq : A * A = c • (1 : MatrixN n))
    (cube : trace (A ^ 3) = 0) : trace A = 0 := by
  by_cases h : c = 0
  · apply IsNilpotent.eq_zero
    apply Matrix.isNilpotent_trace_of_isNilpotent
    exact ⟨2,by rw [pow_two,sq,h,zero_smul]⟩
  · rw [pow_succ,pow_two,sq,Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul] at cube
    exact (mul_eq_zero.mp cube).resolve_left h

/-- The same polynomial g² + g works for both questions. -/
def augment (g : Poly ℂ) := Poly.add (.mul g g) g

private theorem augment_ev (x : Subst ℂ n) :
    ev x (augment g) = ev x (.mul g g) + ev x g := rfl

theorem augment_obstruction (hn : 8 ≤ n) (hg : PowerCentral.TwoCentral n g)
    (cube : ∀ x : Subst ℂ n, trace (ev x g ^ 3) = 0) :
    let f := (augment g).toFree
    ConstantFree f ∧ ¬ Identity n f ∧ ¬ Central n f ∧ ¬ CyclicIdentity n f ∧
    ∃ T : MatrixN n, trace T = 0 ∧ ¬ ∃ r, r ≤ 3 ∧ freeRepresent f T r := by
  obtain ⟨⟨sq,y,hy⟩,minimal⟩ := hg
  have s (x : Subst ℂ n) : ∃ c : ℂ, ev x (.mul g g) = c • (1 : MatrixN n) := sq x
  have z (x : Subst ℂ n) : trace (ev x g) = 0 := by
    obtain ⟨c,h⟩ := s x
    rw [sq_ev] at h
    exact trace_of_cube h (cube x)
  have b : ev (n:=n) 0 g = 0 := by
    obtain ⟨a,e⟩ := at_zero (n:=n) g
    have h := z 0
    rw [e,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at h
    rw [e,(mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr (by omega)),zero_smul]
  have nc : Noncentral n (augment g) := by
    by_contra h
    apply minimal
    constructor
    · intro x
      obtain ⟨c,u⟩ := s x
      have e : ∃ a, eval x (augment g) = scalar a :=
        by_contradiction fun H => h ⟨_,⟨x,rfl⟩,H⟩
      obtain ⟨a,v⟩ := e
      have w : ev x (augment g) = a • (1 : MatrixN n) :=
        (congrArg Matrix.of v).trans (scalar_eq a)
      rw [augment_ev,u] at w
      refine ⟨a-c,?_⟩
      rw [sub_smul,← w,add_comm,add_sub_cancel_right]
      rfl
    · refine ⟨y,fun he => hy ?_⟩
      change ev y (.mul g g) = 0
      rw [sq_ev,show ev y g = 0 from he,zero_mul]
  obtain ⟨i,c⟩ := not_central nc
  refine ⟨(constantFree_iff (n:=n) (by omega) _).mpr ?_,i,c,?_,?_⟩
  · rw [freeEval_toFree]
    change ev (n:=n) 0 (augment g) = 0
    rw [augment_ev,sq_ev,b,zero_mul,zero_add]
  · intro cy
    have t := cy.traceless (n:=n) (fun i => Matrix.of (y i))
    rw [freeEval_toFree] at t
    change trace (ev y (augment g)) = 0 at t
    obtain ⟨a,e⟩ := s y
    rw [augment_ev,e,trace_add,z,add_zero,trace_smul,trace_one,Fintype.card_fin,
      smul_eq_mul] at t
    apply hy
    change ev y (.mul g g) = 0
    rw [e,(mul_eq_zero.mp t).resolve_right (Nat.cast_ne_zero.mpr (by omega)),zero_smul]
  · have tz : ∀ A : Mat ℂ n, InImage g A → tr A = 0 := by
      rintro _ ⟨x,rfl⟩
      rw [tr,sum_eq_finset]
      exact z x
    have gs : ∀ A : Mat ℂ n, InImage g A → ∃ c, prod A A = scalar c := by
      rintro _ ⟨x,rfl⟩
      obtain ⟨a,e⟩ := s x
      exact ⟨a,Matrix.of.injective (e.trans (scalar_eq a).symm)⟩
    have form (x : Subst ℂ n) : ∃ (a : ℂ) (u : Subst ℂ n),
        Matrix.of (eval x (augment g)) = a • (1 : MatrixN n) + Matrix.of (eval u g) := by
      obtain ⟨a,e⟩ := s x
      exact ⟨a,x,(augment_ev x).trans (congrArg (· + ev x g) e)⟩
    obtain ⟨T,t,bad⟩ := shifted_obstruction hn tz gs form
    rw [tr,sum_eq_finset] at t
    exact ⟨Matrix.of T,t,no_three bad⟩

def BothFail (n : ℕ) (f : F) : Prop :=
  ConstantFree f ∧ ¬ Identity n f ∧ ¬ Central n f ∧ ¬ CyclicIdentity n f ∧
    ∃ T : MatrixN n, trace T = 0 ∧ ¬ ∃ r, r ≤ 3 ∧ freeRepresent f T r

theorem both_fail (I : LowerInputs) {q : ℕ} (hn : 8 ≤ n) (odd : Odd q)
    (size : n = 2*q ∨ n = 4*q) :
    ∃ (g : Poly ℂ) (d : ℕ), PowerCentral.Homogeneous g d ∧
      PowerCentral.TwoCentral n g ∧ BothFail n (augment g).toFree := by
  obtain ⟨g,d,hom,hg⟩ := I.kbmr q n odd size
  exact ⟨g,d,hom,hg,augment_obstruction hn hg (I.spenko34 n (by omega) g hg)⟩

theorem lower_ten (I : LowerInputs) (J : Inputs) :
    (∃ f, BothFail 10 f) ∧ ¬ freeBound 10 3 := by
  obtain ⟨g,_,_,_,bad⟩ := both_fail (n:=10) (q:=5) I (by decide) (by decide) (.inl rfl)
  refine ⟨⟨_,bad⟩,?_⟩
  obtain ⟨_,_,nc,cy,T,_,no⟩ := bad
  exact fun short => no (short _ T ⟨5,J.bs 10 (by decide) _ cy nc T⟩)

def Bound46 (h : ℕ) : Prop :=
  ∀ n, 2 ≤ n → ∀ f : F, ¬ CyclicIdentity n f → ¬ Central n f →
    ∀ T : MatrixN n, ∃ r, r ≤ h ∧ freeRepresent f T r

theorem optimal (I : LowerInputs) (J : Inputs)
    (gen : ∀ n, 2 ≤ n → Generic ℂ n)
    (orb : ∀ n, 2 ≤ n → Orbit ℂ n) :
    (∀ n, 2 ≤ n → freeBound n 4) ∧ freeExactWidth 10 4 ∧ Bound46 4 ∧ ¬ Bound46 3 := by
  obtain ⟨up,ten,b⟩ := answers ⟨I.kbmr,gen,orb⟩ J
  obtain ⟨f,_,_,nc,cy,T,_,bad⟩ := (lower_ten I J).1
  exact ⟨up,ten,b,fun h => bad (h 10 (by decide) f cy nc T)⟩

/-- info: 'Challenge.Questions.trace_of_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trace_of_cube
/-- info: 'Challenge.Questions.augment_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms augment_obstruction
/-- info: 'Challenge.Questions.both_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms both_fail
/-- info: 'Challenge.Questions.lower_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_ten
/-- info: 'Challenge.Questions.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms optimal
end Challenge.Questions
