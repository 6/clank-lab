import Challenge

/-! # The lemmas of the paper

Each theorem below states one lemma as printed. A lemma takes as hypotheses only
the published theorems that its proof uses. -/

namespace Challenge
open scoped commutatorElement

/- `fitting` and the copy used in the proof files have the same definition. -/
set_option allowUnsafeReducibility true in
attribute [local reducible] fitting Lewis.fit

instance fittingNormal (X : Type) [Group X] : (fitting X).Normal := Lewis.fitNormal X
instance fittingNilpotent (X : Type) [Group X] [Finite X] : Group.IsNilpotent (fitting X) :=
  Lewis.fitNil X

theorem _root_.Lewis.map_mem_derived {H K : Type} [Group H] [Group K] (f : H →* K) {g : H}
    (hg : g ∈ derivedSeries H 2) : f.rangeRestrict g ∈ derivedSeries f.range 2 :=
  map_derivedSeries_le_derivedSeries f.rangeRestrict 2 (Subgroup.mem_map.mpr ⟨g,hg,rfl⟩)

/-! ## The module of characters -/

section Module
variable (X : Type) [Group X]

/-- The characters of `F(X)` that are trivial on `Φ(X)`. -/
def characters : Subgroup (fitting X →* ℂˣ) where
  carrier := {χ | ∀ a : fitting X, a.val ∈ frattini X → χ a = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun h k a ha => by rw [MonoidHom.mul_apply,h a ha,k a ha,one_mul]
  inv_mem' := fun h a ha => by rw [MonoidHom.inv_apply,h a ha,inv_one]

/-- The paper's module `M_X`, written additively. -/
abbrev M := Additive (characters X)

variable {X}

/-- The value of an element of `M_X` at an element of `F(X)`. -/
def value (m : M X) (a : fitting X) : ℂˣ := m.toMul.val a

theorem value_ext {m n : M X} (h : ∀ a, value m a = value n a) : m = n :=
  Additive.toMul.injective (Subtype.ext (MonoidHom.ext h))

theorem value_add (m n : M X) (a : fitting X) : value (m+n) a = value m a * value n a := rfl

/-- Conjugation of characters: `(g • χ)(a) = χ(g⁻¹ a g)`. -/
def conjugate (g : X) (m : M X) : M X :=
  .ofMul ⟨m.toMul.val.comp (MulAut.conjNormal g⁻¹).toMonoidHom,fun a ha =>
    m.toMul.property _ ((inferInstance : (frattini X).Normal).conj_mem a.val ha g⁻¹)⟩

theorem value_conjugate (g : X) (m : M X) (a : fitting X) :
    value (conjugate g m) a = value m (MulAut.conjNormal g⁻¹ a) := rfl

theorem conjugate_fitting {g : X} (hg : g ∈ fitting X) (m : M X) : conjugate g m = m := by
  apply value_ext
  intro a
  rw [value_conjugate]
  let y : fitting X := ⟨g,hg⟩
  have e : MulAut.conjNormal g⁻¹ a = y⁻¹ * a * y := Subtype.ext (by simp [y])
  rw [e]
  change m.toMul.val _ = m.toMul.val a
  rw [map_mul,map_mul,map_inv,mul_right_comm,inv_mul_cancel,one_mul]

/-- The action of `X` on `M_X` as a homomorphism. -/
def conjugation : X →* AddMonoid.End (M X) where
  toFun g := { toFun := conjugate g, map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_one' := by
    ext1 m; apply value_ext; intro a
    exact congrArg m.toMul.val (by simp)
  map_mul' g h := by
    ext1 m; apply value_ext; intro a
    change m.toMul.val _ = m.toMul.val _
    rw [mul_inv_rev,map_mul]; rfl

/-- The action of `X/F(X)` on `M_X`. -/
instance : DistribMulAction (X ⧸ fitting X) (M X) :=
  DistribMulAction.compHom _ (QuotientGroup.lift (fitting X) (conjugation (X := X))
    (fun g hg => by ext1 m; exact conjugate_fitting hg m))

theorem mk_smul (g : X) (m : M X) : (g : X ⧸ fitting X) • m = conjugate g m := rfl

/-- The action as a homomorphism to the linear automorphisms used in the proof. -/
abbrev action (X : Type) [Group X] : X ⧸ fitting X →* Lewis.AutA (M X) :=
  DistribMulAction.toModuleAut ℤ (M X)

theorem stab_eq (m : M X) :
    Lewis.stab (action X) m = MulAction.stabilizer (X ⧸ fitting X) m := rfl

variable {M₀ : Type} [AddCommGroup M₀] (s : Lewis.FitSection X M₀)

/-- The characters of a quotient isomorphic to `F(X)/Φ(X)` are those of `M_X`. -/
noncomputable def identify : Lewis.StarAdd M₀ ≃+ M X := by
  let f : Lewis.StarAdd M₀ →+ M X := {
    toFun := fun x => .ofMul ⟨s.linear x,fun a ha => by
      change x.toMul (s.π a) = 1
      rw [(s.phi a).mpr ha,map_one]⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  refine AddEquiv.ofBijective f ⟨fun x y h => ?_,fun m => ?_⟩
  · apply Additive.toMul.injective
    apply MonoidHom.ext
    intro u
    obtain ⟨a,rfl⟩ := s.onto u
    exact congrArg (fun m : M X => value m a) h
  · have k : s.π.ker ≤ m.toMul.val.ker := fun a ha => m.toMul.property a ((s.phi a).mp ha)
    refine ⟨.ofMul (s.π.liftOfSurjective s.onto ⟨m.toMul.val,k⟩),value_ext fun a => ?_⟩
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv s.onto)
      ⟨m.toMul.val,k⟩ a

theorem identify_smul (g : X ⧸ fitting X) (x : Lewis.StarAdd M₀) :
    identify s (Lewis.transpose s.ρ g x) = g • identify s x := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (fitting X) g
  apply value_ext
  intro a
  change x.toMul (.ofAdd (s.ρ (Lewis.proj X g)⁻¹ (s.π a).toAdd)) =
    x.toMul (s.π (MulAut.conjNormal g⁻¹ a))
  rw [← map_inv (Lewis.proj X),← s.equiv]; rfl

theorem stab_identify (x : Lewis.StarAdd M₀) :
    Lewis.stab (action X) (identify s x) = Lewis.stab (Lewis.transpose s.ρ) x := by
  ext g
  change g • identify s x = _ ↔ Lewis.transpose s.ρ g x = x
  rw [← identify_smul,(identify s).injective.eq_iff]

variable [Finite X] [Group.IsSolvable X]

theorem moduleData_exists (X : Type) [Group X] [Finite X] [Group.IsSolvable X] :
    Finite (M X) ∧ ∃ d : Lewis.ModuleData X (M X), d.ρ = action X := by
  obtain ⟨M₀,_,_,⟨s⟩⟩ := Lewis.makeSection X
  have f : Finite (Lewis.StarAdd M₀) := Finite.of_injective _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative M₀) ℂ).some.injective
  let E := identify s
  have eq (g) (x) : E (s.data.ρ g x) = action X g (E x) := identify_smul s g x
  refine ⟨Finite.of_equiv _ E.toEquiv,⟨{
    ρ := action X
    faith := ?_
    size := (Nat.card_congr E.toEquiv).symm ▸ s.data.size
    complement := ?_
    deg := ?_
    orbit := ?_ },rfl⟩⟩
  · rw [← s.data.faith]
    ext g
    constructor
    · intro h
      exact LinearEquiv.ext fun x => E.injective ((eq g x).trans (DFunLike.congr_fun h (E x)))
    · intro h
      refine LinearEquiv.ext fun m => ?_
      obtain ⟨x,rfl⟩ := E.surjective m
      rw [← eq,show s.data.ρ g = 1 from h]; rfl
  · intro B st
    obtain ⟨A,sa,dis,full⟩ := s.data.complement (B.comap E.toAddMonoidHom) (fun g x hx => by
      change E _ ∈ B
      rw [eq]; exact st g _ hx)
    refine ⟨A.map E.toAddMonoidHom,?_,?_,?_⟩
    · rintro g _ ⟨x,hx,rfl⟩
      exact ⟨_,sa g x hx,eq g x⟩
    · rw [AddSubgroup.disjoint_def] at dis ⊢
      rintro _ ⟨x,hx,rfl⟩ hb
      rw [dis hx hb]; exact map_zero _
    · apply eq_top_iff.mpr
      intro m _
      obtain ⟨x,rfl⟩ := E.surjective m
      obtain ⟨a,ha,b,hb,eq'⟩ := AddSubgroup.mem_sup.mp
        (show x ∈ A ⊔ B.comap E.toAddMonoidHom by rw [full]; trivial)
      exact AddSubgroup.mem_sup.mpr ⟨E a,⟨a,ha,rfl⟩,E b,hb,by rw [← map_add,eq']⟩
  all_goals
    intro x
    obtain ⟨x,rfl⟩ := E.surjective x
    rw [show Lewis.stab (action X) (E x) = _ from stab_identify s x]
  · exact s.data.deg x
  · exact s.data.orbit x

instance : Finite (M X) := (moduleData_exists X).1

/-- `M_X` with the facts proved about it: it is faithful and completely reducible, and
its stabilizers give degrees of `X`. -/
noncomputable def data (X : Type) [Group X] [Finite X] [Group.IsSolvable X] :
    Lewis.ModuleData X (M X) := (moduleData_exists X).2.choose

theorem data_ρ : (data X).ρ = action X := (moduleData_exists X).2.choose_spec

noncomputable def realized : Lewis.Realized (data X) where
  ev := {
    toFun a := {
      toFun x := value x.toAdd a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    map_one' := MonoidHom.ext fun x => map_one x.toAdd.toMul.val
    map_mul' := fun a b => MonoidHom.ext fun x => map_mul x.toAdd.toMul.val a b }
  separates := fun _ h => value_ext h
  conj := by
    intro g a x
    rw [data_ρ]
    change value x _ = value x (MulAut.conjNormal (g⁻¹)⁻¹ a)
    rw [inv_inv]

end Module

/-! ## Nonadjacent vertices -/

/-- Distinct vertices of the degree graph that are not joined. -/
def Nonadjacent (G : Type) [Group G] (p q : ℕ) : Prop :=
  p ∈ degreePrimes G ∧ q ∈ degreePrimes G ∧ p ≠ q ∧ ¬ DividesDegree G (p * q)

theorem nonadjacent_iff {G : Type} [Group G] {p q : ℕ} :
    Nonadjacent G p q ↔ Lewis.miss G p q := by
  unfold Nonadjacent Lewis.miss
  rw [mem_iff,mem_iff,dividesDegree_iff]; rfl

/-! ## Lemma 3.1 -/

section
variable (X : Type) [Group X] [Finite X] [Group.IsSolvable X]
  (ito : ∀ (X : Type) [Group X] [Finite X] [Group.IsSolvable X] (p : ℕ), p.Prime →
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ X V), ρ.IsIrreducible → ¬ p ∣ Module.finrank ℂ V) →
    ∃ P : Sylow p X, (P : Subgroup X).Normal ∧ IsMulCommutative P)
include ito

/-- Lemma 3.1. Let `a` and `b` be nonadjacent and `m ∈ M_X`. If `a` divides `|Y : Y_m|`,
where `Y = X/F(X)`, then `Y_m` contains a Sylow `b`-subgroup of `Y` as a normal abelian
subgroup. -/
theorem stabilizer_sylow {a b : ℕ} (h : Nonadjacent X a b) (m : M X)
    (d : a ∣ (MulAction.stabilizer (X ⧸ fitting X) m).index) :
    ∃ S : Sylow b (X ⧸ fitting X),
      (S : Subgroup (X ⧸ fitting X)) ≤ MulAction.stabilizer (X ⧸ fitting X) m ∧
      ((S : Subgroup (X ⧸ fitting X)).subgroupOf
        (MulAction.stabilizer (X ⧸ fitting X) m)).Normal ∧ IsMulCommutative S := by
  have : Lewis.HasIto := ⟨ito⟩
  have i : Lewis.Inertia X a (Lewis.stab (action X) m) := by
    have dg := (data X).deg m
    have ob := (data X).orbit m
    rw [data_ρ] at dg ob
    exact ⟨1,by rw [mul_one]; exact d,by rw [mul_one]; exact ob,by rw [mul_one]; exact dg⟩
  obtain ⟨S,sub,norm,ab⟩ := Lewis.Good.of_inertia (nonadjacent_iff.mp h) i
  exact ⟨S,sub,Subgroup.normal_subgroupOf_of_le_normalizer norm,
    isMulCommutative_iff.mpr fun x y => Subtype.ext (ab _ x.property _ y.property)⟩

end
/-! ## Lemma 3.2 -/

/-- `O_p(Y)`, generated by the normal `p`-subgroups. -/
def core (p : ℕ) (Y : Type) [Group Y] : Subgroup Y :=
  sSup {N : Subgroup Y | N.Normal ∧ IsPGroup p N}

instance (p : ℕ) (Y : Type) [Group Y] : (core p Y).Normal :=
  Subgroup.sSup_normal _ fun _ h => h.1

theorem core_le {p : ℕ} {Y : Type} [Group Y] (S : Sylow p Y) : core p Y ≤ S :=
  sSup_le fun _ h => have := h.1; h.2.le_sylow_of_normal S

theorem core_isPGroup (p : ℕ) (Y : Type) [Group Y] : IsPGroup p (core p Y) :=
  (Classical.arbitrary (Sylow p Y)).isPGroup'.to_le (core_le _)

section Parts
variable {Y N : Type} [Group Y] [AddCommGroup N] [DistribMulAction Y N] (V : Subgroup Y)

/-- The commutator `[N,V]`, generated by the elements `v • m - m`. -/
def movedPart : AddSubgroup N := AddSubgroup.closure {x | ∃ v ∈ V, ∃ m : N, x = v • m - m}

/-- The elements fixed by `V`. -/
def fixedPart : AddSubgroup N where
  carrier := {m | ∀ v ∈ V, v • m = m}
  zero_mem' := fun _ _ => smul_zero _
  add_mem' := fun h k v hv => by rw [smul_add,h v hv,k v hv]
  neg_mem' := fun h v hv => by rw [smul_neg,h v hv]

variable [V.Normal]

theorem smul_movedPart (g : Y) {x : N} (hx : x ∈ movedPart V) : g • x ∈ movedPart V := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨v,hv,m,rfl⟩ := h
    refine AddSubgroup.subset_closure
      ⟨g*v*g⁻¹,(inferInstance : V.Normal).conj_mem v hv g,g • m,?_⟩
    rw [smul_sub,← mul_smul,← mul_smul,inv_mul_cancel_right]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ h k => rw [smul_add]; exact add_mem h k
  | neg x _ h => rw [smul_neg]; exact neg_mem h

theorem smul_fixedPart (g : Y) {x : N} (hx : x ∈ fixedPart V) : g • x ∈ fixedPart V := by
  intro v hv
  have h := hx _ ((inferInstance : V.Normal).conj_mem v hv g⁻¹)
  rw [inv_inv,mul_smul,mul_smul,inv_smul_eq_iff] at h
  exact h

/-- `Y` acts on `[N,V]` when `V` is normal. -/
instance : DistribMulAction Y (movedPart V : AddSubgroup N) where
  smul g x := ⟨g • x.val,smul_movedPart V g x.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)

end Parts

/-- Case (i) of Lemma 3.2. The action on `A` is semilinear over a field, its scalars act
irreducibly, `b` does not divide their number, and `Y''` centralizes `A`, `V` and `S`. -/
structure CaseOne (Y A : Type) [Group Y] [AddCommGroup A] [DistribMulAction Y A]
    (V S : Subgroup Y) (b : ℕ) : Prop where
  semilinear : ∃ (K : Type) (_ : Field K) (e : A ≃+ K),
    (∀ g : Y, ∃ (c : K) (σ : K ≃+* K), c ≠ 0 ∧ ∀ x : A, e (g • x) = c * σ (e x)) ∧
    (∀ B : AddSubgroup A, (∀ g : Y, (∃ c : K, ∀ x : A, e (g • x) = c * e x) →
      ∀ x ∈ B, g • x ∈ B) → B = ⊥ ∨ B = ⊤) ∧
    ¬ b ∣ {j | j ∈ (MulAction.toPermHom Y A).range ∧
      ∃ c : K, ∀ x : A, e (j x) = c * e x}.ncard
  trivial_on : ∀ g ∈ derivedSeries Y 2, ∀ x : A, g • x = x
  centralizes_V : derivedSeries Y 2 ≤ Subgroup.centralizer V
  centralizes_S : derivedSeries Y 2 ≤ Subgroup.centralizer S

/-- Case (ii) of Lemma 3.2. -/
structure CaseTwo (Y A : Type) [Group Y] (V S : Subgroup Y) (a b : ℕ) : Prop where
  a_eq : a = 2
  b_eq : b = 3
  card : Nat.card A = 9
  isPGroup : IsPGroup 2 (⁅derivedSeries Y 2,S⁆ : Subgroup Y)
  le_fitting : (⁅derivedSeries Y 2,S⁆ : Subgroup Y) ≤ fitting Y
  odd : ∀ g ∈ derivedSeries Y 2, Odd (orderOf g) → g ∈ Subgroup.centralizer V

/-- The conclusions of Lemma 3.2 for `Y` acting on `N`, with `A = [N,V]` and `B` the
elements of `N` fixed by `V`. -/
structure Restricted (Y N : Type) [Group Y] [AddCommGroup N] [DistribMulAction Y N]
    (V : Subgroup Y) [V.Normal] (a b : ℕ) (S : Sylow b Y) : Prop where
  isCompl : IsCompl (movedPart V : AddSubgroup N) (fixedPart V)
  trivial_on_B : ∀ g ∈ S, ∀ w ∈ (fixedPart V : AddSubgroup N), g • w = w
  faithful_on_A : ∀ g ∈ S, (∀ x ∈ (movedPart V : AddSubgroup N), g • x = x) → g = 1
  stabilizer : ∀ x ∈ (movedPart V : AddSubgroup N), x ≠ 0 →
    ∃ T : Sylow b Y, (T : Subgroup Y) ≤ MulAction.stabilizer Y x ∧
      ((T : Subgroup Y).subgroupOf (MulAction.stabilizer Y x)).Normal ∧
      ∀ g ∈ T, ∀ w ∈ (fixedPart V : AddSubgroup N), g • w = w
  not_dvd : ¬ b ∣ Nat.card (derivedSeries Y 2)
  core_eq_bot : core b Y = ⊥
  cases : CaseOne Y (movedPart V : AddSubgroup N) V S b ∨
    CaseTwo Y (movedPart V : AddSubgroup N) V S a b

section
variable (X : Type) [Group X] [Finite X] [Group.IsSolvable X]

theorem fixedPart_eq (V : Subgroup (X ⧸ fitting X)) :
    (fixedPart V : AddSubgroup (M X)) = Lewis.fixedBy (data X).ρ V := by
  rw [data_ρ]; rfl

theorem movedPart_stable (V : Subgroup (X ⧸ fitting X)) [V.Normal] :
    Lewis.Stable (data X).ρ (movedPart V) := by
  rw [data_ρ]; exact fun g _ hx => smul_movedPart V g hx

theorem parts_isCompl (V : Subgroup (X ⧸ fitting X)) [V.Normal] :
    IsCompl (movedPart V : AddSubgroup (M X)) (fixedPart V) := by
  have act (g) (x : M X) : (data X).ρ g x = g • x := by rw [data_ρ]; rfl
  obtain ⟨A,_,disA,fullA⟩ := (data X).complement _ (Lewis.fixedStable (data X).ρ V)
  rw [← fixedPart_eq] at disA fullA
  have st : Lewis.Stable (data X).ρ A := by assumption
  have sub : movedPart V ≤ A := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨v,hv,m,rfl⟩
    obtain ⟨x,hx,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp (show m ∈ A ⊔ fixedPart V by rw [fullA]; trivial)
    rw [smul_add,hw v hv,add_sub_add_right_eq_sub]
    exact A.sub_mem (act v x ▸ st v x hx) hx
  obtain ⟨C,sc,disC,fullC⟩ := (data X).complement _ (movedPart_stable X V)
  have fix : C ≤ fixedPart V := by
    intro c hc v hv
    exact sub_eq_zero.mp (AddSubgroup.disjoint_def.mp disC (C.sub_mem (act v c ▸ sc v c hc) hc)
      (AddSubgroup.subset_closure ⟨v,hv,c,rfl⟩))
  exact IsCompl.of_eq (disA.mono_left sub).eq_bot
    (top_le_iff.mp (by rw [← fullC,sup_comm C]; exact sup_le_sup_left fix _))

variable
  (ito : ∀ (X : Type) [Group X] [Finite X] [Group.IsSolvable X] (p : ℕ), p.Prime →
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ X V), ρ.IsIrreducible → ¬ p ∣ Module.finrank ℂ V) →
    ∃ P : Sylow p X, (P : Subgroup X).Normal ∧ IsMulCommutative P)
  (cdps36 : ∀ (X A : Type) [Group X] [Finite X] [Group.IsSolvable X] [AddCommGroup A] [Finite A]
      [DistribMulAction X A] (s : ℕ), s.Prime → s ∣ Nat.card (MulAction.toPermHom X A).range →
    (∀ x : A, x ≠ 0 → ∃ S : Sylow s X, (S : Subgroup X) ≤ MulAction.stabilizer X x ∧
      ((S : Subgroup X).subgroupOf (MulAction.stabilizer X x)).Normal) →
    (∃ p : ℕ, p.Prime ∧ ∀ x : A, p • x = 0) ∧
    ((s = 3 ∧ Nat.card A = 9) ∨ ∃ (K : Type) (_ : Field K) (e : A ≃+ K),
      (∀ g : X, ∃ (c : K) (σ : K ≃+* K), c ≠ 0 ∧ ∀ x : A, e (g • x) = c * σ (e x)) ∧
      (∀ B : AddSubgroup A, (∀ g : X, (∃ c : K, ∀ x : A, e (g • x) = c * e x) →
        ∀ x ∈ B, g • x ∈ B) → B = ⊥ ∨ B = ⊤) ∧
      ¬ s ∣ {j | j ∈ (MulAction.toPermHom X A).range ∧
        ∃ c : K, ∀ x : A, e (j x) = c * e x}.ncard))
include ito cdps36

/-- Lemma 3.2. Let `Y = X/F(X)`, let `a` and `b` be nonadjacent primes dividing `|Y|`, let
`V = O_a(Y)` be nontrivial, and let `S` be a Sylow `b`-subgroup of `Y`. -/
theorem restricted {a b : ℕ} (h : Nonadjacent X a b) (hb : b ∣ Nat.card (X ⧸ fitting X))
    (hV : core a (X ⧸ fitting X) ≠ ⊥) (S : Sylow b (X ⧸ fitting X)) :
    Restricted (X ⧸ fitting X) (M X) (core a (X ⧸ fitting X)) a b S := by
  have : Lewis.HasIto := ⟨ito⟩
  have : Lewis.HasCDPS36 := ⟨cdps36⟩
  have miss := nonadjacent_iff.mp h
  have : Fact b.Prime := ⟨miss.2.1.1⟩
  have pa : a.Prime := miss.1.1
  let Y := X ⧸ fitting X
  let V := core a Y
  have pV : IsPGroup a V := core_isPGroup a Y
  have act (g : Y) (x : M X) : (data X).ρ g x = g • x := by rw [data_ρ]; rfl
  have compl := parts_isCompl X V
  have full := compl.sup_eq_top
  have dis := compl.disjoint
  rw [fixedPart_eq] at full dis
  let d := (data X).cut (movedPart_stable X V) dis full
  have : Nontrivial (movedPart V : AddSubgroup (M X)) := (data X).nonzero hV full
  have comb := d.combined miss pV
  have inB {w : M X} (hw : w ∈ (fixedPart V : AddSubgroup (M X))) :
      w ∈ Lewis.fixedBy (data X).ρ V := fixedPart_eq X V ▸ hw
  have kerA (g : Y) : g ∈ d.ρ.ker ↔ ∀ x ∈ (movedPart V : AddSubgroup (M X)), g • x = x := by
    constructor
    · intro e x hx
      rw [← act]
      exact congrArg Subtype.val (DFunLike.congr_fun (show d.ρ g = 1 from e) ⟨x,hx⟩)
    · exact fun e => LinearEquiv.ext fun x => Subtype.ext ((act g x.val).trans (e _ x.property))
  have kerB {g : Y} (e : g ∈ d.τ.ker) {w : M X} (hw : w ∈ (fixedPart V : AddSubgroup (M X))) :
      g • w = w := by
    rw [← act]
    exact congrArg Subtype.val (DFunLike.congr_fun (show d.τ g = 1 from e) ⟨w,inB hw⟩)
  have one {g : Y} (e : g ∈ d.ρ.ker) (f : g ∈ d.τ.ker) : g = 1 := by
    have m : g ∈ d.ρ.ker ⊓ d.τ.ker := ⟨e,f⟩
    rwa [d.faith,Subgroup.mem_bot] at m
  have SB : (S : Subgroup Y) ≤ d.τ.ker := comb.trivial S
  have stabs (x : M X) (hx : x ∈ (movedPart V : AddSubgroup (M X))) (nx : x ≠ 0) :
      ∃ T : Sylow b Y, (T : Subgroup Y) ≤ MulAction.stabilizer Y x ∧
        MulAction.stabilizer Y x ≤ Subgroup.normalizer (T : Set Y) := by
    obtain ⟨T,fix,norm⟩ := comb ⟨x,hx⟩ (fun e => nx (congrArg Subtype.val e)) 0
    refine ⟨T,fun g hg => ?_,fun g hg => norm g (Subtype.ext ((act g x).trans hg)) (map_zero _)⟩
    exact (act g x).symm.trans (congrArg Subtype.val (fix g hg).1)
  have pull {N : Subgroup Y} [N.Normal] {T : Subgroup Y} (hN : N ≤ d.ρ.ker) (hT : T ≤ d.τ.ker) :
      N ≤ Subgroup.centralizer T := by
    rw [Subgroup.le_centralizer_iff]
    intro t ht
    rw [Subgroup.mem_centralizer_iff_commutator_eq_one]
    intro n hn
    exact one (Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator (hN hn) trivial))
      (Subgroup.commutator_le_right ⊤ _ (Subgroup.commutator_mem_commutator trivial (hT ht)))
  refine ⟨compl,fun g hg w hw => kerB (SB hg) hw,fun g hg e => one ((kerA g).mpr e) (SB hg),
    fun x hx nx => ?_,fun e => (Lewis.restrictionI d miss pV hb).2 ⟨miss.2.1.1,e⟩,?_,?_⟩
  · obtain ⟨T,sub,norm⟩ := stabs x hx nx
    exact ⟨T,sub,Subgroup.normal_subgroupOf_of_le_normalizer norm,
      fun g hg w hw => kerB (comb.trivial T hg) hw⟩
  · refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (one ((kerA g).mpr fun x hx => ?_)
      (SB (core_le S hg)))
    by_cases nx : x = 0
    · rw [nx,smul_zero]
    · obtain ⟨T,sub,_⟩ := stabs x hx nx
      exact sub (core_le T hg)
  by_cases nine : b = 3 ∧ Nat.card (movedPart V : AddSubgroup (M X)) = 9
  · right
    obtain ⟨b3,c9⟩ := nine
    have two : IsPGroup 2 (Lewis.cut d.τ) := by
      rcases Lewis.cutCases miss.2.1.1 hb d.faith comb with ⟨_,_,p⟩|⟨e,_⟩
      · exact p
      · rw [e]; exact IsPGroup.of_bot
    have sub : ⁅derivedSeries Y 2,(S : Subgroup Y)⁆ ≤ Lewis.cut d.τ :=
      le_inf (Subgroup.commutator_le_left _ _)
        ((Subgroup.commutator_mono le_rfl SB).trans (Subgroup.commutator_le_right _ _))
    refine ⟨d.nine pa pV c9,b3,c9,two.to_le sub,
      sub.trans (le_sSup ⟨inferInstance,two.isNilpotent⟩),fun g hg od => ?_⟩
    have ex : ∀ x : (movedPart V : AddSubgroup (M X)), 3 • x = 0 := by
      obtain ⟨q,qp,ex,_⟩ := Lewis.classify miss.2.1.1 (comb.div d.faith hb) comb.points
      have dv : q ∣ 3 ^ 2 := by
        obtain ⟨x,hx⟩ := exists_ne (0 : (movedPart V : AddSubgroup (M X)))
        rw [← addOrderOf_eq_prime (ex x) hx (hp := ⟨qp⟩),show 3^2 = 9 from rfl,← c9]
        exact addOrderOf_dvd_natCard x
      rwa [(Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp (qp.dvd_of_dvd_pow dv)] at ex
    have im := Lewis.map_mem_derived d.ρ hg
    obtain ⟨n,hn⟩ := Lewis.exceptional c9 ex d.ρ.range ⟨_,im⟩
    have gA : g ∈ d.ρ.ker := by
      have u : d.ρ.rangeRestrict g ^ (2^n) = 1 := congrArg Subtype.val hn
      have c : (orderOf (d.ρ.rangeRestrict g)).Coprime (2^n) :=
        (od.coprime_two_right.pow_right n).of_dvd_left (orderOf_map_dvd _ g)
      exact congrArg Subtype.val (orderOf_eq_one_iff.mp (c.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one u)))
    rw [Subgroup.mem_centralizer_iff_commutator_eq_one]
    intro v hv
    exact one (Subgroup.commutator_le_right ⊤ _ (Subgroup.commutator_mem_commutator trivial gA))
      (Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator (d.fixed hv) trivial))
  · left
    have perm : Nat.card (MulAction.toPermHom Y (movedPart V : AddSubgroup (M X))).range =
        Nat.card d.ρ.range := by
      rw [← Subgroup.index_ker,← Subgroup.index_ker]
      congr 1
      ext g
      rw [kerA]
      exact ⟨fun e x hx => congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.mp e) ⟨x,hx⟩),
        fun e => MonoidHom.mem_ker.mpr (Equiv.ext fun x => Subtype.ext (e x.val x.property))⟩
    have sem := (cdps36 Y (movedPart V : AddSubgroup (M X)) b miss.2.1.1
      (perm ▸ comb.div d.faith hb) (fun x nx => by
        obtain ⟨T,sub,norm⟩ := stabs x.val x.property (fun e => nx (Subtype.ext e))
        exact ⟨T,fun g hg => Subtype.ext (sub hg),Subgroup.normal_subgroupOf_of_le_normalizer
          fun g hg => norm (congrArg Subtype.val hg)⟩)).2.resolve_left nine
    have mab : derivedSeries d.ρ.range 2 = ⊥ := by
      obtain ⟨q,_,_,⟨_,e,f⟩|⟨L,_,_,_,⟨sm⟩⟩⟩ :=
        Lewis.classify miss.2.1.1 (comb.div d.faith hb) comb.points
      · exact (nine ⟨e,f⟩).elim
      · exact sm.metabelian
    have DA : derivedSeries Y 2 ≤ d.ρ.ker := fun g hg => by
      have im := Lewis.map_mem_derived d.ρ hg
      rw [mab,Subgroup.mem_bot] at im
      exact congrArg Subtype.val im
    exact ⟨sem,fun g hg x => Subtype.ext ((kerA g).mp (DA hg) _ x.property),
      pull DA d.fixed,pull DA SB⟩

end
/-! ## Lemma 3.3 -/

/-- The quotient `X/F(X)`. In the paper `H = G/F(G)`, `K = H/F(H)` and `L = K/F(K)`. The
theorems for the printed lemmas from 4.1 on take `H` and `K` as groups with these equations as
conditions. The theorems whose names end in `At` are the same statements for `Up G` and
`Up (Up G)`. -/
abbrev Up (X : Type) [Group X] := X ⧸ fitting X

section
variable (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
variable (ito : ∀ (X : Type) [Group X] [Finite X] [Group.IsSolvable X] (p : ℕ), p.Prime →
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ X V), ρ.IsIrreducible → ¬ p ∣ Module.finrank ℂ V) →
    ∃ P : Sylow p X, (P : Subgroup X).Normal ∧ IsMulCommutative P)
variable (cdps36 : ∀ (X A : Type) [Group X] [Finite X] [Group.IsSolvable X] [AddCommGroup A] [Finite A]
      [DistribMulAction X A] (s : ℕ), s.Prime → s ∣ Nat.card (MulAction.toPermHom X A).range →
    (∀ x : A, x ≠ 0 → ∃ S : Sylow s X, (S : Subgroup X) ≤ MulAction.stabilizer X x ∧
      ((S : Subgroup X).subgroupOf (MulAction.stabilizer X x)).Normal) →
    (∃ p : ℕ, p.Prime ∧ ∀ x : A, p • x = 0) ∧
    ((s = 3 ∧ Nat.card A = 9) ∨ ∃ (K : Type) (_ : Field K) (e : A ≃+ K),
      (∀ g : X, ∃ (c : K) (σ : K ≃+* K), c ≠ 0 ∧ ∀ x : A, e (g • x) = c * σ (e x)) ∧
      (∀ B : AddSubgroup A, (∀ g : X, (∃ c : K, ∀ x : A, e (g • x) = c * e x) →
        ∀ x ∈ B, g • x ∈ B) → B = ⊥ ∨ B = ⊤) ∧
      ¬ s ∣ {j | j ∈ (MulAction.toPermHom X A).range ∧
        ∃ c : K, ∀ x : A, e (j x) = c * e x}.ncard))
include ito cdps36

/-- Lemma 3.3. Let `H = G/F(G)` and `K = H/F(H)`, and let `p`, not dividing `|H|`, and `b`,
dividing `|H|`, be nonadjacent. Then the Sylow `b`-subgroups of `H` are abelian, `b` does not
divide `|K''|`, and `K''` centralizes every Sylow `b`-subgroup of `K`. -/
theorem outside_quotient {p b : ℕ} (h : Nonadjacent G p b) (hp : ¬ p ∣ Nat.card (Up G))
    (_hb : b ∣ Nat.card (Up G)) :
    (∀ S : Sylow b (Up G), IsMulCommutative S) ∧
    ¬ b ∣ Nat.card (derivedSeries (Up (Up G)) 2) ∧
    ∀ S : Sylow b (Up (Up G)), derivedSeries (Up (Up G)) 2 ≤ Subgroup.centralizer S := by
  have : Lewis.HasIto := ⟨ito⟩
  have : Lewis.HasCDPS36 := ⟨cdps36⟩
  have miss := nonadjacent_iff.mp h
  obtain ⟨D,A,_,_,_,⟨d⟩⟩ := Lewis.centralSupply G p miss.1 (fun e => hp e.2)
  obtain ⟨deep,ab⟩ := Lewis.restrictionII d miss
  refine ⟨fun S => isMulCommutative_iff.mpr fun x y => Subtype.ext (ab S _ x.property _ y.property),
    fun e => deep (.inl ⟨miss.2.1.1,e⟩),fun S x hx => ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  by_contra ne
  obtain ⟨n,hn⟩ := S.isPGroup' ⟨g,hg⟩
  exact deep (.inr ⟨g,⟨n,congrArg Subtype.val hn⟩,x,hx,ne⟩)

/-! ## Lemma 4.1 -/

theorem nonneighborAt {v : ℕ}
    (hv : v ∣ Nat.card (derivedSeries (Up (Up G)) 2) ∨
      ∃ S : Sylow v (Up (Up G)), ¬ derivedSeries (Up (Up G)) 2 ≤ Subgroup.centralizer S)
    {w : ℕ} (h : Nonadjacent G v w) :
    w ∣ Nat.card (Up G) ∧ ¬ w ∣ Nat.card (fitting (Up G)) ∧ w ∣ Nat.card (Up (Up G)) := by
  have : Lewis.HasIto := ⟨ito⟩
  have : Lewis.HasCDPS36 := ⟨cdps36⟩
  have miss := nonadjacent_iff.mp h
  have deep : Lewis.deep G v := by
    rcases hv with d|⟨S,ns⟩
    · exact .inl ⟨miss.1.1,d⟩
    right
    rw [SetLike.not_le_iff_exists] at ns
    obtain ⟨x,hx,nx⟩ := ns
    rw [Subgroup.mem_centralizer_iff] at nx
    push Not at nx
    obtain ⟨g,hg,ne⟩ := nx
    obtain ⟨n,hn⟩ := S.isPGroup' ⟨g,hg⟩
    exact ⟨g,⟨n,congrArg Subtype.val hn⟩,x,hx,ne⟩
  have m := Lewis.low (Lewis.splitSupply G) (Lewis.centralSupply G) v w deep miss
  exact ⟨(Lewis.upDiv m.1).2,fun e => m.2 ⟨miss.2.1.1,e⟩,m.1.2⟩

/-- The form of Lemma 4.1 for one nonneighbor `w` of `v`: it divides `|H|` and `|K|` but not
`|F(H)|`. The lemma as printed is `neighbors`. -/
theorem nonneighbor {H K : GrpCat} (hH : H = GrpCat.of (G ⧸ fitting G))
    (hK : K = GrpCat.of (H ⧸ fitting H)) {v : ℕ}
    (hv : v ∣ Nat.card (derivedSeries K 2) ∨
      ∃ S : Sylow v K, ¬ derivedSeries K 2 ≤ Subgroup.centralizer S)
    {w : ℕ} (h : Nonadjacent G v w) :
    w ∣ Nat.card H ∧ ¬ w ∣ Nat.card (fitting H) ∧ w ∣ Nat.card K := by
  subst hH hK
  exact nonneighborAt G ito cdps36 hv h

/-- Lemma 4.1. Let `H = G/F(G)`, `K = H/F(H)` and `v ∈ π(K)`. Suppose that `v` divides `|K''|`
or that a Sylow `v`-subgroup of `K` does not centralize `K''`. Then `v` is adjacent to every
vertex `w ≠ v` outside `π(H) \ π(F(H))`. Hence every nonneighbor of `v` lies in
`π(H) \ π(F(H))`, and so in `π(K)`. -/
theorem neighbors {H K : GrpCat} (hH : H = GrpCat.of (G ⧸ fitting G))
    (hK : K = GrpCat.of (H ⧸ fitting H)) {v : ℕ} (hvK : v ∈ (Nat.card K).primeFactors)
    (hv : v ∣ Nat.card (derivedSeries K 2) ∨
      ∃ S : Sylow v K, ¬ derivedSeries K 2 ≤ Subgroup.centralizer S) :
    (∀ w : degreePrimes G, w.val ≠ v →
      w.val ∉ (Nat.card H).primeFactors \ (Nat.card (fitting H)).primeFactors →
      ∃ hvG : v ∈ degreePrimes G, (degreeGraph G).Adj ⟨v,hvG⟩ w) ∧
    ∀ w : ℕ, Nonadjacent G v w →
      w ∈ (Nat.card H).primeFactors \ (Nat.card (fitting H)).primeFactors ∧
      w ∈ (Nat.card K).primeFactors := by
  have : Lewis.HasIto := ⟨ito⟩
  have out : ∀ w : ℕ, Nonadjacent G v w →
      w ∈ (Nat.card H).primeFactors \ (Nat.card (fitting H)).primeFactors ∧
      w ∈ (Nat.card K).primeFactors := by
    intro w h
    obtain ⟨a,b,c⟩ := nonneighbor G ito cdps36 hH hK hv h
    subst hH hK
    have pw : w.Prime := h.2.1.1
    refine ⟨Finset.mem_sdiff.mpr ⟨?_,fun e => b (Nat.dvd_of_mem_primeFactors e)⟩,?_⟩
    · exact pw.mem_primeFactors a (Nat.card_pos (α := Up G)).ne'
    · exact pw.mem_primeFactors c (Nat.card_pos (α := Up (Up G))).ne'
  refine ⟨fun w ne nw => ?_,out⟩
  have hvG : v ∈ degreePrimes G := by
    subst hH hK
    exact (mem_iff G v).mpr (Lewis.vertexOfUp (Lewis.upDiv
      ⟨Nat.prime_of_mem_primeFactors hvK,Nat.dvd_of_mem_primeFactors hvK⟩))
  refine ⟨hvG,fun e => ne (congrArg Subtype.val e).symm,?_⟩
  by_contra no
  exact nw (out w ⟨hvG,w.property,ne.symm,no⟩).1

end

/-! ### An example for Lemma 4.1 -/

section
open Lewis

theorem fitEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) :
    (fit X).map (e : X →* Y) = fit Y := by
  apply le_antisymm
  · exact Subgroup.map_le_iff_le_comap.mpr (fitMap (e : X →* Y) e.surjective)
  intro y hy
  exact ⟨e.symm y,fitMap (e.symm : Y →* X) e.symm.surjective hy,e.apply_symm_apply y⟩

/-- Dividing `C_q ≀ T` by its Fitting subgroup gives `T`, if `F(T)` is a `p`-group. -/
theorem wreathFit {p q : ℕ} [Fact q.Prime] (T : Type) [Group T] [Finite T] (c : q.Coprime p)
    (h : IsPGroup p (fit T)) : fit (Wr q T) = (RegularWreathProduct.rightHom : Wr q T →* T).ker := by
  refine le_antisymm (fitWreath c h) (leFit inferInstance ?_)
  exact (kerPGroup (p := q) (T := T)).isNilpotent

noncomputable def wreathUp {p q : ℕ} [Fact q.Prime] (T : Type) [Group T] [Finite T]
    (c : q.Coprime p) (h : IsPGroup p (fit T)) : up (Wr q T) ≃* T :=
  (QuotientGroup.quotientMulEquivOfEq (wreathFit T c h)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ fun t => ⟨RegularWreathProduct.inl t,rfl⟩)

theorem derived_ne {T : Type} [Group T] (big : ¬ heightLE 2 T) : derivedSeries T 2 ≠ ⊥ := by
  intro two
  apply big
  have ab : ∀ x ∈ derivedSeries T 1, ∀ y ∈ derivedSeries T 1, x * y = y * x := by
    intro x hx y hy
    have m : ⁅x,y⁆ ∈ derivedSeries T 2 := Subgroup.commutator_mem_commutator hx hy
    rw [two,Subgroup.mem_bot] at m
    exact commutatorElement_eq_one_iff_mul_comm.mp m
  have le : derivedSeries T 1 ≤ fit T := leFit inferInstance (by
    let _ : CommGroup (derivedSeries T 1) :=
      { mul_comm := fun x y => Subtype.ext (ab _ x.property _ y.property) }
    infer_instance)
  have top : fit (up T) = ⊤ := top_le_iff.mp (leFit inferInstance (by
    let _ : CommGroup (up T) :=
      { mul_comm := fun a b => by
          obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (fit T) a
          obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (fit T) b
          rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
          exact (QuotientGroup.eq_one_iff _).mpr (le (by
            rw [derivedSeries_one]
            exact Subgroup.commutator_mem_commutator trivial trivial)) }
    exact Group.isNilpotent_top.mpr inferInstance))
  change Subsingleton (up T ⧸ fit (up T))
  exact QuotientGroup.subsingleton_iff.mpr top

/-- Lemma 4.1 is not empty. For distinct primes `p` and `q` some finite solvable group, a wreath
product `C_p ≀ (C_q ≀ T)`, meets its conditions with `v = p`, and `q` is a prime divisor of
`|F(H)|`, so it lies outside `π(H) \ π(F(H))`. In the paper this is `T₅` of Appendix B. -/
theorem neighbors_example {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsSolvable G),
      p ∈ (Nat.card (Up (Up G))).primeFactors ∧
      p ∣ Nat.card (derivedSeries (Up (Up G)) 2) ∧
      q ∈ (Nat.card (Up G)).primeFactors ∧ q ∈ (Nat.card (fitting (Up G))).primeFactors := by
  have : Fact p.Prime := ⟨pp⟩
  have : Fact q.Prime := ⟨pq⟩
  have cpq : p.Coprime q := (Nat.coprime_primes pp pq).mpr ne
  obtain ⟨T,_,_,_,pr,big,fp⟩ := tower 2 pq pp ne.symm
  have fq : IsPGroup q (fit (Wr q T)) := kerPGroup.to_le (fitWreath cpq.symm fp)
  let e : Up (Wr p (Wr q T)) ≃* Wr q T := wreathUp (Wr q T) cpq fq
  let k : Up (Up (Wr p (Wr q T))) ≃* T :=
    (QuotientGroup.congr _ _ e (fitEquiv e)).trans (wreathUp T cpq.symm fp)
  have sol (r : ℕ) (X : Type) [Group X] [Group.IsSolvable X] : Group.IsSolvable (Wr r X) :=
    Group.isSolvable_of_ker_le_range (base r X) RegularWreathProduct.rightHom (by
      intro x hx
      obtain ⟨f,rfl⟩ := inKer (x := x) hx
      exact ⟨_,rfl⟩)
  have : Group.IsSolvable (Wr q T) := sol q T
  have dT : p ∣ Nat.card (derivedSeries T 2) := by
    by_contra no
    have cd : Nat.card (derivedSeries T 2) = q ^ (Nat.card (derivedSeries T 2)).primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {r} hr d =>
        (pr r hr (d.trans (Subgroup.card_subgroup_dvd_card _))).resolve_right fun e => no (e ▸ d)
    have le : derivedSeries T 2 ≤ fit T :=
      leFit inferInstance (IsPGroup.of_card cd).isNilpotent
    obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp fp
    have d := Subgroup.card_dvd_of_le le
    rw [hm] at d
    have one := Nat.eq_one_of_dvd_coprimes ((pp.coprime_iff_not_dvd.mpr no).symm.pow_right m)
      dvd_rfl d
    exact derived_ne big (Subgroup.card_eq_one.mp one)
  have dK : p ∣ Nat.card (derivedSeries (Up (Up (Wr p (Wr q T)))) 2) := by
    have m := map_derivedSeries_eq (f := k.toMonoidHom) k.surjective 2
    rw [← m] at dT
    rwa [Subgroup.card_map_of_injective (f := k.toMonoidHom) k.injective] at dT
  have dF : q ∣ Nat.card (fitting (Up (Wr p (Wr q T)))) := by
    have m := fitEquiv e
    have c : Nat.card (fit (Up (Wr p (Wr q T)))) = Nat.card (fit (Wr q T)) := by
      rw [← m]; exact (Subgroup.card_map_of_injective e.injective).symm
    change q ∣ Nat.card (fit (Up (Wr p (Wr q T))))
    rw [c]
    refine (fq.card_eq_or_dvd).resolve_left fun one => ?_
    have b : fit (Wr q T) = ⊥ := Subgroup.card_eq_one.mp one
    rw [wreathFit T cpq.symm fp] at b
    have mem : base q T (.ofAdd fun _ => 1) ∈ (RegularWreathProduct.rightHom : Wr q T →* T).ker := rfl
    rw [b,Subgroup.mem_bot] at mem
    exact one_ne_zero (congrArg (fun w : Wr q T => (w.left 1).toAdd) mem)
  refine ⟨Wr p (Wr q T),inferInstance,inferInstance,sol p _,?_,dK,?_,?_⟩
  · exact pp.mem_primeFactors (dK.trans (Subgroup.card_subgroup_dvd_card _)) Nat.card_pos.ne'
  · exact pq.mem_primeFactors (dF.trans (Subgroup.card_subgroup_dvd_card _)) Nat.card_pos.ne'
  · exact pq.mem_primeFactors dF Nat.card_pos.ne'

end

/-! ## The choice of `A₀`, `u` and `t` in Section 4 -/

/-- A prime `u` and a simple summand `A₀` of `M_K`, of characteristic `t`, on which
`[U,L]` acts nontrivially, where `U = O_u(L)`. -/
structure Setting (K : Type) [Group K] where
  u : ℕ
  t : ℕ
  prime_u : u.Prime
  prime_t : t.Prime
  A₀ : AddSubgroup (M K)
  ne_bot : A₀ ≠ ⊥
  stable : ∀ g : Up K, ∀ x ∈ A₀, g • x ∈ A₀
  simple : ∀ D ≤ A₀, (∀ g : Up K, ∀ x ∈ D, g • x ∈ D) → D = ⊥ ∨ D = A₀
  char : ∀ x ∈ A₀, t • x = 0
  moves : ∃ g ∈ ⁅core u (Up K),(⊤ : Subgroup (Up K))⁆, ∃ x ∈ A₀, g • x ≠ x

section
variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G]

theorem act_eq {X : Type} [Group X] [Finite X] [Group.IsSolvable X] (g : Up X) (x : M X) :
    (data X).ρ g x = g • x := by rw [data_ρ]; rfl

theorem setting_existsAt (h : ¬ FittingHeightLE 4 G) : Nonempty (Setting (Up (Up G))) := by
  have nn : ¬ Group.IsNilpotent (Up (Up (Up G))) := fun e =>
    h (by rw [height_iff,Lewis.heightLE_four]; exact e)
  obtain ⟨p,pp,P,nP,hP,ne⟩ : ∃ p : ℕ, p.Prime ∧ ∃ P : Subgroup (Up (Up (Up (Up G)))),
      P.Normal ∧ IsPGroup p P ∧ P ≠ ⊥ := by
    have : Nontrivial (Up (Up (Up (Up G)))) := QuotientGroup.nontrivial_iff.mpr fun e => by
      have nil : Group.IsNilpotent (fitting (Up (Up (Up G)))) := inferInstance
      rw [e] at nil
      exact nn (Group.isNilpotent_top.mp nil)
    exact Lewis.normalPrimary
  obtain ⟨q,nq⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
  obtain ⟨x,e⟩ := QuotientGroup.mk'_surjective (fitting (Up (Up (Up G)))) q.val
  obtain ⟨u,pu,_,U,nU,hU,a,ha,neq⟩ := Lewis.detects pp hP
    (show Lewis.proj _ x ∈ P from e.symm ▸ q.property)
    (by rw [show Lewis.proj _ x = _ from e]; exact fun k => nq (Subtype.ext k))
  have hc : ⁅a,x⁆ ∈ ⁅core u (Up (Up (Up G))),(⊤ : Subgroup (Up (Up (Up G))))⁆ :=
    Subgroup.commutator_mem_commutator ((le_sSup ⟨nU,hU⟩ : U ≤ core u _) ha) trivial
  have nc : ⁅a,x⁆ ≠ 1 := fun k => neq (commutatorElement_eq_one_iff_mul_comm.mp k).symm
  obtain ⟨L,atom,m,hm,mv⟩ := (data (Up (Up G))).separates nc
  obtain ⟨t,pt,ex⟩ := atom.prime
  exact ⟨⟨u,t,pu,pt,L,atom.1,fun g x hx => act_eq g x ▸ atom.2.1 g x hx,
    fun D le st => atom.2.2 D le (fun g x hx => (act_eq g x).symm ▸ st g x hx),
    fun x hx => congrArg Subtype.val (ex ⟨x,hx⟩),_,hc,m,hm,act_eq _ m ▸ mv⟩⟩

/-- The choice is possible when the Fitting height is at least five. -/
theorem setting_exists {H K : GrpCat} (hH : H = GrpCat.of (G ⧸ fitting G))
    (hK : K = GrpCat.of (H ⧸ fitting H)) (h : ¬ FittingHeightLE 4 G) : Nonempty (Setting K) := by
  subst hH hK
  exact setting_existsAt h

/-- No vertex other than `t` is universal. -/
def OnlyUniversal (G : Type) [Group G] (t : ℕ) : Prop :=
  ∀ r : degreePrimes G, r ∈ (degreeGraph G).universalVerts → r.val = t

namespace Setting

/-- The primes, other than `t`, whose Sylow subgroups in `L` act nontrivially on `A₀`. -/
def Active {K : Type} [Group K] (s : Setting K) (v : ℕ) : Prop :=
  v.Prime ∧ v ∣ Nat.card (Up K) ∧ v ≠ s.t ∧ ∃ S : Sylow v (Up K), ∃ g ∈ S, ∃ x ∈ s.A₀, g • x ≠ x

/-- `T₀ = O_t(K) ∩ K''`. -/
def T₀ {K : Type} [Group K] (s : Setting K) : Subgroup K := core s.t K ⊓ derivedSeries K 2

variable (s : Setting (Up (Up G)))

theorem atom : Lewis.Atom (data (Up (Up G))).ρ s.A₀ :=
  ⟨s.ne_bot,fun g x hx => (act_eq g x).symm ▸ s.stable g x hx,
    fun D le st => s.simple D le (fun g x hx => act_eq g x ▸ st g x hx)⟩

/-- The dual simple quotient `D₀` of `O_t(K)`. -/
theorem summand_exists : ∃ d : Lewis.Summand (Up (Up G)) (Lewis.StarAdd s.A₀) s.t,
    Lewis.Paired d (data (Up (Up G))) s.A₀ :=
  Lewis.atomQuotient realized s.atom s.prime_t fun x => Subtype.ext (s.char x x.property)

noncomputable def summand := s.summand_exists.choose
theorem paired : Lewis.Paired s.summand (data (Up (Up G))) s.A₀ := s.summand_exists.choose_spec

theorem mem_ker (g : Up (Up (Up G))) : g ∈ s.summand.ρ.ker ↔ ∀ x ∈ s.A₀, g • x = x := by
  rw [s.paired.same]
  exact forall₂_congr fun x _ => by rw [act_eq]

theorem derivedMoves : s.summand.derivedMoves := by
  obtain ⟨g,hg,x,hx,ne⟩ := s.moves
  exact fun le => ne ((s.mem_ker g).mp (le (Subgroup.commutator_mono le_top le_rfl hg)) x hx)

theorem aligned : s.summand.Aligned := s.paired.align

theorem core_moves : ¬ core s.u (Up (Up (Up G))) ≤ s.summand.ρ.ker := by
  obtain ⟨g,hg,x,hx,ne⟩ := s.moves
  exact fun le => ne ((s.mem_ker g).mp (le (Subgroup.commutator_le_left _ _ hg)) x hx)

theorem u_ne_t : s.u ≠ s.t := by
  intro e
  apply s.core_moves
  intro g hg
  rw [s.mem_ker]
  intro x hx
  rw [← act_eq]
  exact s.atom.unipotent s.prime_t (fun x => Subtype.ext (s.char x x.property))
    (e ▸ core_isPGroup s.u _) x hx g hg

theorem onSummand : s.summand.onSummand s.u :=
  ⟨s.prime_u,_,inferInstance,core_isPGroup _ _,s.core_moves⟩

variable {s} in
theorem Active.sylowMoves {v : ℕ} (h : s.Active v) : s.summand.sylowMoves v := by
  obtain ⟨pv,_,_,S,g,hg,x,hx,ne⟩ := h
  exact ⟨pv,S,S.isPGroup',fun le => ne ((s.mem_ker g).mp (le hg) x hx)⟩

theorem active_of {v : ℕ} (h : s.summand.sylowMoves v) (ne : v ≠ s.t) : s.Active v := by
  obtain ⟨pv,V,hV,mv⟩ := h
  have : Fact v.Prime := ⟨pv⟩
  obtain ⟨S,hS⟩ := hV.exists_le_sylow
  rw [SetLike.not_le_iff_exists] at mv
  obtain ⟨g,hg,ng⟩ := mv
  rw [s.mem_ker] at ng
  push Not at ng
  obtain ⟨x,hx,nx⟩ := ng
  have n1 : g ≠ 1 := by rintro rfl; exact nx (one_smul _ x)
  exact ⟨pv,(Lewis.Summand.dvdPrimary pv hV hg n1).trans (Subgroup.card_subgroup_dvd_card _),ne,
    S,g,hS hg,x,hx,nx⟩

/-- The prime `u` is active. -/
theorem active_u : s.Active s.u :=
  s.active_of (s.summand.sylowOfNormal s.onSummand) s.u_ne_t

variable (ito : ∀ (X : Type) [Group X] [Finite X] [Group.IsSolvable X] (p : ℕ), p.Prime →
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ X V), ρ.IsIrreducible → ¬ p ∣ Module.finrank ℂ V) →
    ∃ P : Sylow p X, (P : Subgroup X).Normal ∧ IsMulCommutative P)
variable (cdps36 : ∀ (X A : Type) [Group X] [Finite X] [Group.IsSolvable X] [AddCommGroup A] [Finite A]
      [DistribMulAction X A] (s : ℕ), s.Prime → s ∣ Nat.card (MulAction.toPermHom X A).range →
    (∀ x : A, x ≠ 0 → ∃ S : Sylow s X, (S : Subgroup X) ≤ MulAction.stabilizer X x ∧
      ((S : Subgroup X).subgroupOf (MulAction.stabilizer X x)).Normal) →
    (∃ p : ℕ, p.Prime ∧ ∀ x : A, p • x = 0) ∧
    ((s = 3 ∧ Nat.card A = 9) ∨ ∃ (K : Type) (_ : Field K) (e : A ≃+ K),
      (∀ g : X, ∃ (c : K) (σ : K ≃+* K), c ≠ 0 ∧ ∀ x : A, e (g • x) = c * σ (e x)) ∧
      (∀ B : AddSubgroup A, (∀ g : X, (∃ c : K, ∀ x : A, e (g • x) = c * e x) →
        ∀ x ∈ B, g • x ∈ B) → B = ⊥ ∨ B = ⊤) ∧
      ¬ s ∣ {j | j ∈ (MulAction.toPermHom X A).range ∧
        ∃ c : K, ∀ x : A, e (j x) = c * e x}.ncard))
include ito cdps36

theorem universalAt : ∃ h : s.t ∈ degreePrimes G,
    (⟨s.t,h⟩ : degreePrimes G) ∈ (degreeGraph G).universalVerts := by
  have : Lewis.HasIto := ⟨ito⟩
  have : Lewis.HasCDPS36 := ⟨cdps36⟩
  obtain ⟨vt,dt⟩ := Lewis.firstLayer s.summand s.derivedMoves
  refine ⟨(mem_iff G _).mpr vt,(universal_iff G _).mpr ⟨vt,fun q m => ?_⟩⟩
  exact Lewis.thirdLayer s.summand s.derivedMoves (Lewis.splitSupply _) m
    (Lewis.low (Lewis.splitSupply G) (Lewis.centralSupply G) _ q (.inl dt) m)

omit s in
/-- Lemma 4.2. The prime `t` is a universal vertex. -/
theorem universal {H K : GrpCat} (hH : H = GrpCat.of (G ⧸ fitting G))
    (hK : K = GrpCat.of (H ⧸ fitting H)) (s : Setting K) :
    ∃ h : s.t ∈ degreePrimes G,
      (⟨s.t,h⟩ : degreePrimes G) ∈ (degreeGraph G).universalVerts := by
  subst hH hK
  exact universalAt s ito cdps36

theorem active_high {v : ℕ} (h : s.summand.sylowMoves v) {q : ℕ} (m : Lewis.miss G v q) :
    q ≠ s.t ∧ Lewis.high G q := by
  have : Lewis.HasIto := ⟨ito⟩
  have : Lewis.HasCDPS36 := ⟨cdps36⟩
  have ne : q ≠ s.t := by
    rintro rfl
    obtain ⟨ht,un⟩ := s.universalAt ito cdps36
    exact ((universal_iff G _).mp un).2 v (Lewis.reverseMiss G m)
  obtain ⟨g,hg,x,_,hx,mv⟩ := s.summand.liftSylowMove s.derivedMoves h
  exact ⟨ne,Lewis.fourthLayerSylow s.summand s.derivedMoves (Lewis.splitSupply _) h m ne
    (Lewis.low (Lewis.splitSupply G) (Lewis.centralSupply G) v q (.inr ⟨g,hg,x,hx,mv⟩) m)⟩

omit cdps36 in
theorem active_miss (only : OnlyUniversal G s.t) {v : ℕ} (h : s.Active v) : ∃ q, Lewis.miss G v q := by
  have : Lewis.HasIto := ⟨ito⟩
  have vv : Lewis.vertex G v :=
    Lewis.vertexUp (Lewis.vertexOfUp (Lewis.upDiv ⟨h.1,h.2.1⟩))
  by_contra! none
  exact h.2.2.1 (only ⟨v,(mem_iff G v).mpr vv⟩ ((universal_iff G _).mpr ⟨vv,none⟩))

theorem activeAt (only : OnlyUniversal G s.t) {v : ℕ} (h : s.Active v) :
    (∃ q, Nonadjacent G v q) ∧ ∀ q, Nonadjacent G v q →
      q ≠ s.t ∧ q ∣ Nat.card (Up (Up (Up G))) ∧
      ¬ q ∣ Nat.card (fitting (Up G)) ∧ ¬ q ∣ Nat.card (fitting (Up (Up G))) := by
  constructor
  · obtain ⟨q,m⟩ := s.active_miss ito only h
    exact ⟨q,nonadjacent_iff.mpr m⟩
  intro q m
  obtain ⟨ne,hi⟩ := s.active_high ito cdps36 h.sylowMoves (nonadjacent_iff.mp m)
  exact ⟨ne,hi.2.1.2,fun e => hi.1.2 ⟨m.2.1.1,e⟩,fun e => hi.2.2 ⟨m.2.1.1,e⟩⟩

omit s in
/-- Lemma 4.3. Suppose that `t` is the only universal vertex. An active prime has a
nonneighbor, and each nonneighbor `q` of it satisfies `q ≠ t` and divides `|L|` but neither
`|F(H)|` nor `|F(K)|`. -/
theorem active {H K : GrpCat} (hH : H = GrpCat.of (G ⧸ fitting G))
    (hK : K = GrpCat.of (H ⧸ fitting H)) (s : Setting K) (only : OnlyUniversal G s.t)
    {v : ℕ} (h : s.Active v) :
    (∃ q, Nonadjacent G v q) ∧ ∀ q, Nonadjacent G v q →
      q ≠ s.t ∧ q ∣ Nat.card (Up K) ∧
      ¬ q ∣ Nat.card (fitting H) ∧ ¬ q ∣ Nat.card (fitting K) := by
  subst hH hK
  exact activeAt s ito cdps36 only h

/-! ## Lemma 5.1 -/

variable (cdps35 : ∀ (K : Type) [Field K] [Finite K] (t n : ℕ), t.Prime → Nat.card K = t ^ n →
    ∀ (J : Type) [Group J] [Finite J] [DistribMulAction J K] [FaithfulSMul J K],
    (∀ g : J, ∃ (c : K) (σ : K ≃+* K), c ≠ 0 ∧ ∀ x : K, g • x = c * σ x) →
    ∀ s : ℕ, s.Prime → s ∣ Nat.card J →
    ¬ s ∣ {g : J | ∃ c : K, ∀ x : K, g • x = c * x}.ncard →
    ∀ D : Sylow s J, (∀ x : K, ∃ h : J, ∀ g ∈ D, (h * g * h⁻¹) • x = x) →
    Nat.card D ∣ n ∧
    (t ^ n - 1) / (t ^ (n / Nat.card D) - 1) ∣
      {g : J | ∃ c : K, ∀ x : K, g • x = c * x}.ncard ∧
    (Nat.card D).Coprime (t ^ n - 1))
variable (zsigmondy : ∀ t n : ℕ, 1 < t → 2 < n → ¬ (t = 2 ∧ n = 6) →
    ∃ z : ℕ, z.Prime ∧ z ∣ t ^ n - 1 ∧ ∀ i, 0 < i → i < n → ¬ z ∣ t ^ i - 1)
include cdps35 zsigmondy

theorem upper_exists (only : OnlyUniversal G s.t) : ∃ y z : ℕ, ∃ a : Lewis.Upper (Up (Up G)) y z,
    Lewis.miss G z y ∧ ¬ a.Z ≤ s.summand.ρ.ker ∧ z ≠ s.t ∧ y ≠ s.t ∧ y ≠ 2 ∧ z ≠ 2 ∧
    Lewis.high G y ∧ Lewis.high G z := by
  have : Lewis.HasIto := ⟨ito⟩
  have : Lewis.HasCDPS36 := ⟨cdps36⟩
  have : Lewis.HasCDPS35 := ⟨cdps35⟩
  have : Lewis.HasZsigmondy := ⟨zsigmondy⟩
  obtain ⟨q,m⟩ := s.active_miss ito only s.active_u
  obtain ⟨ne,hi⟩ := s.active_high ito cdps36 s.active_u.sylowMoves m
  obtain ⟨z,zt,oz,pr⟩ := Lewis.scalar s.summand s.aligned s.onSummand m hi ne
  have sz := s.summand.sylowOfNormal oz
  obtain ⟨y,my⟩ := s.active_miss ito only (s.active_of sz zt)
  obtain ⟨yt,hy⟩ := s.active_high ito cdps36 sz my
  obtain ⟨_,y2,z2,hz,a,ha,_⟩ := Lewis.upperPair s.summand s.aligned s.derivedMoves
    (Lewis.splitSupply G) (Lewis.centralSupply G) (Lewis.splitSupply _) oz pr my hy yt
  exact ⟨y,z,a,my,ha,zt,yt,y2,z2,hy,hz⟩

/-- The conclusions of Lemma 5.1 about `Z`, `y` and `z`. -/
structure Scalar (G H : Type) [Group G] [Group H] {K : Type} [Group K] (s : Setting K)
    (y z : ℕ) (Z : Subgroup (Up K)) : Prop where
  prime_z : z.Prime
  prime_y : y.Prime
  normal : Z.Normal
  card : Nat.card Z = z
  y_dvd : y ∣ Nat.card (Up K)
  nonadjacent : Nonadjacent G z y
  no_fixed_points : ∀ x ∈ s.A₀, (∀ g ∈ Z, g • x = x) → x = 0
  faithful : ∀ Y : Sylow y (Up K), ∀ k ∈ Y, (∀ a ∈ Z, k * a * k⁻¹ = a) → k = 1
  odd_y : Odd y
  odd_z : Odd z
  y_ne_t : y ≠ s.t
  z_ne_t : z ≠ s.t
  y_not_dvd_fitting_H : ¬ y ∣ Nat.card (fitting H)
  z_not_dvd_fitting_H : ¬ z ∣ Nat.card (fitting H)
  y_not_dvd_fitting_K : ¬ y ∣ Nat.card (fitting K)
  z_not_dvd_fitting_K : ¬ z ∣ Nat.card (fitting K)

theorem scalar_subgroupAt (only : OnlyUniversal G s.t) :
    ∃ (y z : ℕ) (Z : Subgroup (Up (Up (Up G)))), Scalar G (Up G) s y z Z := by
  obtain ⟨y,z,a,m,ha,zt,yt,y2,z2,hy,hz⟩ :=
    s.upper_exists ito cdps36 cdps35 zsigmondy only
  have py := m.2.1.1
  have pz := m.1.1
  have := a.normal
  refine ⟨y,z,a.Z,pz,py,a.normal,a.card,hy.2.1.2,nonadjacent_iff.mpr m,?_,?_,
    py.odd_of_ne_two y2,pz.odd_of_ne_two z2,yt,zt,
    fun e => hy.1.2 ⟨py,e⟩,fun e => hz.1.2 ⟨pz,e⟩,
    fun e => hy.2.2 ⟨py,e⟩,fun e => hz.2.2 ⟨pz,e⟩⟩
  · have st : ∀ g : Up (Up (Up G)), ∀ x ∈ s.A₀ ⊓ fixedPart a.Z, g • x ∈ s.A₀ ⊓ fixedPart a.Z :=
      fun g x hx => ⟨s.stable g x hx.1,smul_fixedPart a.Z g hx.2⟩
    rcases s.simple _ inf_le_left st with e|e
    · intro x hx fix
      have h : x ∈ s.A₀ ⊓ fixedPart a.Z := ⟨hx,fix⟩
      rwa [e,AddSubgroup.mem_bot] at h
    · exact (ha fun g hg => (s.mem_ker g).mpr fun x hx => (inf_eq_left.mp e hx) g hg).elim
  · intro Y k hk fix
    by_contra ne
    obtain ⟨b,hb,nb⟩ := a.faithful Y k hk ne
    exact nb (mul_inv_eq_iff_eq_mul.mp (fix b hb)).symm

omit s in
/-- Lemma 5.1. Suppose that `t` is the only universal vertex. There are a normal subgroup `Z`
of `L` of prime order `z` and a prime `y` dividing `|L|`, not adjacent to `z`, such that `Z`
has no nonzero fixed points on `A₀`, every Sylow `y`-subgroup of `L` acts faithfully on `Z`,
`y` and `z` are odd and different from `t`, and neither divides `|F(H)|` or `|F(K)|`. -/
theorem scalar_subgroup {H K : GrpCat} (hH : H = GrpCat.of (G ⧸ fitting G))
    (hK : K = GrpCat.of (H ⧸ fitting H)) (s : Setting K)
    (only : OnlyUniversal G s.t) : ∃ (y z : ℕ) (Z : Subgroup (Up K)), Scalar G H s y z Z := by
  subst hH hK
  exact scalar_subgroupAt s ito cdps36 cdps35 zsigmondy only

omit cdps35 zsigmondy ito cdps36

/-! ## Lemma 6.1 -/

/-- An element of the `r`-part of `M_X` moved by the image of `x` gives an `r`-element of
`O_r(X)` that does not commute with `x`. -/
theorem _root_.Challenge.moves_core {X : Type} [Group X] [Finite X] {r : ℕ} (pr : r.Prime)
    {x : X} {m : M X} (hm : ∃ n : ℕ, r ^ n • m = 0) (mv : (x : Up X) • m ≠ m) :
    ∃ a ∈ core r X, x * a ≠ a * x := by
  have : Fact r.Prime := ⟨pr⟩
  obtain ⟨n,hn⟩ := hm
  have pw (a : fitting X) : value m a ^ (r^n) = 1 :=
    DFunLike.congr_fun (congrArg (fun k : M X => k.toMul.val) hn) a
  obtain ⟨b,nb⟩ : ∃ b, value m (MulAut.conjNormal x⁻¹ b) ≠ value m b := by
    by_contra! none
    exact mv (value_ext none)
  obtain ⟨e,k,nk,hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := fitting X)).ne' r pr.ne_one
  have cop : (r^n).Coprime k := (pr.coprime_iff_not_dvd.mpr nk).pow_left n
  obtain ⟨c,c1,c0⟩ := Nat.chineseRemainder cop 1 0
  have same (a : fitting X) : value m (a^c) = value m a := by
    have h : value m a ^ c = value m a ^ 1 :=
      pow_eq_pow_iff_modEq.mpr (c1.of_dvd (orderOf_dvd_of_pow_eq_one (pw a)))
    rw [pow_one] at h
    rw [← h]; exact map_pow m.toMul.val a c
  have bc : (b^c)^(r^e) = 1 := by
    obtain ⟨i,rfl⟩ := (Nat.modEq_zero_iff_dvd).mp c0
    rw [← pow_mul,show k*i*r^e = r^e*k*i by ring,← hk,pow_mul,pow_card_eq_one',one_pow]
  obtain ⟨S,hS⟩ := Lewis.pElement (g := b^c) pr ⟨e,bc⟩
  have : (S : Subgroup (fitting X)).Characteristic := S.characteristic_of_normal inferInstance
  have le : (S : Subgroup (fitting X)).map (fitting X).subtype ≤ core r X :=
    le_sSup ⟨inferInstance,S.isPGroup'.map _⟩
  refine ⟨(b^c).val,le ⟨_,hS,rfl⟩,fun eq => nb ?_⟩
  rw [← same,← same b,← map_pow]
  congr 1
  apply Subtype.ext
  rw [MulAut.conjNormal_apply,inv_inv,mul_assoc,← eq,inv_mul_cancel_left]

theorem prime_ne {r : ℕ} {g : Up (Up G)} (hg : g ∈ s.T₀) {m : M (Up G)}
    (hm : ∃ n : ℕ, r ^ n • m = 0) (mv : g • m ≠ m) : r ≠ s.t := by
  rintro rfl
  have : Fact s.t.Prime := ⟨s.prime_t⟩
  let V := core s.t (Up (Up G))
  have compl := parts_isCompl (Up G) V
  let W : AddSubgroup (M (Up G)) := {
    carrier := {x | x ∈ movedPart V ∧ ∃ n : ℕ, s.t ^ n • x = 0}
    zero_mem' := ⟨zero_mem _,0,smul_zero _⟩
    add_mem' := by
      rintro a b ⟨ha,i,hi⟩ ⟨hb,j,hj⟩
      refine ⟨add_mem ha hb,i+j,?_⟩
      rw [smul_add,pow_add,mul_smul,mul_smul,hj,smul_zero,add_zero,smul_comm,hi,smul_zero]
    neg_mem' := by
      rintro a ⟨ha,i,hi⟩
      exact ⟨neg_mem ha,i,by rw [smul_neg,hi,neg_zero]⟩ }
  have stW (v : V) {x : M (Up G)} (hx : x ∈ W) : v.val • x ∈ W := by
    obtain ⟨h,n,hn⟩ := hx
    exact ⟨smul_movedPart V v.val h,n,by rw [smul_comm,hn,smul_zero]⟩
  let : MulAction V W := {
    smul := fun v x => ⟨v.val • x.val,stW v x.property⟩
    one_smul := fun x => Subtype.ext (one_smul _ _)
    mul_smul := fun a b x => Subtype.ext (mul_smul a.val b.val x.val) }
  obtain ⟨n,hn⟩ := hm
  have d : g • m - m ∈ W := ⟨AddSubgroup.subset_closure ⟨g,hg.1,m,rfl⟩,n,by
    rw [smul_sub,smul_comm,hn,smul_zero,sub_zero]⟩
  have pW : IsPGroup s.t (Multiplicative W) := fun x => by
    obtain ⟨_,i,hi⟩ := x.toAdd.property
    exact ⟨i,congrArg Multiplicative.ofAdd (Subtype.ext hi)⟩
  have dv : s.t ∣ Nat.card W := by
    obtain ⟨i,hi⟩ := IsPGroup.iff_card.mp pW
    change Nat.card W = _ at hi
    cases i with
    | zero =>
      have e : (⟨_,d⟩ : W) = 0 :=
        (Nat.card_eq_one_iff_unique.mp (hi.trans (pow_zero _))).1.elim _ _
      exact (mv (sub_eq_zero.mp (congrArg Subtype.val e))).elim
    | succ i => rw [hi]; exact dvd_pow_self _ i.succ_ne_zero
  obtain ⟨x,fix,ne⟩ := (core_isPGroup s.t (Up (Up G))).exists_fixed_point_of_prime_dvd_card_of_fixed_point
    W dv (a := 0) (fun v => Subtype.ext (smul_zero v.val))
  exact ne (Subtype.ext (AddSubgroup.disjoint_def.mp compl.disjoint x.property.1
    (fun v hv => congrArg Subtype.val (fix ⟨v,hv⟩)))).symm

omit [Group.IsSolvable G] in
/-- An element of `T₀` that moves the `r`-part of `M_H` lifts to a `t`-element of `H''`
that does not centralize `O_r(H)`. -/
theorem lift_mover {r : ℕ} (pr : r.Prime) {g : Up (Up G)} (hg : g ∈ s.T₀) {m : M (Up G)}
    (hm : ∃ n : ℕ, r ^ n • m = 0) (mv : g • m ≠ m) :
    ∃ x ∈ derivedSeries (Up G) 2, Lewis.proj (Up G) x = g ∧ (∃ n : ℕ, x^(s.t^n) = 1) ∧
      ∃ a ∈ core r (Up G), x * a ≠ a * x := by
  obtain ⟨n,hn⟩ := core_isPGroup s.t _ ⟨g,hg.1⟩
  obtain ⟨x,hx,e,pw⟩ := Lewis.liftDerived (QuotientGroup.mk'_surjective (fitting (Up G)))
    s.prime_t hg.2 ⟨n,congrArg Subtype.val hn⟩
  refine ⟨x,hx,e,pw,moves_core pr hm ?_⟩
  rw [show (x : Up (Up G)) = g from e]; exact mv

include ito cdps36

theorem abelianAt (only : OnlyUniversal G s.t) {r : ℕ} (pr : r.Prime)
    (h : ∃ g ∈ s.T₀, ∃ m : M (Up G), (∃ n : ℕ, r ^ n • m = 0) ∧ g • m ≠ m) :
    r ≠ s.t ∧ IsMulCommutative (core r (Up G)) := by
  have : Lewis.HasIto := ⟨ito⟩
  have : Lewis.HasCDPS36 := ⟨cdps36⟩
  obtain ⟨g,hg,m,hm,mv⟩ := h
  have rt := s.prime_ne hg hm mv
  obtain ⟨x,hx,_,pw,a,ha,ne⟩ := s.lift_mover pr hg hm mv
  have ab := Lewis.Bottom.abelian (G := G) (r := r) (t := s.t)
    ⟨core r (Up G),inferInstance,pr,core_isPGroup _ _,rt,x,hx,pw,a,ha,ne⟩ s.prime_t
    (Lewis.splitSupply G) (Lewis.centralSupply G)
    (fun q u => only ⟨q,(mem_iff G q).mpr u.1⟩ ((universal_iff G _).mpr u))
  exact ⟨rt,isMulCommutative_iff.mpr fun x y => Subtype.ext (ab _ x.property _ y.property)⟩

omit s in
/-- Lemma 6.1. Suppose that `t` is the only universal vertex, and let `r` be a prime such that
`T₀` acts nontrivially on the `r`-part of `M_H`. Then `r ≠ t` and `O_r(H)` is abelian. Here `π` is the
projection of `H` onto `K`, and `K` acts on `M_H` by conjugation in `H`. -/
theorem abelian {H K : GrpCat} {π : H →* K} (hH : H = GrpCat.of (G ⧸ fitting G))
    (hK : (⟨K,π⟩ : (K : GrpCat) × (H →* K)) =
      ⟨GrpCat.of (H ⧸ fitting H),QuotientGroup.mk' (fitting H)⟩)
    (s : Setting K) (only : OnlyUniversal G s.t) {r : ℕ} (pr : r.Prime)
    (h : ∃ g : H, π g ∈ s.T₀ ∧ ∃ m : M H, (∃ n : ℕ, r ^ n • m = 0) ∧ conjugate g m ≠ m) :
    r ≠ s.t ∧ IsMulCommutative (core r H) := by
  subst hH
  cases hK
  obtain ⟨g,hg,m,hm,mv⟩ := h
  exact abelianAt s ito cdps36 only pr ⟨_,hg,m,hm,mv⟩

end Setting
end

/-! ## Axioms -/

/-- info: 'Challenge.stabilizer_sylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stabilizer_sylow

/-- info: 'Challenge.restricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restricted

/-- info: 'Challenge.outside_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outside_quotient

/-- info: 'Challenge.nonneighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonneighbor

/-- info: 'Challenge.neighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neighbors

/-- info: 'Challenge.neighbors_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neighbors_example

/-- info: 'Challenge.setting_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms setting_exists

/-- info: 'Challenge.Setting.universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Setting.universal

/-- info: 'Challenge.Setting.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Setting.active

/-- info: 'Challenge.Setting.scalar_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Setting.scalar_subgroup

/-- info: 'Challenge.Setting.abelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Setting.abelian

end Challenge
