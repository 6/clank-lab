import LewisFitting.Restrictions
import LewisFitting.Induce

/- Degree and stabilizer arguments for arbitrary X. -/
namespace Lewis
variable {X Y A B : Type} [Group X] [Group Y] [AddCommGroup A] [AddCommGroup B]
  {a b : ℕ}

/-- Itô's theorem in coordinates. -/
theorem itoDegrees [HasIto] (X : Type) [Group X] [Finite X] [Group.IsSolvable X] (p : ℕ)
    (hp : p.Prime) (none : ∀ d, degree X d → ¬p ∣ d) :
    ∃ P : Sylow p X, (P : Subgroup X).Normal ∧ abel (P : Subgroup X) := by
  obtain ⟨P,n,c⟩ := HasIto.out X p hp (fun V _ _ _ ρ h => none _ (coordinates h rfl))
  exact ⟨P,n,fun x hx y hy => congrArg Subtype.val
    (isMulCommutative_iff.mp c ⟨x,hx⟩ ⟨y,hy⟩)⟩

def Inertia (X : Type) [Group X] (a : ℕ) (C : Subgroup Y) : Prop :=
  ∃ d, a ∣ C.index * d ∧ degree X (C.index * d) ∧
    ∀ k, degree C k → degree X (C.index * d * k)

def Good (b : ℕ) (C : Subgroup Y) : Prop :=
  ∃ S : Sylow b Y, (S : Subgroup Y) ≤ C ∧
    C ≤ Subgroup.normalizer (S : Set Y) ∧ abel (S : Subgroup Y)

theorem liftSylow [Finite Y] [Fact b.Prime] {C : Subgroup Y}
    (P : Sylow b C) (nd : ¬ b ∣ C.index) :
    ∃ S : Sylow b Y, (S : Subgroup Y) = (P : Subgroup C).map C.subtype := by
  refine ⟨(P.isPGroup'.map C.subtype).toSylow ?_,rfl⟩
  rw [Subgroup.index_map_subtype]
  exact Nat.Prime.not_dvd_mul Fact.out P.not_dvd_index nd

theorem Good.of_inertia [HasIto] [Finite Y] [Group.IsSolvable Y] (m : miss X a b) {C : Subgroup Y}
    (h : Inertia X a C) : Good b C := by
  obtain ⟨d,ha,base,deg⟩ := h
  let : Fact b.Prime := ⟨m.2.1.1⟩
  have nd : ¬ b ∣ C.index := by
    intro hb
    have bd : b ∣ C.index*d := dvd_mul_of_dvd_left hb _
    exact m.2.2.2 ⟨_,base,((Nat.coprime_primes m.1.1 m.2.1.1).mpr m.2.2.1).mul_dvd_of_dvd_of_dvd ha bd⟩
  obtain ⟨P,pn,pa⟩ := itoDegrees C b m.2.1.1
    (fun k hk h => m.2.2.2 ⟨_,deg k hk,mul_dvd_mul ha h⟩)
  obtain ⟨S,eq⟩ := liftSylow P nd
  refine ⟨S, by rw [eq]; exact Subgroup.map_subtype_le _,?_,by rw [eq]; exact abelMap pa _⟩
  change C ≤ Subgroup.normalizer ((S : Subgroup Y) : Set Y)
  rw [eq]
  intro g hg
  exact Subgroup.le_normalizer_map (H := (P : Subgroup C)) C.subtype
    (Subgroup.mem_map.mpr ⟨⟨g,hg⟩,by rw [Subgroup.normalizer_eq_top]; trivial,rfl⟩)

def stab (ρ : Y →* AutA A) (x : A) : Subgroup Y where
  carrier := {g | ρ g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change ρ (g*h) x = x
    rw [map_mul,LinearEquiv.mul_apply,show ρ h x = x from hh]; exact hg
  inv_mem' := by
    intro g hg
    change ρ g⁻¹ x = x
    apply (ρ g).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    exact Eq.symm hg

theorem index_of_moving [Finite Y] (p : a.Prime) {V C : Subgroup Y} [V.Normal]
    (pv : IsPGroup a V) (move : ¬ V ≤ C) : a ∣ C.index := by
  let : Fact a.Prime := ⟨p⟩
  by_contra nd
  obtain ⟨S,eq⟩ := liftSylow (Classical.arbitrary (Sylow a C)) nd
  apply move
  apply le_trans (pv.le_sylow_of_normal S)
  rw [eq]
  exact Subgroup.map_subtype_le _

variable [Finite X]

/-- A split module with its concrete stabilizer degrees.
The degree assertion is independent of b. -/
structure SplitData (X : Type) [Group X] (V : Subgroup (up X))
    (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  ρ : up X →* AutA A
  τ : up X →* AutA B
  faith : ρ.ker ⊓ τ.ker = ⊥
  size : Nat.card A ∣ Nat.card (fit X)
  moved : ∀ x : A, x ≠ 0 → ¬ V ≤ stab ρ x
  fixed : V ≤ τ.ker
  deg : ∀ x w k, degree (stab ρ x ⊓ stab τ w : Subgroup (up X)) k →
    degree X ((stab ρ x ⊓ stab τ w : Subgroup (up X)).index * k)
  orbit : ∀ x w, degree X (stab ρ x ⊓ stab τ w : Subgroup (up X)).index

theorem SplitData.combined [HasIto] [Group.IsSolvable X] {V : Subgroup (up X)} [V.Normal]
    (d : SplitData X V A B) (m : miss X a b) (pv : IsPGroup a V) : Combined d.ρ d.τ b := by
  intro x hx w
  let C := stab d.ρ x ⊓ stab d.τ w
  have ha := index_of_moving (C := C) m.1.1 pv (fun le => d.moved x hx (le.trans inf_le_left))
  have i : Inertia X a C := ⟨1,by rw [mul_one]; exact ha,by rw [mul_one]; exact d.orbit x w,
    by rw [mul_one]; exact d.deg x w⟩
  obtain ⟨S,sub,norm,_⟩ := Good.of_inertia m i
  exact ⟨S,fun _ h => sub h,fun _ hh hw => norm ⟨hh,hw⟩⟩

theorem restrictionI [HasIto] [HasCDPS36] [Group.IsSolvable X] {V : Subgroup (up X)} [V.Normal]
    [Finite A] [Nontrivial A] (d : SplitData X V A B)
    (m : miss X a b) (pv : IsPGroup a V) (hb : b ∣ Nat.card (up X)) :
    ¬ deep X b ∧ ¬ divides (derivedSeries (up X) 2) b :=
  restrictionIAction m.2.1.1 hb d.faith (d.combined m pv)

/-- The W-dual action of the complement, with degree information only
at nonzero points. No normal Sylow hypothesis on their stabilizers. -/
structure CentralData (X : Type) [Group X] (a : ℕ)
    (D : Subgroup X) (A : Type) [AddCommGroup A] where
  onto : Function.Surjective ((proj X).comp D.subtype)
  ρ : D →* AutA A
  exponent : ∀ x : A, a • x = 0
  inertia : ∀ x : A, x ≠ 0 → Inertia X a (stab ρ x)

theorem restrictionII [HasIto] [HasCDPS36] [Group.IsSolvable X] {D : Subgroup X}
    [Finite A] [Nontrivial A] (d : CentralData X a D A) (m : miss X a b) :
    ¬ deep X b ∧ ∀ S : Sylow b (up X), abel (S : Subgroup (up X)) := by
  let : Fact b.Prime := ⟨m.2.1.1⟩
  have all (x : A) (hx : x ≠ 0) := Good.of_inertia m (d.inertia x hx)
  constructor
  · apply restrictionIIAction m.1.1 m.2.1.1 m.2.2.1 d.exponent (ρ := d.ρ) _ d.onto
    intro x hx
    obtain ⟨S,h,n,_⟩ := all x hx
    exact ⟨S,fun _ hg => h hg,fun _ hg => n hg⟩
  · obtain ⟨x,hx⟩ := exists_ne (0 : A)
    obtain ⟨S,_,_,h⟩ := all x hx
    exact abelQuot (P := S) h d.onto

omit [Finite X] in
theorem cardSup (M N : Subgroup X) [M.Normal] :
    Nat.card (M ⊔ N : Subgroup X) ∣ Nat.card N * Nat.card M := by
  have h := (M.subgroupOf (M ⊔ N)).index_mul_card
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (show M ≤ M ⊔ N from le_sup_left)).toEquiv] at h
  change M.relIndex (M ⊔ N) * Nat.card M = _ at h
  rw [Subgroup.relIndex_sup_left] at h
  rw [← h]
  exact mul_dvd_mul (Subgroup.relIndex_dvd_card M N) (dvd_refl _)

theorem fitPrime (h : divides (fit X) a) :
    ∃ V : Subgroup X, V.Normal ∧ IsPGroup a V ∧ V ≠ ⊥ := by
  let : Fact a.Prime := ⟨h.1⟩
  let ns := {M : Subgroup X | M.Normal ∧ Group.IsNilpotent M}
  have find (s : Set (Subgroup X)) : s ⊆ ns → a ∣ Nat.card (sSup s : Subgroup X) →
      ∃ M ∈ s, a ∣ Nat.card M := by
    induction s, Set.toFinite s using Set.Finite.induction_on with
    | empty => simp [h.1.not_dvd_one]
    | @insert M s _ _ ih =>
      intro sub d
      rw [sSup_insert] at d
      have : M.Normal := (sub (Set.mem_insert _ _)).1
      rcases h.1.dvd_mul.mp (dvd_trans d (cardSup M (sSup s))) with e|e
      · obtain ⟨N,hn,u⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) sub) e
        exact ⟨N,Set.mem_insert_of_mem _ hn,u⟩
      · exact ⟨M,Set.mem_insert _ _,e⟩
  obtain ⟨M,⟨mn,mnil⟩,d⟩ := find ns (Set.Subset.refl _) h.2
  let P : Sylow a M := Classical.arbitrary _
  have : (P : Subgroup M).Characteristic := P.characteristic_of_normal inferInstance
  exact ⟨_,inferInstanceAs (((P : Subgroup M).map M.subtype).Normal),P.isPGroup'.map M.subtype,
    fun eq => P.ne_bot_of_dvd_card d ((Subgroup.map_eq_bot_iff_of_injective _
      M.subtype_injective).mp eq)⟩

omit [Finite X] in
theorem upDiv (h : divides (up X) a) : divides X a :=
  ⟨h.1,dvd_trans h.2 (fit X).index_dvd_card⟩

omit [Finite X] in
theorem primeEither (h : divides X a) (n : ¬ divides (fit X) a) : divides (up X) a := by
  have d := h.2
  rw [← (fit X).index_mul_card] at d
  exact ⟨h.1,(h.1.dvd_mul.mp d).resolve_right (fun t => n ⟨h.1,t⟩)⟩

theorem deepDiv (p : b.Prime) (h : deep X b) : divides (second X) b := by
  rcases h with ⟨_,d⟩|⟨g,ord,x,_,ne⟩
  · exact ⟨p,dvd_trans d (Subgroup.card_subgroup_dvd_card _)⟩
  · let : Fact b.Prime := ⟨p⟩
    obtain ⟨P,hp⟩ := pElement p ord
    refine ⟨p,by_contradiction fun n => ?_⟩
    have e := MonoidHom.mem_ker.mp (noImage (f := MonoidHom.id _) n P hp)
    change g = 1 at e
    exact ne (by rw [e,one_mul,mul_one])

def SplitSupply (X : Type) [Group X] : Prop :=
  ∀ a : ℕ, a.Prime → ∀ V : Subgroup (up X), V.Normal → IsPGroup a V → V ≠ ⊥ →
    ∃ (A B : Type) (_ : AddCommGroup A) (_ : AddCommGroup B) (_ : Finite A) (_ : Nontrivial A),
      Nonempty (SplitData X V A B)

def CentralSupply (X : Type) [Group X] : Prop :=
  ∀ a, vertex X a → ¬ divides (up X) a →
    ∃ (D : Subgroup X) (A : Type) (_ : AddCommGroup A) (_ : Finite A) (_ : Nontrivial A),
      Nonempty (CentralData X a D A)

theorem low [HasIto] [HasCDPS36] [Group.IsSolvable X] (split : SplitSupply X) (central : CentralSupply X)
    (v s : ℕ) (hv : deep X v) (m : miss X v s) : middle X s := by
  have vh := upDiv (deepDiv m.1.1 hv)
  have sm := reverseMiss X m
  have sh : divides (up X) s := by
    by_contra no
    obtain ⟨D,A,_,_,_,⟨d⟩⟩ := central s sm.1 no
    exact (restrictionII d sm).1 hv
  have out : ¬ divides (fit (up X)) s := by
    intro hs
    obtain ⟨V,n,p,ne⟩ := fitPrime hs
    obtain ⟨A,B,_,_,_,_,⟨d⟩⟩ := split s hs.1 V n p ne
    exact (restrictionI d sm p vh.2).1 hv
  exact ⟨primeEither sh out,out⟩

omit [Finite X] in
theorem inflate {f : X →* Y} (hf : Function.Surjective f) {d : ℕ}
    (h : degree Y d) : degree X d := by
  obtain ⟨ρ,hirr⟩ := h
  let σ : Representation ℂ X (Fin d → ℂ) := ρ.comp f
  let e : Subrepresentation ρ ≃o Subrepresentation σ := {
    toFun := fun U => ⟨U.toSubmodule,fun x => U.apply_mem_toSubmodule (f x)⟩
    invFun := fun U => ⟨U.toSubmodule,by
      intro y
      obtain ⟨x,rfl⟩ := hf y
      exact U.apply_mem_toSubmodule x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by intro _ _; rfl }
  exact ⟨σ,e.isSimpleOrder_iff.mp hirr⟩

omit [Finite X] in
theorem vertexUp (h : vertex (up X) a) : vertex X a := by
  obtain ⟨p,d,h,k⟩ := h
  exact ⟨p,d,inflate (QuotientGroup.mk'_surjective (fit X)) h,k⟩

omit [Finite X] in
theorem noEdgeUp (h : ¬edge X a b) : ¬edge (up X) a b := by
  rintro ⟨d,dh,dvd⟩
  exact h ⟨d,inflate (QuotientGroup.mk'_surjective (fit X)) dh,dvd⟩

theorem vertexOfUp [HasIto] [Group.IsSolvable X] (h : divides (up X) a) : vertex X a := by
  let : Fact a.Prime := ⟨h.1⟩
  refine ⟨h.1,?_⟩
  by_contra no
  obtain ⟨P,n,_⟩ := itoDegrees X a h.1 (fun d hd dvd => no ⟨d,hd,dvd⟩)
  have le : (P : Subgroup X) ≤ fit X :=
    le_sSup (s := {N : Subgroup X | N.Normal ∧ Group.IsNilpotent N})
      (a := (P : Subgroup X)) ⟨n,P.isPGroup'.isNilpotent⟩
  exact P.not_dvd_index (dvd_trans h.2 (Subgroup.index_dvd_of_le le))

omit [Finite X] in
theorem SplitData.nine [Finite A] {V : Subgroup (up X)}
    (d : SplitData X V A B) (p : a.Prime) (pv : IsPGroup a V)
    (card : Nat.card A = 9) : a = 2 := by
  let : Fact a.Prime := ⟨p⟩
  let : MulAction V A := {
    smul := fun g x => d.ρ g.val x
    one_smul := by intro x; change d.ρ 1 x = x; rw [map_one]; rfl
    mul_smul := by
      intro g h x
      change d.ρ (g.val*h.val) x = d.ρ g.val (d.ρ h.val x)
      rw [map_mul]; rfl }
  have one : Nat.card (MulAction.fixedPoints V A) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨0,fun g => map_zero (d.ρ g.val)⟩,fun x => Subtype.ext ?_⟩
    by_contra ne
    exact d.moved x.val ne (fun g hg => x.property ⟨g,hg⟩)
  have m := pv.card_modEq_card_fixedPoints A
  rw [one,card] at m
  have dvd : a ∣ 2 ^ 3 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 9)).mp m.symm
  exact (Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp (p.dvd_of_dvd_pow dvd)

end Lewis
