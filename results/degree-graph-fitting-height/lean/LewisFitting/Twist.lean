import LewisFitting.Fitting
import LewisFitting.Pairs

/- Conjugacy of lifts of one fixed generator,
including conjugacy inside a line stabilizer. -/
namespace Lewis
variable {K : Type} [Group K] [Finite K] {z : ℕ}

omit [Finite K] in
theorem twin (pz : z.Prime) (no : ¬ z ∣ Nat.card (fit K)) (C : Subgroup K)
    {a b : K} (ha : a ∈ C) (hb : b ∈ C) (oa : a^z = 1) (ob : b^z = 1)
    (same : proj K a = proj K b) :
    ∃ g : fit K, g.val ∈ C ∧ g.val * a * g.val⁻¹ = b := by
  let : Fact z.Prime := ⟨pz⟩
  let D := fit K ⊓ C
  let U := Subgroup.zpowers (b,a)
  have pow : (b,a)^z = 1 := by rw [Prod.pow_def,oa,ob]; rfl
  obtain ⟨S,hs⟩ := pElement pz (g := (b,a)) ⟨1,by rwa [pow_one]⟩
  have prim : IsPGroup z U := S.isPGroup'.to_le (Subgroup.zpowers_le.mpr hs)
  have mem (u : U) (x : D) : u.val.1*x.val*u.val.2⁻¹ ∈ D := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp u.property
    rw [← hi,Prod.pow_def]
    refine ⟨?_,C.mul_mem (C.mul_mem (C.zpow_mem hb i) x.property.2) (C.inv_mem (C.zpow_mem ha i))⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change proj K (b^i*x.val*(a^i)⁻¹) = 1
    have e : proj K x.val = 1 := (QuotientGroup.eq_one_iff _).mpr x.property.1
    rw [map_mul,map_inv,map_mul,e,mul_one,map_zpow,map_zpow,same,mul_inv_cancel]
  let act : MulAction U D := {
    smul := fun u x => ⟨_,mem u x⟩
    one_smul := fun x => Subtype.ext (by change (1 : K)*x.val*1⁻¹ = _; simp)
    mul_smul := fun u v x => Subtype.ext (by
      change u.val.1*v.val.1*x.val*(u.val.2*v.val.2)⁻¹ =
        u.val.1*(v.val.1*x.val*v.val.2⁻¹)*u.val.2⁻¹
      simp [mul_assoc]) }
  have nd : ¬ z ∣ Nat.card D := fun e => no (dvd_trans e (Subgroup.card_dvd_of_le inf_le_left))
  obtain ⟨x,hx⟩ := prim.nonempty_fixed_point_of_prime_not_dvd_card D nd
  have eq : b*x.val*a⁻¹ = x.val :=
    congrArg Subtype.val (hx ⟨(b,a),Subgroup.mem_zpowers _⟩)
  refine ⟨⟨_,x.property.1⟩,x.property.2,?_⟩
  change x.val*a*x.val⁻¹ = b
  rw [← mul_inv_eq_iff_eq_mul.mp eq,mul_inv_cancel_right]

open scoped commutatorElement

theorem liftIn (pz : z.Prime) (no : ¬ z ∣ Nat.card (fit K)) {Z : Subgroup (up K)}
    [Z.Normal] (e : Nat.card Z = z) {q : K} (hq : proj K q ∈ Z) (S : Sylow z K) :
    ∃ a ∈ S, a^z = (1 : K) ∧ proj K a = proj K q := by
  let : Fact z.Prime := ⟨pz⟩
  have primary : IsPGroup z Z := IsPGroup.of_card (e.trans (pow_one z).symm)
  obtain ⟨a,ha,h⟩ := Subgroup.mem_map.mp
    (primary.le_sylow_of_normal (S.mapSurjective (QuotientGroup.mk'_surjective (fit K))) hq)
  change proj K a = proj K q at h
  have u : a^z ∈ fit K := by
    apply (QuotientGroup.eq_one_iff _).mp
    change proj K (a^z) = 1
    rw [map_pow,h,← e]
    exact congrArg Subtype.val (show (⟨_,hq⟩ : Z)^Nat.card Z = 1 from pow_card_eq_one')
  obtain ⟨n,hn⟩ := S.isPGroup' ⟨a,ha⟩
  have hz : (a^z)^(z^n) = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,show a^(z^n) = 1 from congrArg Subtype.val hn,one_pow]
  have cop := (pz.coprime_iff_not_dvd.mpr no).pow_left n
  have h1 : (a^z)^Nat.card (fit K) = 1 :=
    congrArg Subtype.val (show (⟨_,u⟩ : fit K)^Nat.card (fit K) = 1 from pow_card_eq_one')
  exact ⟨a,ha,orderOf_eq_one_iff.mp ((cop.of_dvd_left (orderOf_dvd_of_pow_eq_one hz)).eq_one_of_dvd
    (orderOf_dvd_of_pow_eq_one h1)),h⟩

omit [Finite K] in
theorem changeLift (pz : z.Prime) (no : ¬ z ∣ Nat.card (fit K)) (C : Subgroup K)
    {q b : K} (oq : q^z = 1) (ob : b^z = 1) (same : proj K q = proj K b)
    (h : ∃ g ∈ fit K, ⁅q,g⁆ ∉ C) : ∃ g ∈ fit K, ⁅b,g⁆ ∉ C := by
  obtain ⟨a,_,eq⟩ := twin pz no ⊤ (Subgroup.mem_top q) (Subgroup.mem_top b) oq ob same
  obtain ⟨g,hg,out⟩ := h
  by_contra! all
  apply out
  have k := C.mul_mem (C.inv_mem (all _ ((fit K).inv_mem a.property)))
    (all _ ((fit K).mul_mem hg ((fit K).inv_mem a.property)))
  rw [← eq] at k
  convert k using 1
  simp only [commutatorElement_def]
  group

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {t y : ℕ}

theorem orbitFromLifts (pt : t.Prime) (pz : z.Prime) (no : ¬ z ∣ Nat.card (fit K))
    {Z : Subgroup (up K)} [Z.Normal] (e : Nat.card Z = z)
    {q : K} (hq : proj K q ∈ Z) (oq : q^z = 1)
    (π : K →* (V ≃ₗ[F] V)) {x : V} (nx : x ≠ 0)
    (mv : ∃ g ∈ fit K, π ⁅q,g⁆ x ≠ x)
    (both : ∀ g ∈ fit K,
      (∃ S : Sylow z K, (S : Subgroup K) ≤ lineStab π x ⊓ lineStab π (π g x)) ∨ ratio t y) :
    movedOrbit t y := by
  let : MulAction (fit K) K := {
    smul := fun g c => g.val*c*g.val⁻¹
    one_smul := fun c => by change (1 : K)*c*1⁻¹ = c; simp
    mul_smul := fun a b c => by
      change a.val*b.val*c*(a.val*b.val)⁻¹ = a.val*(b.val*c*b.val⁻¹)*a.val⁻¹
      simp [mul_assoc] }
  let l : Line t z (fit K) K F V := {
    cop := pz.coprime_iff_not_dvd.mpr no
    π := π.comp (fit K).subtype
    x := x
    nz := nx
    inc := fun c w => c^z = 1 ∧ proj K c = proj K q ∧ c ∈ lineStab π w
    transport := by
      rintro g c ⟨oc,ec,a,na,h⟩
      change π c (π g.val x) = a • π g.val x at h
      have one : proj K g.val = 1 := (QuotientGroup.eq_one_iff _).mpr g.property
      change (g.val⁻¹*c*(g.val⁻¹)⁻¹)^z = 1 ∧ _
      refine ⟨by rw [← MulAut.conj_apply,← map_pow,oc,map_one],?_,a,na,?_⟩
      · change proj K (g.val⁻¹*c*(g.val⁻¹)⁻¹) = _
        rw [inv_inv,map_mul,map_mul,map_inv,one,ec,inv_one,one_mul,mul_one]
      · change π (g.val⁻¹*c*(g.val⁻¹)⁻¹) x = a • x
        rw [inv_inv,map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,h,map_smul,
          ← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
    conjugate := by
      rintro a b ⟨oa,ea,ha⟩ ⟨ob,eb,hb⟩
      exact twin pz no (lineStab π x) ha hb oa ob (ea.trans eb.symm)
    realize := by
      rintro c ⟨oc,ec,hc⟩
      obtain ⟨g,hg,ng⟩ := changeLift pz no (vectorStab π x) oq oc ec.symm mv
      refine ⟨MulAut.conjNormal c,π c,by rw [← map_pow,oc,map_one],hc,?_,?_,⟨_,hg⟩,ng⟩
      · intro g w
        change π (c*g.val*c⁻¹) (π c w) = π c (π g.val w)
        rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right,map_mul]; rfl
      · intro a eq
        change a.val*c*a.val⁻¹ = c at eq
        apply Subtype.ext
        rw [MulAut.conjNormal_apply,← mul_inv_eq_iff_eq_mul.mp eq,mul_inv_cancel_right] }
  apply assemble l pt
  intro g
  rcases both _ g.property with ⟨S,hS⟩|bad
  · obtain ⟨a,ha,oa,ea⟩ := liftIn pz no e hq S
    exact Or.inl ⟨a,⟨oa,ea,(hS ha).1⟩,oa,ea,(hS ha).2⟩
  · exact Or.inr bad

end Lewis
