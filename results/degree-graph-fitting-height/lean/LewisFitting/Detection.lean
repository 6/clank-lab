import LewisFitting.Conclusion

/- Produce a bottom witness for each active q. -/
namespace Lewis
open scoped commutatorElement
variable {H G A : Type} [Group H] [Group G] [AddCommGroup A] {r t y z : ℕ}

theorem nilOfOtherCentral [Finite H] (t : ℕ)
    (h : ∀ r, r.Prime → r ≠ t → ∀ S : Sylow r H, (S : Subgroup H) ≤ Subgroup.center H) :
    Group.IsNilpotent H := by
  apply (Group.isNilpotent_of_finite_tfae.out 4 1).mp
  intro p hp P
  by_cases ne : p ≠ t
  · exact Subgroup.normal_of_le_center (h p hp.out ne P)
  have := not_ne_iff.mp ne
  subst p
  apply Subgroup.normalizer_eq_top_iff.mp
  apply Subgroup.index_eq_one.mp
  by_contra bad
  obtain ⟨r,pr,d⟩ := Nat.exists_prime_and_dvd bad
  by_cases e : r = t
  · subst r
    exact P.not_dvd_index (dvd_trans d (Subgroup.index_dvd_of_le Subgroup.le_normalizer))
  let : Fact r.Prime := ⟨pr⟩
  let S := Classical.arbitrary (Sylow r H)
  exact S.not_dvd_index (dvd_trans d (Subgroup.index_dvd_of_le
    ((h r pr e S).trans (Subgroup.center_le_normalizer _))))

theorem detects [Finite H] (pt : t.Prime) {T : Subgroup (up H)} [T.Normal]
    (ht : IsPGroup t T) {x : H} (mem : proj H x ∈ T) (ne : proj H x ≠ 1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ t ∧ ∃ R : Subgroup H, R.Normal ∧ IsPGroup r R ∧
      ∃ a ∈ R, x*a ≠ a*x := by
  by_contra! none
  let N := Subgroup.normalClosure ({x} : Set H)
  have sub : N ≤ T.comap (proj H) := Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr mem)
  have nil : Group.IsNilpotent N := by
    apply nilOfOtherCentral t
    intro r pr rt S
    let : Fact r.Prime := ⟨pr⟩
    let : Fact t.Prime := ⟨pt⟩
    let P := (S : Subgroup N).map N.subtype
    have pp : IsPGroup r P := S.isPGroup'.map _
    have inc : P.map (proj H) ≤ T := by
      rintro _ ⟨_,⟨a,_,rfl⟩,rfl⟩
      exact sub a.property
    have dis := IsPGroup.disjoint_of_ne r t rt _ _ (pp.map (proj H)) ht
    have le : P ≤ fit H := by
      have bot : P.map (proj H) = ⊥ := eq_bot_iff.mpr (fun _ ha => dis.le_bot ⟨ha,inc ha⟩)
      simpa [proj] using (Subgroup.map_eq_bot_iff P).mp bot
    obtain ⟨D,hd⟩ := (pp.comap_of_injective (fit H).subtype (fit H).subtype_injective).exists_le_sylow
    have : (D : Subgroup (fit H)).Characteristic := D.characteristic_of_normal inferInstance
    let R := (D : Subgroup (fit H)).map (fit H).subtype
    have nr : R.Normal := by unfold R; infer_instance
    have incl : P ≤ R := fun a ha =>
      Subgroup.mem_map.mpr ⟨⟨a,le ha⟩,hd ha,rfl⟩
    have cen : N ≤ Subgroup.centralizer (R : Set H) := by
      apply Subgroup.normalClosure_le_normal
      exact Set.singleton_subset_iff.mpr (Subgroup.mem_centralizer_iff.mpr
        (fun a ha => (none r pr rt R nr (D.isPGroup'.map _) a ha).symm))
    intro a ha
    apply Subgroup.mem_center_iff.mpr
    exact fun b => Subtype.ext (Subgroup.mem_centralizer_iff.mp (cen b.property) a.val
      (incl (Subgroup.mem_map.mpr ⟨a,ha,rfl⟩))).symm
  have f : N ≤ fit H := le_sSup
    (s := {M : Subgroup H | M.Normal ∧ Group.IsNilpotent M}) (a := N) ⟨inferInstance,nil⟩
  exact ne (QuotientGroup.eq_one_iff _ |>.mpr
    (f (Subgroup.subset_normalClosure (Set.mem_singleton x))))

theorem liftDerived [Finite H] {K : Type} [Group K] [Finite K] {f : H →* K}
    (surj : Function.Surjective f) (pt : t.Prime) {a : K}
    (mem : a ∈ derivedSeries K 2) (pow : ∃ n : ℕ, a^(t^n) = 1) :
    ∃ x ∈ derivedSeries H 2, f x = a ∧ ∃ n : ℕ, x^(t^n) = 1 := by
  let : Fact t.Prime := ⟨pt⟩
  let D := derivedSeries H 2
  let E := derivedSeries K 2
  let d := (f.comp D.subtype).codRestrict E (fun y =>
    map_derivedSeries_le_derivedSeries f 2 (Subgroup.mem_map.mpr ⟨_,y.property,rfl⟩))
  have onto : Function.Surjective d := by
    intro y
    obtain ⟨x,hx,eq⟩ := Subgroup.mem_map.mp
      (show y.val ∈ D.map f by unfold D; rw [map_derivedSeries_eq surj]; exact y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  obtain ⟨n,hn⟩ := pow
  obtain ⟨U,hu⟩ := pElement (g := (⟨a,mem⟩ : E)) pt ⟨n,Subtype.ext hn⟩
  obtain ⟨S,rfl⟩ := Sylow.mapSurjective_surjective onto t U
  obtain ⟨x,hx,e⟩ := Subgroup.mem_map.mp (show (⟨a,mem⟩ : E) ∈ (S : Subgroup D).map d from hu)
  obtain ⟨m,hm⟩ := S.isPGroup' ⟨x,hx⟩
  exact ⟨x,x.property,congrArg Subtype.val e,m,congrArg (fun y : (S : Subgroup D) => y.val.val) hm⟩

theorem Summand.commutator [Finite H] (d : Summand H A t) (m : d.derivedMoves) {q : H}
    (ne : proj H q ∉ d.ρ.ker) :
    ∃ g ∈ fit H, ⁅q,g⁆ ∈ d.T ∧ ⁅q,g⁆ ∈ derivedSeries H 2 ∧ ⁅q,g⁆ ≠ 1 := by
  have : Fact t.Prime := ⟨d.prime⟩
  obtain ⟨w,nw⟩ : ∃ w, d.ρ (proj H q) w ≠ w := by
    by_contra! none
    exact ne (LinearEquiv.ext none)
  obtain ⟨g,hg,e⟩ := d.coversTwo m (Multiplicative.ofAdd w)
  have le : d.T ≤ fit H := le_sSup
    (s := {M : Subgroup H | M.Normal ∧ Group.IsNilpotent M}) (a := d.T)
    ⟨d.normal,d.primary.isNilpotent⟩
  refine ⟨g,le g.property,Subgroup.commutator_le_right ⊤ _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) g.property),
    Subgroup.commutator_le_right ⊤ _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hg),?_⟩
  intro eq
  have conj : MulAut.conjNormal q g = g := Subtype.ext
    (mul_inv_eq_one.mp (show q*g.val*q⁻¹*g.val⁻¹ = 1 from eq))
  have a := d.equiv q g
  rw [conj,e] at a
  exact nw a.symm

theorem bottomWitness [Finite G] (d : Summand (second G) A t) (m : d.derivedMoves)
    (k : YQ (second G) y z) (ne : proj (second G) k.q ∉ d.ρ.ker) :
    ∃ r, ∃ b : Bottom G r t, ∃ g ∈ fit (second G), proj (up G) b.x = ⁅k.q,g⁆ := by
  obtain ⟨g,hg,inT,der,ntr⟩ := d.commutator m ne
  obtain ⟨n,hn⟩ := d.primary ⟨_,inT⟩
  obtain ⟨x,hx,eq,pow⟩ := liftDerived (QuotientGroup.mk'_surjective (fit (up G)))
    d.prime der ⟨n,congrArg Subtype.val hn⟩
  have e : proj (up G) x = ⁅k.q,g⁆ := eq
  obtain ⟨r,pr,rt,R,nR,pR,a,ha,mv⟩ := detects d.prime d.primary
    (show proj (up G) x ∈ d.T from e.symm ▸ inT) (by rw [e]; exact ntr)
  exact ⟨r,⟨R,nR,pr,pR,rt,x,hx,pow,a,ha,mv⟩,g,hg,e⟩

theorem enlarge [Finite H] {R : Subgroup H} [R.Normal] (pr : r.Prime) (hr : IsPGroup r R) :
    ∃ P : Subgroup H, P.Normal ∧ IsPGroup r P ∧ R ≤ P ∧
      (abel P → fit H ≤ Subgroup.centralizer (P : Set H)) := by
  let : Fact r.Prime := ⟨pr⟩
  have le : R ≤ fit H := le_sSup
    (s := {M : Subgroup H | M.Normal ∧ Group.IsNilpotent M}) (a := R)
    ⟨inferInstance,hr.isNilpotent⟩
  obtain ⟨D,hd⟩ := (hr.comap_of_injective (fit H).subtype (fit H).subtype_injective).exists_le_sylow
  have : (D : Subgroup (fit H)).Characteristic := D.characteristic_of_normal inferInstance
  let P := (D : Subgroup (fit H)).map (fit H).subtype
  refine ⟨P,by unfold P; infer_instance,D.isPGroup'.map _,fun a ha =>
    Subgroup.mem_map.mpr ⟨⟨a,le ha⟩,hd ha,rfl⟩,fun ab => ?_⟩
  let C := (Subgroup.centralizer (P : Set H)).comap (fit H).subtype
  have top : C = ⊤ := by
    apply Subgroup.index_eq_one.mp
    by_contra bad
    obtain ⟨s,ps,d⟩ := Nat.exists_prime_and_dvd bad
    by_cases e : s = r
    · subst s
      have sub : (D : Subgroup (fit H)) ≤ C := fun a ha => Subgroup.mem_centralizer_iff.mpr
        (fun x hx => ab _ hx _ (Subgroup.mem_map.mpr ⟨a,ha,rfl⟩))
      exact D.not_dvd_index (d.trans (Subgroup.index_dvd_of_le sub))
    let : Fact s.Prime := ⟨ps⟩
    let S := Classical.arbitrary (Sylow s (fit H))
    have sub : (S : Subgroup (fit H)) ≤ C := by
      intro a ha
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := D.isPGroup' ⟨x,hx⟩
      obtain ⟨j,hj⟩ := S.isPGroup' ⟨a,ha⟩
      have cop := (((Nat.coprime_primes pr ps).mpr (Ne.symm e)).pow i j).of_dvd_left
        (orderOf_dvd_of_pow_eq_one (show x^(r^i) = 1 from congrArg Subtype.val hi))
      exact congrArg Subtype.val (Group.IsNilpotent.commute_of_orderOf_coprime (cop.of_dvd_right
        (orderOf_dvd_of_pow_eq_one (show a^(s^j) = 1 from congrArg Subtype.val hj)))).eq
    exact S.not_dvd_index (d.trans (Subgroup.index_dvd_of_le sub))
  exact fun x hx => show (⟨x,hx⟩ : fit H) ∈ C by rw [top]; trivial

def WeightSupply (G : Type) [Group G] : Prop :=
  ∀ t y z, t.Prime → high G y → high G z → z ≠ t → y ≠ t → y ≠ z →
    ∀ k : YQ (second G) y z, ∀ r, ∀ b : Bottom G r t, abel b.R →
    fit (up G) ≤ Subgroup.centralizer (b.R : Set (up G)) →
    ∀ g ∈ fit (second G), proj (up G) b.x = ⁅k.q,g⁆ → Occurs b k

theorem detection [Finite G] (s : WeightSupply G)
    (d : Summand (second G) A t) (m : d.derivedMoves) : Detect d := by
  intro y z hy hz zt yt yz k ne
  obtain ⟨r,b,g,hg,e⟩ := bottomWitness d m k ne
  obtain ⟨P,nP,pP,inc,c⟩ := enlarge b.prime b.primary
  let a : Bottom G r t := { b with R := P, normal := nP, primary := pP, mem := inc b.mem }
  exact ⟨r,a,fun ab => s t y z d.prime hy hz zt yt yz k r a ab (c ab) g hg e⟩

end Lewis
