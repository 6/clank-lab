import LewisFitting.Dual

/- Evaluate the original characters on a normal
Sylow factor. No matching of constituent lists is assumed. -/
namespace Lewis
variable {K M : Type} [Group K] [AddCommGroup M]

structure Realized (d : ModuleData K M) where
  ev : fit K →* StarGroup M
  separates : ∀ x : M, (∀ a, ev a (.ofAdd x) = 1) → x = 0
  conj : ∀ g : K, ∀ a, ∀ x : M, ev (MulAut.conjNormal g a) (.ofAdd x) =
    ev a (.ofAdd (d.ρ (proj K g)⁻¹ x))

variable {d : ModuleData K M} {L : AddSubgroup M} (e : Realized d)
    (s : Atom d.ρ L) {t : ℕ}

noncomputable def Realized.restrict (L : AddSubgroup M) : fit K →* StarGroup L where
  toFun a := (e.ev a).comp L.subtype.toMultiplicative
  map_one' := MonoidHom.ext (fun x => by simp)
  map_mul' a b := MonoidHom.ext (fun x => by simp)

theorem Realized.surj [Finite M] (L : AddSubgroup M) :
    Function.Surjective (e.restrict L) := by
  apply MonoidHom.range_eq_top.mp
  apply dualTop
  exact fun x hx => Subtype.ext (e.separates x.val (fun a => hx _ ⟨a,rfl⟩))

theorem dualExp (exp : ∀ x : L, t • x = 0) (f : StarGroup L) : f^t = 1 := by
  apply MonoidHom.ext
  intro x
  rw [MonoidHom.pow_apply,← map_pow,show x^t = 1 from congrArg Multiplicative.ofAdd (exp x.toAdd)]
  exact map_one _

theorem primaryPart [Finite K] {A : Type} [Group A] (pt : t.Prime) (p : IsPGroup t A)
    (f : fit K →* A) (sur : Function.Surjective f) :
    ∃ T : Subgroup K, T.Normal ∧ IsPGroup t T ∧
      ∃ sub : T ≤ fit K, Function.Surjective (f.comp (Subgroup.inclusion sub)) := by
  let : Fact t.Prime := ⟨pt⟩
  let S := Classical.arbitrary (Sylow t (fit K))
  have : (S : Subgroup (fit K)).Characteristic := S.characteristic_of_normal inferInstance
  let T := (S : Subgroup (fit K)).map (fit K).subtype
  refine ⟨T,inferInstanceAs (((S : Subgroup (fit K)).map (fit K).subtype).Normal),
    S.isPGroup'.map _,Subgroup.map_subtype_le _,?_⟩
  intro x
  have full := (S.mapSurjective sur).is_maximal' (p.to_subgroup ⊤) le_top
  obtain ⟨a,ha,eq⟩ := Subgroup.mem_map.mp
    (show x ∈ (S : Subgroup (fit K)).map f from
      (show x ∈ (S.mapSurjective sur : Subgroup A) by rw [← full]; trivial))
  exact ⟨⟨a.val,Subgroup.mem_map.mpr ⟨a,ha,rfl⟩⟩,eq⟩

include e s in
theorem atomQuotient [Finite K] [Finite M] (pt : t.Prime) (exp : ∀ x : L, t • x = 0) :
    ∃ q : Summand K (StarAdd L) t, Paired q d L := by
  have p : IsPGroup t (StarGroup L) :=
    fun f => ⟨1,by rw [pow_one]; exact dualExp exp f⟩
  obtain ⟨T,nT,pT,le,sur⟩ := primaryPart pt p _ (e.surj L)
  let f := (e.restrict L).comp (Subgroup.inclusion le)
  let π : T →* Multiplicative (StarAdd L) := {
    toFun := fun a => .ofAdd (.ofMul (f a))
    map_one' := congrArg (fun x => Multiplicative.ofAdd (Additive.ofMul x)) f.map_one
    map_mul' := fun x y => congrArg (fun u => Multiplicative.ofAdd (Additive.ofMul u)) (map_mul f x y)
  }
  let q : Summand K (StarAdd L) t := {
    prime := pt
    exp := fun x => congrArg Additive.ofMul (dualExp exp x.toMul)
    T := T
    normal := nT
    primary := pT
    π := π
    onto := fun y => by
      obtain ⟨x,hx⟩ := sur y.toAdd.toMul
      exact ⟨x,congrArg (fun a => Multiplicative.ofAdd (Additive.ofMul a)) hx⟩
    ρ := transpose s.2.1.act
    equiv := by
      intro g x
      apply Additive.toMul.injective
      apply MonoidHom.ext
      intro y
      exact e.conj g (Subgroup.inclusion le x) y.toAdd.val
    simple := by
      intro B st
      let i : StarGroup L ≃* Multiplicative (StarAdd L) := {
        toFun := fun a => .ofAdd (.ofMul a)
        invFun := fun x => x.toAdd.toMul
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
      }
      rcases s.dualSimple (B.comap i.toMonoidHom) (fun g f h => st g (i f) h) with z|z
      · left
        apply eq_bot_iff.mpr
        intro x hx
        have h : i.symm x ∈ B.comap i.toMonoidHom := hx
        rw [z,Subgroup.mem_bot] at h
        exact Subgroup.mem_bot.mpr (by rw [← i.apply_symm_apply x,h,map_one])
      · exact Or.inr (eq_top_iff.mpr fun x _ => show i.symm x ∈ B.comap i.toMonoidHom by rw [z]; trivial)
  }
  refine ⟨q,s,cardStar.symm,fun x hx => congrArg Subtype.val (exp ⟨x,hx⟩),?_⟩
  intro g
  change g ∈ (transpose s.2.1.act).ker ↔ _
  rw [transKer]
  exact ⟨fun h x hx => congrArg Subtype.val (DFunLike.congr_fun
    (show s.2.1.act g = 1 from h) (⟨x,hx⟩ : L)),
    fun h => LinearEquiv.ext (fun x => Subtype.ext (h _ x.property))⟩

include s in
theorem Atom.unipotent [Finite M] (pt : t.Prime) (exp : ∀ x : L, t • x = 0)
    {U : Subgroup (up K)} [U.Normal] (p : IsPGroup t U) :
    ∀ x ∈ L, ∀ g ∈ U, d.ρ g x = x := by
  let : Fact t.Prime := ⟨pt⟩
  have pos := (AddSubgroup.nontrivial_iff_ne_bot L).mpr s.1
  let : MulAction U L := {
    smul := fun g => s.2.1.act g.val
    one_smul := fun x => by change s.2.1.act 1 x = x; rw [map_one]; rfl
    mul_smul := fun a b x => by change s.2.1.act (a.val*b.val) x = _; rw [map_mul]; rfl
  }
  have dv : t ∣ Nat.card L := by
    have h : IsPGroup t (Multiplicative L) := fun x => ⟨1,by rw [pow_one]; exact exp x.toAdd⟩
    obtain ⟨n,e⟩ := IsPGroup.iff_card.mp h
    change Nat.card L = t^n at e
    cases n with
    | zero => rw [pow_zero] at e; exact (s.1 (AddSubgroup.card_eq_one.mp e)).elim
    | succ n => rw [e]; exact dvd_pow_self _ (by omega)
  obtain ⟨x,fix,ne⟩ := p.exists_fixed_point_of_prime_dvd_card_of_fixed_point L dv
    (a := 0) (fun g => map_zero (s.2.1.act g.val))
  have nonzero : x.val ∈ L ⊓ fixedBy d.ρ U := ⟨x.property,fun g hg =>
    congrArg Subtype.val (fix ⟨g,hg⟩)⟩
  have full := (s.2.2 (L ⊓ fixedBy d.ρ U) inf_le_left (fun g _ h =>
    ⟨s.2.1 g _ h.1,fixedStable _ _ g _ h.2⟩)).resolve_left
    (fun h => ne (Subtype.ext (show x.val = 0 by rw [h] at nonzero; exact nonzero).symm))
  exact fun _ hx => (inf_eq_left.mp full) hx

include e in
theorem Realized.compatible [Finite K] [Finite M] : Compatible K := by
  intro u v b
  have ne : proj K b.x ≠ 1 := by
    intro z
    have h : b.x ∈ fit K := (QuotientGroup.eq_one_iff _).mp z
    let : Fact v.Prime := ⟨b.pt⟩
    have sub : b.T ≤ fit K := le_sSup
      (s := {N : Subgroup K | N.Normal ∧ Group.IsNilpotent N})
      (a := b.T) ⟨b.nT,b.pT.isNilpotent⟩
    obtain ⟨i,hi⟩ := b.pow
    obtain ⟨j,hj⟩ := b.pT ⟨b.a,b.ha⟩
    let x : fit K := ⟨b.x,h⟩
    let a : fit K := ⟨b.a,sub b.ha⟩
    have cop := ((Nat.coprime_primes b.pu b.pt).mpr b.ut).pow i j
    have c : (orderOf x).Coprime (orderOf a) :=
      (cop.of_dvd_left (orderOf_dvd_of_pow_eq_one (Subtype.ext hi))).of_dvd_right
        (orderOf_dvd_of_pow_eq_one (Subtype.ext (congrArg (fun z : b.T => z.val) hj)))
    exact b.move (congrArg Subtype.val (Group.IsNilpotent.commute_of_orderOf_coprime c).eq)
  obtain ⟨L,s,x,hx,mv⟩ := d.separates ne
  obtain ⟨t,pt,exp⟩ := s.prime
  have : b.U.Normal := b.nU
  have ut : u ≠ t := by
    rintro rfl
    exact mv (s.unipotent pt exp b.pU x hx _ b.mem)
  obtain ⟨q,p⟩ := atomQuotient e s pt exp
  have f : Finite (StarAdd L) := Finite.of_injective _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative L) ℂ).some.injective
  have neq : proj K b.x ∉ q.ρ.ker := fun h => mv ((p.same _).mp h x hx)
  exact ⟨t,StarAdd L,_,f,q,ut,p.align d,neq⟩

def CharacterModule (K : Type) [Group K] :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Finite M) (d : ModuleData K M), Nonempty (Realized d)

theorem fromModules [HasIto] [HasCDPS36] [HasZsigmondy] [HasCDPS35] [Finite K] [Group.IsSolvable K]
    (g : CharacterModule K) (h : CharacterModule (up K)) (l : CharacterModule (second K))
    (c : CentralSupply K) (w : WeightSupply K) : Claim K := by
  obtain ⟨_,_,_,d,_⟩ := g
  obtain ⟨_,_,_,a,_⟩ := h
  obtain ⟨_,_,_,_,⟨e⟩⟩ := l
  exact conclusion d.split c a.split (select e.compatible w)

end Lewis
