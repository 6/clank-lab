import LewisFitting.Scalar
import LewisFitting.Bottom

/- Identify the moving constituent twice by
irreducibility. Keep one fixed dimension and one fixed kernel. -/
namespace Lewis.Summand
variable {K A : Type} [Group K] [AddCommGroup A] {s t v : ℕ}
  (d : Summand K A t)

def Aligned : Prop :=
  ∀ v, d.onSummand v →
    ∃ (V : Subgroup (up K)) (_ : V.Normal) (_ : IsPGroup v V)
      (U B : Type) (_ : AddCommGroup U) (_ : AddCommGroup B) (_ : Finite U) (_ : Nontrivial U)
      (D : SplitData K V U B) (L : AddSubgroup U),
      L ≠ ⊥ ∧ (∀ g : up K, ∀ x ∈ L, D.ρ g x ∈ L) ∧
      Nat.card L = Nat.card A ∧ (∀ x ∈ L, t • x = 0) ∧
      ∀ g : up K, g ∈ d.ρ.ker ↔ ∀ x ∈ L, D.ρ g x = x

variable [Finite K] [Group.IsSolvable K] [Finite A]
theorem bridge [HasZsigmondy] [HasCDPS35] [HasCDPS36] [HasIto] (al : d.Aligned) (h : d.onSummand v) (gap : miss K v s)
    (hs : divides (up K) s) (st : s ≠ t) :
    s ≠ 2 ∧ 2 < d.n ∧ (∃ z, z ≠ t ∧ primitive t d.n z) ∧ d.sylowMoves s ∧
    ∀ z, primitive t d.n z → ∃ a : Upper K s z, ¬ a.Z ≤ d.ρ.ker := by
  obtain ⟨V,_,pv,U,B,_,_,_,_,D,L,ne,stable,size,exp,same⟩ := al _ h
  let : Fact s.Prime := ⟨hs.1⟩
  let : Finite D.ρ.range := Finite.of_surjective _ D.ρ.rangeRestrict_surjective
  have c := D.combined gap pv
  have div := c.div D.faith hs.2
  obtain ⟨p,pp,ex,alt⟩ := classify hs.1 div c.points
  obtain ⟨x,hx⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp ne
  have : Nontrivial L := ⟨x,0,hx⟩
  have pe : p = t := expUnique (A := L) pp d.prime
    (fun x => Subtype.ext (ex x.val)) (fun x => Subtype.ext (exp _ x.property))
  subst p
  rcases alt with ⟨e,f,_⟩|⟨F,_,_,_,⟨semi⟩⟩
  · exact (st (f.trans e.symm)).elim
  have full := (semi.irreducible L (by
    rintro ⟨_,g,rfl⟩ _ x hx
    exact stable g x hx)).resolve_left ne
  have eq : d.ρ.ker = D.ρ.ker := by
    ext g
    rw [same,full]
    exact ⟨fun h => LinearEquiv.ext (fun x => h x trivial),
      fun e x _ => by rw [MonoidHom.mem_ker.mp e]; rfl⟩
  have card : Nat.card U = t^d.n := by
    rw [full,AddSubgroup.card_top] at size
    exact size.trans d.card
  have hn : 0 < d.n := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,pow_zero] at card
    let : Fintype U := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card (α := U)] at card
    exact (Fintype.one_lt_card (α := U)).ne' card
  obtain ⟨sn,no,ar⟩ := semi.arithmetic d.prime card hs.1 div (imagePoints hs.1 c.points)
  obtain ⟨odd,big,pr⟩ := getPrimitive d.prime hs.1 st hn sn no
  refine ⟨odd,big,pr,⟨hs.1,?_⟩,?_⟩
  · let S := Classical.arbitrary (Sylow s (up K))
    obtain ⟨x,hx,nx⟩ := outside hs.1 div semi S
    refine ⟨_,S.isPGroup',fun le => nx ?_⟩
    rw [eq] at le
    rw [show D.ρ.rangeRestrict x = 1 from Subtype.ext (le hx)]
    exact semi.C.one_mem
  · intro z prim
    obtain ⟨Z,nz,k,m,a,fa⟩ := semi.lift card hn prim (ar z prim) hs.1 div D.faith c.trivial
    refine ⟨⟨Z,nz,k,?_,fa⟩,by simpa only [eq]⟩
    intro Y x hx nx
    obtain ⟨_,⟨g,hg,rfl⟩,ng⟩ := a (Y.mapSurjective (QuotientGroup.mk'_surjective (fit K))) x hx nx
    exact ⟨g,hg,ng⟩

end Lewis.Summand

namespace Lewis
variable {G A : Type} [Group G] [Finite G] [Group.IsSolvable G] [AddCommGroup A] [Finite A]
    {s t v z y : ℕ} (d : Summand (second G) A t)

omit [Finite A] in
theorem upGap [HasIto] (h : d.onSummand v) (gap : miss G v s) (hs : high G s) :
    miss (second G) v s := by
  have a := d.inFit h
  exact ⟨vertexOfUp ⟨a.1,dvd_trans a.2 (Subgroup.card_subgroup_dvd_card _)⟩,
    vertexOfUp hs.2.1,gap.2.2.1,noEdgeUp (noEdgeUp gap.2.2.2)⟩

theorem scalar [HasZsigmondy] [HasCDPS35] [HasCDPS36] [HasIto] (al : d.Aligned) (h : d.onSummand v) (gap : miss G v s)
    (hs : high G s) (st : s ≠ t) :
    ∃ z, z ≠ t ∧ d.onSummand z ∧ primitive t d.n z := by
  obtain ⟨_,_,⟨z,zt,pr⟩,_,lift⟩ := d.bridge al h (upGap d h gap hs) hs.2.1 st
  obtain ⟨a,m⟩ := lift z pr
  exact ⟨z,zt,⟨pr.1,a.Z,a.normal,IsPGroup.of_card (a.card.trans (pow_one z).symm),m⟩,pr⟩

theorem upperPair [HasZsigmondy] [HasCDPS35] [HasCDPS36] [HasIto] (al : d.Aligned) (m : d.derivedMoves)
    (split : SplitSupply G) (central : CentralSupply G) (next : SplitSupply (up G))
    (h : d.onSummand z) (pr : primitive t d.n z) (gap : miss G z y)
    (hy : high G y) (yt : y ≠ t) :
    z ≠ t ∧ y ≠ 2 ∧ z ≠ 2 ∧ high G z ∧
      ∃ a : Upper (second G) y z, ¬ a.Z ≤ d.ρ.ker ∧
        ∃ b : YQ (second G) y z, b.Q ≤ a.Z.comap (proj (second G)) ∧ proj (second G) b.q ≠ 1 := by
  obtain ⟨oy,big,_,sy,lift⟩ := d.bridge al h (upGap d h gap hy) hy.2.1 yt
  have zt : z ≠ t := by
    intro e
    have zero : t^d.n % z = 0 :=
      Nat.mod_eq_zero_of_dvd (by rw [e]; exact dvd_pow_self _ (by omega))
    exact Nat.zero_ne_one (zero.symm.trans pr.2.2.1)
  obtain ⟨g,hg,x,_,hx,move⟩ := d.liftSylowMove m sy
  have rev := reverseMiss G gap
  have mid := low split central y z (Or.inr ⟨g,hg,x,hx,move⟩) rev
  have hz := fourthLayerSylow d m next sy rev zt mid
  obtain ⟨a,ha⟩ := lift z pr
  exact ⟨zt,oy,(lt_trans big pr.2.1).ne',hz,a,ha,a.pair pr.1 gap.2.1.1 gap.2.2.1
    (fun hd => hz.2.2 ⟨pr.1,hd⟩) (fun hd => hy.2.2 ⟨gap.2.1.1,hd⟩)⟩

end Lewis
