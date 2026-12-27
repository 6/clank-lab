import LewisFitting.Characters

/- Work with the dual simple factor D₀, a quotient
of a normal t-subgroup. Its dual has the same dimension and kernel. -/
namespace Lewis
open scoped commutatorElement
variable {K A : Type} [Group K] [AddCommGroup A] {t u v : ℕ}

structure Summand (K : Type) [Group K] (A : Type) [AddCommGroup A] (t : ℕ) where
  prime : t.Prime
  exp : ∀ x : A, t • x = 0
  T : Subgroup K
  normal : T.Normal
  primary : IsPGroup t T
  π : T →* Multiplicative A
  onto : Function.Surjective π
  ρ : up K →* AutA A
  equiv : ∀ (g : K) (x : T),
    (π (@MulAut.conjNormal K _ T normal g x)).toAdd = ρ (proj K g) (π x).toAdd
  simple : ∀ B : Subgroup (Multiplicative A),
    (∀ g : up K, ∀ x ∈ B, Multiplicative.ofAdd (ρ g x.toAdd) ∈ B) → B = ⊥ ∨ B = ⊤

namespace Summand
variable (d : Summand K A t)
instance : d.T.Normal := d.normal

noncomputable def n (_ : Summand K A t) := Nat.log t (Nat.card A)
def onSummand (v : ℕ) :=
  v.Prime ∧ ∃ V : Subgroup (up K), V.Normal ∧ IsPGroup v V ∧ ¬ V ≤ d.ρ.ker

def derivedMoves := ¬ derivedSeries (up K) 1 ≤ d.ρ.ker

def covers (i : ℕ) : Prop := ∀ w, ∃ x : d.T, x.val ∈ derivedSeries K i ∧ d.π x = w

theorem move {V : Subgroup (up K)} (h : ¬ V ≤ d.ρ.ker) :
    ∃ g ∈ V, ∃ w, d.ρ g w ≠ w := by
  by_contra! none
  exact h (fun g hg => LinearEquiv.ext (none g hg))

theorem next (i : ℕ) (h : d.covers i) (m : d.derivedMoves) (hi : i ≤ 1) :
    d.covers (i+1) := by
  let D := derivedSeries K (i+1)
  let B := (D.subgroupOf d.T).map d.π
  have stable : ∀ g : up K, ∀ x ∈ B, Multiplicative.ofAdd (d.ρ g x.toAdd) ∈ B := by
    intro g x hx
    obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective (fit K) g
    obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hx
    refine Subgroup.mem_map.mpr ⟨MulAut.conjNormal k y,?_,?_⟩
    · exact (inferInstance : D.Normal).conj_mem _ hy _
    · exact d.equiv k y
  have full : B = ⊤ := by
    refine (d.simple B stable).resolve_left ?_
    intro bot
    obtain ⟨g,hg,w,ne⟩ := d.move m
    obtain ⟨k,hk,rfl⟩ := Subgroup.mem_map.mp (show g ∈ (derivedSeries K 1).map (proj K) by
      rw [map_derivedSeries_eq (QuotientGroup.mk'_surjective (fit K))]; exact hg)
    obtain ⟨x,hx,eq⟩ := h (Multiplicative.ofAdd w)
    have hk' : k ∈ derivedSeries K i := by
      interval_cases i
      · trivial
      · exact hk
    have hm : d.π (MulAut.conjNormal k x * x⁻¹) ∈ B :=
      Subgroup.mem_map.mpr ⟨_,Subgroup.commutator_mem_commutator hk' hx,rfl⟩
    rw [bot,Subgroup.mem_bot,map_mul,map_inv,mul_inv_eq_one] at hm
    apply ne
    have e := d.equiv k x
    rw [hm,eq] at e
    exact e.symm
  intro w
  exact Subgroup.mem_map.mp (show w ∈ B by rw [full]; trivial)

theorem coversTwo (m : d.derivedMoves) : d.covers 2 := by
  apply d.next 1 _ m le_rfl
  apply d.next 0 _ m (Nat.zero_le _)
  intro w
  obtain ⟨x,hx⟩ := d.onto w
  exact ⟨x,by trivial,hx⟩

theorem card [Finite A] : Nat.card A = t ^ d.n := by
  let : Fact t.Prime := ⟨d.prime⟩
  have hp : IsPGroup t (Multiplicative A) := fun x =>
    ⟨1,by rw [pow_one]; exact d.exp x.toAdd⟩
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hp
  have h : Nat.card A = t ^ n := hn
  unfold Summand.n
  rw [h,Nat.log_pow d.prime.one_lt]

theorem witness (m : d.derivedMoves) :
    ∃ x ∈ d.T, x ∈ derivedSeries K 2 ∧ x ≠ (1 : K) := by
  obtain ⟨g,_,w,ne⟩ := d.move m
  obtain ⟨x,hx,e⟩ := d.coversTwo m (Multiplicative.ofAdd w)
  refine ⟨x,x.property,hx,fun eq => ne ?_⟩
  rw [show x = 1 from Subtype.ext eq,map_one] at e
  rw [show w = 0 from congrArg Multiplicative.toAdd e.symm,map_zero]

theorem dvdPrimary [Finite K] (p : t.Prime) {V : Subgroup K}
    (h : IsPGroup t V) {x : K} (hx : x ∈ V) (ne : x ≠ 1) : t ∣ Nat.card V := by
  let : Fact t.Prime := ⟨p⟩
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp h
  cases n with
  | zero =>
    rw [Subgroup.eq_bot_of_card_eq V (e.trans (pow_zero _)),Subgroup.mem_bot] at hx
    exact False.elim (ne hx)
  | succ n => rw [e]; exact dvd_pow_self _ (Nat.succ_ne_zero _)

theorem dividesTwo [Finite K] (m : d.derivedMoves) : divides (derivedSeries K 2) t := by
  obtain ⟨x,hx,kx,ne⟩ := d.witness m
  have hp : IsPGroup t (d.T ⊓ derivedSeries K 2 : Subgroup K) := d.primary.to_inf_left
  exact ⟨d.prime,dvd_trans (dvdPrimary d.prime hp (x := x) ⟨hx,kx⟩ ne)
    (Subgroup.card_dvd_of_le inf_le_right)⟩

def sylowMoves (v : ℕ) :=
  v.Prime ∧ ∃ V : Subgroup (up K), IsPGroup v V ∧ ¬ V ≤ d.ρ.ker

theorem sylowOfNormal (h : d.onSummand v) : d.sylowMoves v := by
  obtain ⟨p,V,_,hp,hm⟩ := h
  exact ⟨p,V,hp,hm⟩

theorem liftSylowMove [Finite K] (m : d.derivedMoves) (h : d.sylowMoves v) :
    ∃ g : K, (∃ n : ℕ, g ^ (v ^ n) = 1) ∧ ∃ x ∈ d.T, x ∈ derivedSeries K 2 ∧ g*x ≠ x*g := by
  obtain ⟨p,V,hp,hm⟩ := h
  let : Fact v.Prime := ⟨p⟩
  obtain ⟨g,hg,w,ne⟩ := d.move hm
  obtain ⟨S,hs⟩ := hp.exists_le_sylow
  obtain ⟨P,rfl⟩ := Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective (fit K)) v S
  obtain ⟨k,hk,rfl⟩ := Subgroup.mem_map.mp (hs hg)
  obtain ⟨n,hn⟩ := P.isPGroup' ⟨k,hk⟩
  obtain ⟨x,hx,e⟩ := d.coversTwo m (Multiplicative.ofAdd w)
  refine ⟨k,⟨n,congrArg Subtype.val hn⟩,x,x.property,hx,fun eq => ne ?_⟩
  have f : MulAut.conjNormal k x = x := by
    apply Subtype.ext
    rw [MulAut.conjNormal_apply,eq,mul_inv_cancel_right]
  have a := d.equiv k x
  rw [f,e] at a
  exact a.symm

theorem inFit [Finite K] (h : d.onSummand v) : divides (fit (up K)) v := by
  obtain ⟨p,V,vn,hp,hm⟩ := h
  let : Fact v.Prime := ⟨p⟩
  obtain ⟨g,hg,w,ne⟩ := d.move hm
  have hne : g ≠ 1 := by rintro rfl; exact ne (by rw [map_one]; rfl)
  have le : V ≤ fit (up K) := le_sSup
    (s := {N : Subgroup (up K) | N.Normal ∧ Group.IsNilpotent N})
    (a := V) ⟨vn,hp.isNilpotent⟩
  exact ⟨p,dvd_trans (dvdPrimary p hp hg hne) (Subgroup.card_dvd_of_le le)⟩

end Summand

variable {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {s : ℕ}
  (d : Summand (second G) A t)

theorem firstLayer [HasIto] (m : d.derivedMoves) :
    vertex G t ∧ divides (derivedSeries (second G) 2) t := by
  have h := d.dividesTwo m
  exact ⟨vertexUp (vertexOfUp ⟨h.1,dvd_trans h.2 (Subgroup.card_subgroup_dvd_card _)⟩),h⟩

theorem activeLayer [HasIto] (m : d.derivedMoves) (h : d.onSummand v) :
    vertex G v ∧ active G v := by
  have k := d.inFit h
  obtain ⟨g,hg,x,_,hx,ne⟩ := d.liftSylowMove m (d.sylowOfNormal h)
  exact ⟨vertexUp (vertexUp (vertexOfUp ⟨k.1,dvd_trans k.2
    (Subgroup.card_subgroup_dvd_card _)⟩)),k,g,hg,x,hx,ne⟩

theorem thirdLayer [HasCDPS36] [HasIto] (m : d.derivedMoves) (split : SplitSupply (up G))
    (gap : miss G t s) (mid : middle G s) : False := by
  obtain ⟨x,hx,kx,ne⟩ := d.witness m
  have nt : d.T ≠ ⊥ := fun eq => ne (Subgroup.mem_bot.mp (eq ▸ hx))
  obtain ⟨C,B,_,_,_,_,⟨r⟩⟩ := split t d.prime d.T d.normal d.primary nt
  have miss' : miss (up G) t s :=
    ⟨vertexOfUp ⟨d.prime,dvd_trans (d.dividesTwo m).2 (Subgroup.card_subgroup_dvd_card _)⟩,
      vertexOfUp mid.1,gap.2.2.1,noEdgeUp gap.2.2.2⟩
  have h := r.combined miss' d.primary
  rcases cutCases gap.2.1.1 mid.1.2 r.faith h with ⟨e,card,_⟩|⟨bot,_⟩
  · apply mid.2
    exact ⟨gap.2.1.1,dvd_trans (by rw [e,card]; decide : s ∣ Nat.card C) r.size⟩
  · have hcut : x ∈ cut r.τ := ⟨kx,r.fixed hx⟩
    rw [bot,Subgroup.mem_bot] at hcut
    exact ne hcut

theorem fourthLayerSylow [HasCDPS36] [HasIto] (m : d.derivedMoves) (split : SplitSupply (up G))
    (h : d.sylowMoves v) (gap : miss G v s) (st : s ≠ t) (mid : middle G s) : high G s := by
  suffices no : ¬ divides (fit (second G)) s from ⟨mid,primeEither mid.1 no,no⟩
  intro sf
  obtain ⟨V,vn,vp,nt⟩ := fitPrime sf
  obtain ⟨C,B,_,_,_,_,⟨r⟩⟩ := split s sf.1 V vn vp nt
  obtain ⟨g,hg,x,hx,kx,ne⟩ := d.liftSylowMove m h
  have vd : divides (second G) v := deepDiv (X := G) h.1 (Or.inr ⟨g,hg,x,kx,ne⟩)
  have miss' : miss (up G) s v := ⟨vertexOfUp mid.1,vertexOfUp vd,
    gap.2.2.1.symm,noEdgeUp (reverseMiss G gap).2.2.2⟩
  obtain ⟨P,hp⟩ := pElement h.1 hg
  let : Fact v.Prime := ⟨h.1⟩
  let : Fact t.Prime := ⟨d.prime⟩
  have comb := r.combined miss' vp
  have c : ⁅g,x⁆ ∈ cut r.τ :=
    ⟨Subgroup.commutator_le_right ⊤ _ (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top _) kx),Subgroup.commutator_le_left _ ⊤
      (Subgroup.commutator_mem_commutator (comb.trivial P hp) (Subgroup.mem_top _))⟩
  have cx : ⁅g,x⁆ ∈ d.T := Subgroup.commutator_le_right ⊤ _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hx)
  apply ne
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rcases cutCases h.1 vd.2 r.faith comb with ⟨_,e,pc⟩|⟨bot,_⟩
  · have diff : 2 ≠ t := (r.nine sf.1 vp e) ▸ st
    exact (IsPGroup.disjoint_of_ne 2 t diff _ _ pc d.primary).le_bot ⟨c,cx⟩
  · rwa [bot,Subgroup.mem_bot] at c

theorem fourthLayer [HasIto] [HasCDPS36] (m : d.derivedMoves) (split : SplitSupply (up G))
    (h : d.onSummand v) (gap : miss G v s) (st : s ≠ t) (mid : middle G s) : high G s :=
  fourthLayerSylow d m split (d.sylowOfNormal h) gap st mid

end Lewis
