import LewisFitting.Bridge
import LewisFitting.Twist

/- The main implication from the module and character constructions, which are
stated here as SplitSupply, CentralSupply and Select and proved in later files. -/
namespace Lewis
open scoped commutatorElement

variable {G A : Type} [Group G] [AddCommGroup A] {t z y r : ℕ}

def Occurs (b : Bottom G r t) (k : YQ (second G) y z) : Prop :=
  ∃ (F E : Type) (_ : Field F) (_ : AddCommGroup E) (_ : Module F E)
    (π : second G →* (Functional F E ≃ₗ[F] Functional F E)) (x : Functional F E),
    x ≠ 0 ∧ k.visible π ∧ (∃ g ∈ fit (second G), π ⁅k.q,g⁆ x ≠ x) ∧
    ∀ g ∈ fit (second G), Nonempty (Support G (proj (up G)) π b.R x (π g x))

def Detect (d : Summand (second G) A t) : Prop :=
  ∀ y z, high G y → high G z → z ≠ t → y ≠ t → y ≠ z →
    ∀ k : YQ (second G) y z, proj (second G) k.q ∉ d.ρ.ker →
    ∃ r, ∃ b : Bottom G r t, abel b.R → Occurs b k

def Select (G : Type) [Group G] : Prop :=
  ¬ heightAtMostFour G →
    ∃ (t u : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Finite A)
      (d : Summand (second G) A t), u ≠ t ∧ d.onSummand u ∧ d.derivedMoves ∧ d.Aligned ∧ Detect d

variable [Finite G] [Group.IsSolvable G]

omit [Group.IsSolvable G] in
theorem Bottom.outside (b : Bottom G r t) (hy : high G y) : r ≠ y := by
  rintro rfl
  let : Fact r.Prime := ⟨b.prime⟩
  have sub : b.R ≤ fit (up G) := le_sSup
    (s := {N : Subgroup (up G) | N.Normal ∧ Group.IsNilpotent N})
    (a := b.R) ⟨b.normal,b.primary.isNilpotent⟩
  exact hy.1.2 ⟨b.prime,dvd_trans (Summand.dvdPrimary b.prime b.primary b.mem
    (fun e => b.move (by simp [e]))) (Subgroup.card_dvd_of_le sub)⟩

omit [Group.IsSolvable G] in
theorem activated (d : Summand (second G) A t) (p : z.Prime)
    (a : Upper (second G) y z) (mv : ¬ a.Z ≤ d.ρ.ker) (k : YQ (second G) y z)
    (le : k.Q ≤ a.Z.comap (proj (second G))) (ne : proj (second G) k.q ≠ 1) :
    proj (second G) k.q ∉ d.ρ.ker := by
  let c := proj (second G) k.q
  have sub : Subgroup.zpowers c ≤ a.Z :=
    Subgroup.zpowers_le.mpr (le (by rw [k.gen]; exact Subgroup.mem_zpowers _))
  have e : Nat.card (Subgroup.zpowers c) = z :=
    ((Nat.dvd_prime p).mp ((Subgroup.card_dvd_of_le sub).trans (dvd_of_eq a.card))).resolve_left
      (by rw [Nat.card_zpowers]; exact fun eq => ne (orderOf_eq_one_iff.mp eq))
  have f := Subgroup.eq_of_le_of_card_ge sub (le_of_eq (a.card.trans e.symm))
  exact fun h => mv (f ▸ (Subgroup.zpowers_le.mpr (show c ∈ d.ρ.ker from h)))

theorem weights [HasIto] [HasCDPS36] [HasCDPS35] [HasZsigmondy] [Finite A] (d : Summand (second G) A t) (m : d.derivedMoves)
    (al : d.Aligned) (det : Detect d) (split : SplitSupply G) (central : CentralSupply G)
    (next : SplitSupply (up G)) (h : d.onSummand z) (pr : primitive t d.n z)
    (gap : miss G z y) (hy : high G y) (yt : y ≠ t)
    (unique : ∀ r, universal G r → r = t) : movedOrbit t y := by
  obtain ⟨zt,oy,oz,hz,a,ha,k,le,ne⟩ := upperPair d al m split central next h pr gap hy yt
  obtain ⟨r,b,occ⟩ := det y z hy hz zt yt gap.2.2.1.symm k (activated d pr.1 a ha k le ne)
  obtain ⟨F,E,_,_,_,π,x,nx,see,mv,s⟩ := occ (b.abelian d.prime split central unique)
  have ord := k.orderZ
  rw [k.gen,Nat.card_zpowers] at ord
  have oq : k.q^z = 1 := (congrArg (fun n => k.q^n) ord.symm).trans (pow_orderOf_eq_one _)
  have hq : proj (second G) k.q ∈ a.Z := le (by rw [k.gen]; exact Subgroup.mem_zpowers _)
  apply orbitFromLifts d.prime pr.1 (fun u => hz.2.2 ⟨pr.1,u⟩) a.card hq oq π nx mv
  intro g hg
  exact Support.alternative (QuotientGroup.mk'_surjective _) b.prime b.primary (b.outside hy)
    gap oy oz yt.symm k see (gap.2.1.1.coprime_iff_not_dvd.mpr
      (fun u => hy.2.2 ⟨gap.2.1.1,u⟩)) hg nx (s g hg).some

theorem conclusion [HasCDPS35] [HasZsigmondy] [HasCDPS36] [HasIto] (split : SplitSupply G) (central : CentralSupply G)
    (next : SplitSupply (up G)) (select : Select G) : Claim G := by
  apply main_of_inputs
  refine ⟨low split central,fun hh => ?_⟩
  obtain ⟨t,u,A,_,_,d,ut,h,m,al,det⟩ := select hh
  exact ⟨t,d.n,u,d.onSummand,firstLayer d m,⟨ut,h⟩,fun _ => activeLayer d m,
    fun _ => thirdLayer d m next,fun _ _ => fourthLayer d m next,
    fun _ gap hs st => scalar d al h gap hs st,
    fun _ _ => weights d m al det split central next⟩

theorem noPrime (X : Type) [Group X] [Subsingleton X] (a : ℕ) : ¬ vertex X a := by
  rintro ⟨p,d,⟨ρ,irr⟩,dv⟩
  have : IsSimpleOrder (Subrepresentation ρ) := irr
  have pos : 0 < d := by
    by_contra! hd
    let : IsEmpty (Fin d) := ⟨fun i => by have := i.isLt; omega⟩
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    apply Subrepresentation.ext
    change (⊥ : Submodule ℂ (Fin d → ℂ)) = ⊤
    exact eq_top_iff.mpr (fun x _ => (Subsingleton.elim x 0))
  have two := le_trans p.two_le (Nat.le_of_dvd pos dv)
  let i : Fin d := ⟨0,pos⟩
  let j : Fin d := ⟨1,two⟩
  let L := LinearMap.ker (LinearMap.proj i : (Fin d → ℂ) →ₗ[ℂ] ℂ)
  let S : Subrepresentation ρ := ⟨L,by
    intro g x hx
    rw [Subsingleton.elim g 1,map_one]; exact hx⟩
  rcases eq_bot_or_eq_top S with e|e
  · let v := fun k : Fin d => if k = j then (1 : ℂ) else 0
    have mem : v ∈ S.toSubmodule := show v i = 0 from by simp [v,i,j]
    rw [e] at mem
    have zero : v = 0 := mem
    exact one_ne_zero (show (1 : ℂ) = 0 by simpa [v] using congrFun zero j)
  · have mem : (fun _ => (1 : ℂ)) ∈ S.toSubmodule := by rw [e]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from mem)

theorem control (X : Type) [Group X] [Subsingleton X] :
    SplitSupply X ∧ CentralSupply X ∧ SplitSupply (up X) ∧ Select X := by
  have sub (Y : Type) [Group Y] [Subsingleton Y] : Subsingleton (up Y) := by
    constructor
    intro a b
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (fit Y) a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (fit Y) b
    rw [Subsingleton.elim x y]
  have split (Y : Type) [Group Y] [Subsingleton Y] : SplitSupply Y := by
    intro _ _ V _ _ ne
    let : Subsingleton (up Y) := sub Y
    exact (ne (eq_bot_iff.mpr (fun x _ => Subgroup.mem_bot.mpr (Subsingleton.elim x 1)))).elim
  let : Subsingleton (up X) := sub X
  let : Subsingleton (second X) := sub (up X)
  let : Subsingleton (up (second X)) := sub (second X)
  let : Subsingleton (up (up (second X))) := sub (up (second X))
  exact ⟨split X,fun a h => (noPrime X a h).elim,split _,
    fun h => (h (by unfold heightAtMostFour; infer_instance)).elim⟩

end Lewis
