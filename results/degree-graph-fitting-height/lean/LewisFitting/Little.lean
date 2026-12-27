import LewisFitting.Induce
import LewisFitting.Reducible

/- Extend a character across a supplement and
twist the inflated representation of its stabilizer. -/
namespace Lewis
variable {X Y V : Type} [Group X] [Group Y] [AddCommGroup V] [Module ℂ V]
  {N T C : Subgroup X} [N.Normal]

theorem extendLinear (χ : N →* ℂˣ) (le : N ≤ T) (gen : N ⊔ C = ⊤)
    (van : ∀ a : N, a.val ∈ C → χ a = 1)
    (stable : ∀ g ∈ T, ∀ a, χ (MulAut.conjNormal g a) = χ a) :
    ∃ ψ : T →* ℂˣ, ∀ a, ψ (Subgroup.inclusion le a) = χ a := by
  have dec (x : T) : ∃ a : N, ∃ c ∈ C, x.val = a.val * c := by
    obtain ⟨a,ha,c,hc,e⟩ := Subgroup.mem_sup_of_normal_left.mp
      (show x.val ∈ N ⊔ C by rw [gen]; trivial)
    exact ⟨⟨a,ha⟩,c,hc,e.symm⟩
  choose a c hc eq using dec
  have calcχ (x : T) (b : N) (z : X) (hz : z ∈ C) (e : x.val = b.val * z) :
      χ (a x) = χ b := by
    have k := van (b⁻¹ * a x) (by
      change b.val⁻¹ * (a x).val ∈ C
      rw [show (a x).val = b.val * z * (c x)⁻¹ by rw [← e,eq x,mul_inv_cancel_right],
        ← mul_assoc,inv_mul_cancel_left]
      exact C.mul_mem hz (C.inv_mem (hc x)))
    rw [map_mul,map_inv,inv_mul_eq_one] at k
    exact k.symm
  refine ⟨{
    toFun x := χ (a x)
    map_one' := (calcχ 1 1 1 C.one_mem (by simp)).trans χ.map_one
    map_mul' := ?_
  },fun b => calcχ _ b 1 C.one_mem (by simp)⟩
  intro x y
  have m : c x ∈ T := (T.mul_mem_cancel_left (le (a x).property)).mp
    (by rw [← eq x]; exact x.property)
  rw [calcχ (x*y) (a x * MulAut.conjNormal (c x) (a y)) (c x * c y)
    (C.mul_mem (hc x) (hc y)) (by simp [eq x,eq y,mul_assoc]),map_mul,stable _ m]

noncomputable def twistRep (σ : Representation ℂ Y V) (f : X →* Y) (ψ : X →* ℂˣ) :
    Representation ℂ X V where
  toFun g := (ψ g : ℂ) • σ (f g)
  map_one' := by simp
  map_mul' := by
    intro x y
    apply LinearMap.ext
    intro v
    simp [mul_smul]
    exact smul_comm _ _ _

theorem twistSimple (σ : Representation ℂ Y V) (h : σ.IsIrreducible)
    {f : X →* Y} (sur : Function.Surjective f) (ψ : X →* ℂˣ) :
    (twistRep σ f ψ).IsIrreducible := by
  have : IsSimpleOrder (Subrepresentation σ) := h
  have : Nontrivial V := nonzeroRep h
  apply irreducible
  intro A ne
  let B : Subrepresentation σ := ⟨A.toSubmodule,by
    intro y v hv
    obtain ⟨x,rfl⟩ := sur y
    have m := A.toSubmodule.smul_mem (ψ x : ℂ)⁻¹ (A.apply_mem_toSubmodule x hv)
    change (ψ x : ℂ)⁻¹ • ((ψ x : ℂ) • σ (f x) v) ∈ _ at m
    rwa [inv_smul_smul₀ (Units.ne_zero _)] at m⟩
  exact congrArg Subrepresentation.toSubmodule ((IsSimpleOrder.eq_bot_or_eq_top B).resolve_left
    (fun eq => ne (congrArg Subrepresentation.toSubmodule eq)))

theorem oneDegree (X : Type) [Group X] : degree X 1 := by
  apply coordinates (σ := Representation.trivial ℂ X ℂ) _ (Module.finrank_self ℂ)
  apply irreducible
  intro A ne
  obtain ⟨a,ha,h⟩ := A.toSubmodule.ne_bot_iff.mp ne
  apply eq_top_iff.mpr
  intro z _
  simpa [smul_eq_mul,h] using A.toSubmodule.smul_mem (z * a⁻¹) ha

variable {M : Type} [AddCommGroup M] (s : FitSection X M)

def FitSection.linear (x : StarAdd M) : fit X →* ℂˣ := x.toMul.comp s.π

theorem FitSection.inertia (x : StarAdd M) (g : X) :
    g ∈ (stab (transpose s.ρ) x).comap (proj X) ↔
      ∀ a, s.linear x (MulAut.conjNormal g a) = s.linear x a := by
  let S := stab (transpose s.ρ) x
  rw [Subgroup.mem_comap,← Subgroup.inv_mem_iff]
  change transpose s.ρ (proj X g)⁻¹ x = x ↔ _
  have e (a : fit X) : (transpose s.ρ (proj X g)⁻¹ x).toMul (s.π a) =
      s.linear x (MulAut.conjNormal g a) := by
    change x.toMul (.ofAdd (s.ρ ((proj X g)⁻¹)⁻¹ (s.π a).toAdd)) = _
    rw [inv_inv,← s.equiv]
    rfl
  constructor
  · intro eq a
    rw [← e,eq]; rfl
  intro k
  apply Additive.toMul.injective
  apply MonoidHom.ext
  intro u
  obtain ⟨a,rfl⟩ := s.onto u
  rw [e,k]
  rfl

theorem FitSection.deg [Finite X] (x : StarAdd M) (k : ℕ)
    (d : degree (stab (transpose s.ρ) x) k) :
    degree X ((stab (transpose s.ρ) x).index * k) := by
  obtain ⟨σ,h⟩ := d
  let S := stab (transpose s.ρ) x
  let T := S.comap (proj X)
  let f := (proj X).subgroupComap S
  have sur := QuotientGroup.mk'_surjective (fit X)
  have le : fit X ≤ T := fun a ha => show proj X a ∈ S by
    rw [show proj X a = 1 from (QuotientGroup.eq_one_iff _).mpr ha]; exact S.one_mem
  obtain ⟨C,_,_,gen,bot⟩ := supplement (fit X) le_rfl
  obtain ⟨ψ,ev⟩ := extendLinear (s.linear x) le gen
    (fun a ha => by
      change x.toMul (s.π a) = 1
      rw [(s.phi _).mpr (bot ⟨a.property,ha⟩),map_one])
    (fun g hg => (s.inertia x g).mp hg)
  rw [← S.index_comap_of_surjective sur]
  apply Induce.inducedDegree (twistRep σ f ψ) le (s.linear x)
    (twistSimple σ h ((proj X).subgroupComap_surjective S sur) ψ) (by simp)
    _ (fun g => (s.inertia x g).mpr)
  intro a v
  have k : f (Subgroup.inclusion le a) = 1 :=
    Subtype.ext ((QuotientGroup.eq_one_iff _).mpr a.property)
  change (ψ _ : ℂ) • σ (f _) v = _
  rw [ev,k,map_one]; rfl

noncomputable def FitSection.data [Finite X] [Group.IsSolvable X] [Finite M] :
    ModuleData X (StarAdd M) where
  ρ := transpose s.ρ
  faith := transKer.trans s.faith
  size := by rw [cardStar]; exact Subgroup.card_dvd_of_surjective (G' := Multiplicative M) s.π s.onto
  complement := s.dualReducible
  deg := s.deg
  orbit := fun x => by simpa using s.deg x 1 (oneDegree _)

noncomputable def FitSection.realized [Finite X] [Group.IsSolvable X] [Finite M] :
    Realized s.data where
  ev := {
    toFun a := {
      toFun x := x.toAdd.toMul (s.π a)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
    }
    map_one' := MonoidHom.ext fun x => by
      change x.toAdd.toMul (s.π 1) = 1
      rw [map_one,map_one]
    map_mul' := fun a b => MonoidHom.ext fun x => by
      change x.toAdd.toMul (s.π (a*b)) = x.toAdd.toMul (s.π a) * x.toAdd.toMul (s.π b)
      rw [map_mul,map_mul]
  }
  separates := fun x h => Additive.toMul.injective (MonoidHom.ext fun y => by
    obtain ⟨a,rfl⟩ := s.onto y
    exact h a)
  conj := by
    intro g a x
    change x.toMul (s.π (MulAut.conjNormal g a)) =
      x.toMul (.ofAdd (s.ρ ((proj X g)⁻¹)⁻¹ (s.π a).toAdd))
    rw [inv_inv,← s.equiv]; rfl

theorem characterModule (X : Type) [Group X] [Finite X] [Group.IsSolvable X] :
    CharacterModule X := by
  obtain ⟨M,_,_,⟨s⟩⟩ := makeSection X
  have f : Finite (StarAdd M) := Finite.of_injective _
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative M) ℂ).some.injective
  exact ⟨StarAdd M,_,f,s.data,⟨s.realized⟩⟩

theorem splitSupply (X : Type) [Group X] [Finite X] [Group.IsSolvable X] :
    SplitSupply X := by
  obtain ⟨M,_,_,d,_⟩ := characterModule X
  exact d.split

theorem fromTwo [HasCDPS35] [HasZsigmondy] [HasCDPS36] [HasIto] [Finite X] [Group.IsSolvable X] (c : CentralSupply X) (w : WeightSupply X) :
    Claim X := fromModules (characterModule X) (characterModule _) (characterModule _) c w

end Lewis
