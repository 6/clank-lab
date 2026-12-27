import LewisFitting.Factor

/- Stabilizer degrees over the central dual
and the result for arbitrary finite solvable groups. -/
namespace Lewis
open Subgroup Representation Module
noncomputable section
variable {X : Type} [Group X] [Finite X]

namespace Central
variable {P D : Subgroup X} [P.Normal] {p : ℕ} [Fact p.Prime]

theorem inertia (hp : IsPGroup p P) (h : IsComplement' P D) (nd : ¬p ∣ Nat.card D)
    (x : A P p) (nx : x ≠ 0) : Inertia X p (St D x) := by
  obtain ⟨s,U,o,d,intw⟩ := extension hp nd x nx
  let C := St D x
  let τ := tau h C s U intw
  have res (a : P) : τ (i h C a) = s.ρ a := restrict h C s U intw a
  have nle : N P ≤ T h C := (commutator_le_left P P).trans (le h C)
  have all (k : ℕ) (hk : degree C k) :
      degree X (C.index * finrank ℂ s.V * k) := by
    obtain ⟨μ,ir⟩ := hk
    have irr := Gallagher.gallagher s.ρ (i h C) (q h C) τ μ
      (onto h C) (van h C) res ir
    have ix : (T h C).index = C.index := index_comap_of_surjective C (sur h)
    rw [mul_assoc,← ix]
    refine Induce.inducedDegree (τ.tprod (μ.comp (q h C))) nle x.toMul.val irr
      (by rw [finrank_tensorProduct]; simp) ?_ (full h x)
    intro a z
    let b : P := ⟨a.val,commutator_le_left P P a.property⟩
    refine Gallagher.scalar (q h C) τ μ (i h C b) (van h C b) _ ?_ z
    rw [res]
    exact o ⟨b,a.property⟩
  exact ⟨_,dvd_mul_of_dvd_right d _,by simpa using all 1 (oneDegree C),all⟩

omit [Finite X] [P.Normal] in
theorem ontoUp (h : IsComplement' P D) (sub : P ≤ fit X) :
    Function.Surjective ((proj X).comp D.subtype) := by
  intro y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (fit X) y
  refine ⟨right h g,?_⟩
  change proj X (right h g).val = proj X g
  conv => rhs; rw [← product h g,map_mul]
  rw [show proj X (left h g).val = 1 from
    (QuotientGroup.eq_one_iff _).mpr (sub (left h g).property),one_mul]

end Central

open Central in
theorem centralSupply (X : Type) [Group X] [Finite X] : CentralSupply X := by
  intro p v no
  have : Fact p.Prime := ⟨v.1⟩
  obtain ⟨P,D,n,sub,hp,ne,h,nd⟩ := normalFactor v no
  have := charsNontrivial P hp ne
  exact ⟨D,A P p,inferInstance,inferInstance,inferInstance,
    ⟨⟨ontoUp h sub,action P p D,expo,inertia hp h nd⟩⟩⟩

theorem lewis55 [HasCDPS35] [HasZsigmondy] [HasCDPS36] [HasIto] (G : Type) [Group G] [Finite G] [Group.IsSolvable G] : Claim G :=
  fromCentral (centralSupply G)

end
end Lewis
