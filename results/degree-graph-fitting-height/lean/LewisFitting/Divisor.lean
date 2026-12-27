import LewisFitting.Gallagher

/- Every constituent over a nonzero point
of the central dual has nonlinear p-power degree. -/
namespace Lewis.Central
open Subgroup Representation Module
open scoped commutatorElement
noncomputable section
variable {X : Type} [Group X] {P D : Subgroup X} [P.Normal] {p : ℕ}

abbrev subN (P : Subgroup X) := (N P).subgroupOf P

def forget (P : Subgroup X) : subN P →* N P where
  toFun a := ⟨a.val.val,a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def pull (x : A P p) := x.toMul.val.comp (forget P)

theorem pullData (x : A P p) : Radical.Data (pull x) where
  comm g h := commutator_mem_commutator g.property h.property
  inv g a := stableP x g (forget P a)

abbrev St (D : Subgroup X) (x : A P p) := stab (action P p D) x

def alpha (C : Subgroup D) : C →* MulAut P :=
  MulAut.conjNormal.comp (D.subtype.comp C.subtype)

theorem fixed (D : Subgroup X) (x : A P p) :
    Radical.Fixes (alpha (P := P) (St D x)) (pull x) := by
  intro c a
  let b : subN P := ⟨alpha (St D x) c a.val,
    (show (N P).Normal from inferInstance).conj_mem a.val.val a.property c.val.val⟩
  exact ⟨b,rfl,(stable x c.val).mp c.property (forget P a)⟩

omit [P.Normal] in
theorem big (x : A P p) (nx : x ≠ 0) (s : Simple P) (o : Over (pull x) s) :
    1 < finrank ℂ s.V := by
  have : Nontrivial s.V := nonzeroRep s.irr
  have pos : 0 < finrank ℂ s.V := finrank_pos
  by_contra! le
  have dim : finrank ℂ (s.V →ₗ[ℂ] s.V) = 1 := by
    rw [finrank_linearMap,show finrank ℂ s.V = 1 by omega,one_mul]
  have ab : N P ≤ s.ρ.asGroupHom.ker.map P.subtype := by
    apply commutator_le.mpr
    intro g hg h hh
    let a : P := ⟨g,hg⟩
    let b : P := ⟨h,hh⟩
    refine ⟨⁅a,b⁆,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    apply Units.ext
    change s.ρ a * s.ρ b = s.ρ b * s.ρ a
    obtain ⟨c,e⟩ := exists_smul_eq_of_finrank_eq_one dim one_ne_zero (s.ρ a)
    rw [← e,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  apply nx
  apply Aext
  intro a
  obtain ⟨g,hg,eg⟩ := ab a.property
  let b : subN P := ⟨g,show g.val ∈ N P from (show g.val = a.val from eg).symm ▸ a.property⟩
  have eq : s.ρ g = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hg)
  have scalar : s.ρ g = (x.toMul.val a : ℂ) • 1 := by
    rw [← show forget P b = a from Subtype.ext eg]
    exact o b
  apply Units.ext
  change (x.toMul.val a : ℂ) = 1
  exact smul_left_injective ℂ (one_ne_zero : (1 : End ℂ s.V) ≠ 0)
    (scalar.symm.trans (eq.trans (one_smul ℂ _).symm))

theorem extension [Finite X] [Fact p.Prime] (hp : IsPGroup p P)
    (nd : ¬p ∣ Nat.card D) (x : A P p) (nx : x ≠ 0) :
    ∃ (s : Simple P) (U : Representation ℂ (St D x) s.V),
      Over (pull x) s ∧ p ∣ finrank ℂ s.V ∧
      ∀ g a, U g * s.ρ a = s.ρ (alpha (St D x) g a) * U g := by
  have pr : p.Prime := Fact.out
  have nd' : ¬p ∣ Nat.card (St D x) := fun h => nd (dvd_trans h (card_subgroup_dvd_card _))
  obtain ⟨s,o,e⟩ := Radical.invariantSimple (pullData x) _ (fixed D x) pr
    (fun a => x.toMul.property.1 (forget P a)) nd'
  have sz := big x nx s o
  let := Fintype.ofFinite P
  have d : finrank ℂ s.V ∣ Nat.card P := by
    simpa using Ito.dvd s.ρ (P := ⊥) (by
      intro a ha b hb
      rw [mem_bot.mp ha,one_mul,mul_one])
  obtain ⟨n,en⟩ := IsPGroup.iff_card.mp hp
  rw [en] at d
  obtain ⟨k,_,ek⟩ := (Nat.dvd_prime_pow pr).mp d
  have cop : (Nat.card (St D x)).Coprime (finrank ℂ s.V) := by
    rw [ek]; exact (pr.coprime_iff_not_dvd.mpr nd').symm.pow_right _
  obtain ⟨U,hU⟩ := coprimeAction s _ sz cop e
  refine ⟨s,U,o,?_,hU⟩
  rw [ek]
  apply dvd_pow_self
  rintro rfl
  rw [ek,pow_zero] at sz
  exact lt_irrefl _ sz

end
end Lewis.Central
