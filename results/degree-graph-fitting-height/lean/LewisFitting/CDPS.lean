import Mathlib.GroupTheory.Nilpotent
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Algebra.ZMod
import LewisFitting.Published

/- Finite solvable actions, written on the left.
The published classification is a hypothesis, stated in Published.lean. -/
namespace Lewis
open scoped commutatorElement

abbrev AutA (A : Type) [AddCommGroup A] := A ≃ₗ[ℤ] A

variable {H A : Type} [Group H] [AddCommGroup A] {s : ℕ}

def Point (ρ : H →* AutA A) (s : ℕ) (x : A) : Prop :=
  ∃ S : Sylow s H, (∀ g ∈ S, ρ g x = x) ∧
    ∀ g, ρ g x = x → g ∈ Subgroup.normalizer (S : Set H)

def Points (ρ : H →* AutA A) (s : ℕ) : Prop :=
  ∀ x, x ≠ 0 → Point ρ s x

/-- Pass the full normal-in-stabilizer condition to the faithful image.
The preimage of each image stabilizer is the original stabilizer. -/
theorem imagePoints [Finite H] {ρ : H →* AutA A} (p : s.Prime)
    (h : Points ρ s) : Points ρ.range.subtype s := by
  let : Fact s.Prime := ⟨p⟩
  intro x hx
  obtain ⟨S,fix,norm⟩ := h x hx
  refine ⟨S.mapSurjective ρ.rangeRestrict_surjective, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp
      (show g ∈ (S : Subgroup H).map ρ.rangeRestrict from hg)
    exact fix a ha
  · intro g hg
    obtain ⟨a,rfl⟩ := ρ.rangeRestrict_surjective g
    exact Subgroup.le_normalizer_map (H := (S : Subgroup H)) ρ.rangeRestrict
      (Subgroup.mem_map.mpr ⟨a,norm a hg,rfl⟩)

structure Semi (J : Subgroup (AutA A)) (s p : ℕ) (K : Type) [Field K] where
  coord : A ≃+ K
  action : ∀ g : J, ∃ (c : K) (i : ℕ), c ≠ 0 ∧
    ∀ x, coord (g.val x) = c * coord x ^ (p ^ i)
  C : Subgroup J
  scalar : ∀ g : J, g ∈ C ↔ ∃ c : K, ∀ x, coord (g.val x) = c * coord x
  irreducible : ∀ B : AddSubgroup A, (∀ g ∈ C, ∀ x ∈ B, g.val x ∈ B) → B = ⊥ ∨ B = ⊤
  coprime : ¬s ∣ Nat.card C

def Alternatives (J : Subgroup (AutA A)) (s : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (∀ x : A, p • x = 0) ∧
    ((p = 3 ∧ s = 3 ∧ Nat.card A = 9) ∨
      ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K p), Nonempty (Semi J s p K))

/-- Every automorphism of a finite field of characteristic `p` is a power of Frobenius. -/
theorem frobPower {K : Type} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (σ : K ≃+* K) : ∃ i : ℕ, ∀ x, σ x = x ^ (p ^ i) := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  let τ : K →ₐ[ZMod p] K := { (σ : K →+* K) with
    commutes' := fun r => by
      obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective r
      simp }
  obtain ⟨n,hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) K).2 τ
  refine ⟨n.1,fun x => ?_⟩
  have h : (FiniteField.frobeniusAlgHom (ZMod p) K ^ n.1) x = τ x := DFunLike.congr_fun hn x
  rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,ZMod.card] at h
  exact h.symm

/-- The published conclusion, for the image of a linear action. -/
theorem classify [HasCDPS36] [Finite A] [Finite H] [Group.IsSolvable H] {ρ : H →* AutA A}
    (ps : s.Prime) (div : s ∣ Nat.card ρ.range) (h : Points ρ s) :
    Alternatives ρ.range s := by
  let : DistribMulAction H A := {
    smul := fun g x => ρ g x
    one_smul := fun x => by change ρ 1 x = x; rw [map_one]; rfl
    mul_smul := fun g k x => by change ρ (g*k) x = _; rw [map_mul]; rfl
    smul_zero := fun g => map_zero (ρ g)
    smul_add := fun g => map_add (ρ g) }
  have ker : (MulAction.toPermHom H A).ker = ρ.ker := by
    ext g
    exact ⟨fun e => LinearEquiv.ext fun x => Equiv.congr_fun (MonoidHom.mem_ker.mp e) x,
      fun e => MonoidHom.mem_ker.mpr (Equiv.ext fun x =>
        DFunLike.congr_fun (MonoidHom.mem_ker.mp e) x)⟩
  have card : Nat.card (MulAction.toPermHom H A).range = Nat.card ρ.range := by
    rw [← Subgroup.index_ker,← Subgroup.index_ker,ker]
  obtain ⟨⟨p,pp,ex⟩,alt⟩ := HasCDPS36.out H A s ps (card ▸ div) (fun x hx => by
    obtain ⟨S,fix,norm⟩ := h x hx
    exact ⟨S,fix,Subgroup.normal_subgroupOf_of_le_normalizer fun g hg => norm g hg⟩)
  refine ⟨p,pp,ex,?_⟩
  rcases alt with ⟨s3,c9⟩|⟨K,_,e,semi,irr,cop⟩
  · refine .inl ⟨?_,s3,c9⟩
    have d : p ∣ 3 ^ 2 := by
      have : Nontrivial A := (Nat.card_pos_iff.mp (by omega)).2.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x,hx⟩ := exists_ne (0:A)
      have o := addOrderOf_eq_prime (ex x) hx (hp := ⟨pp⟩)
      rw [← o]
      exact (addOrderOf_dvd_natCard x).trans (by rw [c9]; decide)
    exact (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow d)
  have : Finite K := Finite.of_equiv A e.toEquiv
  have : Fact p.Prime := ⟨pp⟩
  have : CharP K p := by
    apply (CharP.charP_iff_prime_eq_zero pp).mpr
    rw [← nsmul_one,← e.apply_symm_apply 1,← map_nsmul,ex,map_zero]
  let C : Subgroup ρ.range := {
    carrier := {g | ∃ c : K, ∀ x, e (g.val x) = c * e x}
    one_mem' := ⟨1,fun x => (one_mul _).symm⟩
    mul_mem' := by
      rintro g h ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a*b,fun x => (ha _).trans ((congrArg (a * ·) (hb x)).trans (mul_assoc a b _).symm)⟩
    inv_mem' := by
      rintro g ⟨a,ha⟩
      have inv (x : A) : g.val ((g⁻¹).val x) = x := by
        rw [← LinearEquiv.mul_apply,← Subgroup.coe_mul,mul_inv_cancel]; rfl
      by_cases za : a = 0
      · refine ⟨0,fun x => ?_⟩
        have zero (y : A) : e y = 0 := by rw [← inv y,ha,za,zero_mul]
        rw [zero,zero_mul]
      · exact ⟨a⁻¹,fun x => by
          rw [eq_inv_mul_iff_mul_eq₀ za,← ha,inv]⟩ }
  refine .inr ⟨K,inferInstance,inferInstance,inferInstance,⟨⟨e,?_,C,fun _ => Iff.rfl,?_,?_⟩⟩⟩
  · rintro ⟨_,g,rfl⟩
    obtain ⟨c,σ,nc,h⟩ := semi g
    obtain ⟨i,hi⟩ := frobPower (p := p) σ
    exact ⟨c,i,nc,fun x => (h x).trans (by rw [hi])⟩
  · exact fun B st => irr B fun g hg => st ⟨ρ g,g,rfl⟩ hg
  · intro d
    apply cop
    let f : AutA A → Equiv.Perm A := fun g => g.toEquiv
    have inj : Function.Injective (fun g : ρ.range => f g.val) := fun a b h =>
      Subtype.ext (LinearEquiv.ext fun x => Equiv.congr_fun h x)
    have im : {j | j ∈ (MulAction.toPermHom H A).range ∧ ∃ c : K, ∀ x : A, e (j x) = c * e x} =
        (fun g : ρ.range => f g.val) '' (C : Set ρ.range) := by
      ext j
      constructor
      · rintro ⟨⟨g,rfl⟩,c,h⟩
        exact ⟨⟨ρ g,g,rfl⟩,⟨c,h⟩,Equiv.ext fun _ => rfl⟩
      · rintro ⟨⟨_,g,rfl⟩,⟨c,h⟩,rfl⟩
        exact ⟨⟨g,Equiv.ext fun _ => rfl⟩,c,h⟩
    rw [im,Set.ncard_image_of_injective _ inj]
    exact d

variable {J : Subgroup (AutA A)} {p : ℕ} {K : Type} [Field K]

theorem Semi.derived_le (d : Semi J s p K) : derivedSeries J 1 ≤ d.C := by
  apply Subgroup.commutator_le.mpr
  intro g _ h _
  obtain ⟨a,i,ha,ag⟩ := d.action g
  obtain ⟨b,j,hb,bh⟩ := d.action h
  apply (d.scalar _).mpr
  refine ⟨(a * b ^ (p ^ i)) / (b * a ^ (p ^ j)), fun x => ?_⟩
  obtain ⟨w,rfl⟩ := (h*g).val.surjective x
  have he : ⁅g,h⁆ * (h*g) = g*h := by simp [commutatorElement_def,mul_assoc]
  rw [← LinearEquiv.mul_apply, ← J.coe_mul, he]
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, ag, bh, mul_pow, ← pow_mul]
  rw [Nat.mul_comm (p ^ i), ← mul_assoc, ← mul_assoc b, ← mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero hb (pow_ne_zero _ ha))]

theorem Semi.metabelian (d : Semi J s p K) : derivedSeries J 2 = ⊥ := by
  apply eq_bot_iff.mpr
  apply Subgroup.commutator_le.mpr
  intro g hg h hh
  obtain ⟨a,ha⟩ := (d.scalar g).mp (d.derived_le hg)
  obtain ⟨b,hb⟩ := (d.scalar h).mp (d.derived_le hh)
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply d.coord.injective
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply,ha,hb,mul_left_comm a b]

end Lewis

namespace Lewis
variable {H A : Type} [Group H] [AddCommGroup A] {s : ℕ}

theorem inside {P : Subgroup H} (hp : IsPGroup s P) (S : Sylow s H)
    (h : P ≤ Subgroup.normalizer (S : Set H)) : P ≤ S := by
  exact inf_eq_left.mp ((hp.inf_normalizer_sylow S).symm.trans (inf_eq_left.mpr h))

theorem point_unique {ρ : H →* AutA A} {x : A} (p : Point ρ s x) :
    ∃! S : Sylow s H, ∀ g ∈ S, ρ g x = x := by
  obtain ⟨S,fix,norm⟩ := p
  refine ⟨S,fix,fun T ht => Sylow.ext ?_⟩
  exact Eq.symm <| T.is_maximal' S.isPGroup' (inside T.isPGroup' S (fun g h => norm g (ht g h)))

theorem faithfulHypotheses [Finite H] {ρ : H →* AutA A} (p : s.Prime)
    (div : s ∣ Nat.card ρ.range) (h : Points ρ s) :
    s ∣ Nat.card ρ.range ∧ ∀ x : A, x ≠ 0 →
      ∃! S : Sylow s ρ.range, ∀ g ∈ S, g.val x = x :=
  ⟨div,fun x hx => point_unique (imagePoints p h x hx)⟩

end Lewis
