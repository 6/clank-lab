import LewisFitting.Primitive
import LewisFitting.SylowPair

/- Detect the Galois part on a scalar of
primitive prime order by reducing the Frobenius exponent. -/
namespace Lewis
variable {A F : Type} [AddCommGroup A] [Field F] {J : Subgroup (AutA A)}
  {s t n z : ℕ} (d : Semi J s t F)

theorem Semi.powers {a : J} {c : F} (sc : ∀ x, d.coord (a.val x) = c * d.coord x)
    (k : ℕ) (x : A) : d.coord ((a^k).val x) = c^k * d.coord x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Subgroup.coe_mul,LinearEquiv.mul_apply,sc,ih,pow_succ',mul_assoc]

theorem Semi.conjPow {a : J} (ha : a ∈ d.C) (g : J) :
    ∃ i : ℕ, g*a = a^(t^i)*g ∧ ∃ b : F, ∀ x, d.coord (g.val x) = b * d.coord x ^ (t^i) := by
  obtain ⟨b,i,_,h⟩ := d.action g
  obtain ⟨c,k⟩ := (d.scalar a).mp ha
  refine ⟨i,?_,b,h⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply d.coord.injective
  rw [Subgroup.coe_mul,LinearEquiv.mul_apply,h,k,mul_pow,Subgroup.coe_mul,
    LinearEquiv.mul_apply,d.powers k,h,mul_left_comm b]

theorem Semi.center [Finite F] (size : Nat.card A = t^n) (hn : 0 < n)
    (pr : primitive t n z) {a : J} (ha : a ∈ d.C) (ord : orderOf a = z)
    (g : J) (eq : g*a = a*g) : g ∈ d.C := by
  obtain ⟨i,u,b,h⟩ := d.conjPow ha g
  have key : t^i % z = 1 := by
    rw [eq] at u
    have e := pow_eq_pow_iff_modEq.mp (show a^(t^i) = a^1 from
      (mul_right_cancel u).symm.trans (pow_one _).symm)
    rw [ord] at e
    unfold Nat.ModEq at e
    exact e.trans (Nat.mod_eq_of_lt pr.1.one_lt)
  have mod : t^(i%n) % z = 1 := by
    rw [← Nat.mod_add_div i n,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (t^n),pr.2.2.1,
      one_pow,Nat.mod_eq_of_lt pr.1.one_lt,mul_one,Nat.mod_mod] at key
    exact key
  have zero : i%n = 0 := by
    by_contra ne
    exact pr.2.2.2 _ (Nat.pos_of_ne_zero ne) (Nat.mod_lt i hn) mod
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero zero
  let : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = t^n := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_congr d.coord.toEquiv,size]
  apply (d.scalar g).mpr
  exact ⟨b,fun x => by rw [h,pow_mul,← card,FiniteField.pow_card_pow]⟩

open scoped commutatorElement

theorem Semi.stable {a : J} (ha : a ∈ d.C) : (Subgroup.zpowers a).Normal := by
  constructor
  intro x hx g
  obtain ⟨i,u,_⟩ := d.conjPow ha g
  have e : MulAut.conj g a = a^(t^i) := by
    rw [MulAut.conj_apply,u,mul_inv_cancel_right]
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  change MulAut.conj g (a^k) ∈ _
  rw [map_zpow,e]
  exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _) _

variable {H B : Type} [Group H] [Finite H] [AddCommGroup B]
    {ρ : H →* AutA A} {τ : H →* AutA B}

theorem outside (p : s.Prime) (div : s ∣ Nat.card ρ.range) (d : Semi ρ.range s t F)
    (Y : Sylow s H) : ∃ h ∈ Y, ρ.rangeRestrict h ∉ d.C := by
  let : Fact s.Prime := ⟨p⟩
  let : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  by_contra! all
  let S := Y.mapSurjective ρ.rangeRestrict_surjective
  have le : (S : Subgroup ρ.range) ≤ d.C := by
    rintro _ ⟨h,hh,rfl⟩
    exact all h hh
  exact d.coprime (dvd_trans (S.dvd_card_of_dvd_card div) (Subgroup.card_dvd_of_le le))

/-- A nontrivial element of a Sylow `s`-subgroup is not a scalar. -/
theorem outsideAll (p : s.Prime) (d : Semi ρ.range s t F) (Y : Sylow s H) {k : H}
    (hk : k ∈ Y) (nk : ρ.rangeRestrict k ≠ 1) : ρ.rangeRestrict k ∉ d.C := by
  let : Fact s.Prime := ⟨p⟩
  let : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  intro hc
  obtain ⟨n,hn⟩ := Y.isPGroup' ⟨k,hk⟩
  have u : ρ.rangeRestrict k ^ (s^n) = 1 := by
    rw [← map_pow,show k^(s^n) = 1 from congrArg Subtype.val hn,map_one]
  have cop : (orderOf (ρ.rangeRestrict k)).Coprime (Nat.card d.C) :=
    ((p.coprime_iff_not_dvd.mpr d.coprime).pow_left n).of_dvd_left (orderOf_dvd_of_pow_eq_one u)
  have dv : orderOf (ρ.rangeRestrict k) ∣ Nat.card d.C := by
    have := orderOf_dvd_natCard (⟨_,hc⟩ : d.C)
    rwa [← Subgroup.orderOf_coe] at this
  exact nk (orderOf_eq_one_iff.mp (cop.eq_one_of_dvd dv))

theorem Semi.lift [Finite F] (d : Semi ρ.range s t F) (size : Nat.card A = t^n)
    (hn : 0 < n) (pr : primitive t n z) (dz : z ∣ Nat.card d.C)
    (ps : s.Prime) (div : s ∣ Nat.card ρ.range)
    (faith : ρ.ker ⊓ τ.ker = ⊥) (kill : ∀ Y : Sylow s H, (Y : Subgroup H) ≤ τ.ker) :
    ∃ Z : Subgroup H, Z.Normal ∧ Nat.card Z = z ∧ ¬ Z ≤ ρ.ker ∧
      (∀ Y : Sylow s H, ∀ a ∈ Z, a ≠ 1 → ∃ h ∈ Y, a*h ≠ h*a) ∧
      ∀ Y : Sylow s H, ∀ k ∈ Y, k ≠ 1 → ∃ a ∈ Z, a*k ≠ k*a := by
  let : Fact z.Prime := ⟨pr.1⟩
  let : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  let : Fintype d.C := Fintype.ofFinite _
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card z (by rwa [← Nat.card_eq_fintype_card])
    (G := d.C)
  let U := Subgroup.zpowers u.val
  have ord : orderOf u.val = z := (Subgroup.orderOf_coe u).trans hu
  let : U.Normal := d.stable u.property
  let f := ρ.rangeRestrict
  let Z := U.comap f ⊓ τ.ker
  have inj (x : H) (hx : x ∈ Z) (eq : f x = 1) : x = 1 := by
    have h : x ∈ ρ.ker ⊓ τ.ker := ⟨congrArg Subtype.val eq,hx.2⟩
    rwa [faith,Subgroup.mem_bot] at h
  have bound : Nat.card Z ∣ z := by
    let j := (f.comp Z.subtype).codRestrict U (fun x => x.property.1)
    have ji : Function.Injective j := by
      apply (injective_iff_map_eq_one j).mpr
      exact fun x e => Subtype.ext (inj x.val x.property (congrArg Subtype.val e))
    rw [← ord,← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_injective j ji
  obtain ⟨h,hh,out⟩ := outside ps div d (Classical.arbitrary _)
  obtain ⟨a,ha⟩ := ρ.rangeRestrict_surjective u.val
  have c : ⁅h,a⁆ ∈ Z := by
    refine ⟨?_,Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator
      (kill _ hh) (Subgroup.mem_top a))⟩
    change ρ.rangeRestrict ⁅h,a⁆ ∈ U
    rw [map_commutatorElement,ha]
    exact Subgroup.commutator_le_right ⊤ U
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_zpowers _))
  have ne : ⁅h,a⁆ ≠ 1 := by
    intro eq
    apply out
    apply d.center size hn pr u.property ord
    rw [← ha,← map_mul,← map_mul,commutatorElement_eq_one_iff_mul_comm.mp eq]
  have ordZ (x : H) (hx : x ∈ Z) (nx : x ≠ 1) : orderOf (f x) = z :=
    ((Nat.dvd_prime pr.1).mp ((orderOf_dvd_of_mem_zpowers (show f x ∈ U from hx.1)).trans
      (dvd_of_eq ord))).resolve_left (fun e => nx (inj _ hx (orderOf_eq_one_iff.mp e)))
  refine ⟨Z,by unfold Z; infer_instance,?_,?_,?_,?_⟩
  · exact ((Nat.dvd_prime pr.1).mp bound).resolve_left (fun e =>
      ne (Subgroup.mem_bot.mp ((Subgroup.eq_bot_of_card_eq Z e) ▸ c)))
  · exact fun le => ne (inj _ c (Subtype.ext (le c)))
  · intro Y x hx nx
    obtain ⟨k,hk,nk⟩ := outside ps div d Y
    refine ⟨k,hk,fun eq => nk (d.center size hn pr
      ((Subgroup.zpowers_le.mpr u.property) (show f x ∈ U from hx.1)) (ordZ x hx nx) _ ?_)⟩
    change f k * f x = f x * f k
    rw [← map_mul,← map_mul,eq]
  · intro Y k hk nk
    have nf : f k ≠ 1 := by
      intro e
      have m : k ∈ ρ.ker ⊓ τ.ker := ⟨congrArg Subtype.val e,kill Y hk⟩
      rw [faith,Subgroup.mem_bot] at m
      exact nk m
    refine ⟨_,c,fun eq => outsideAll ps d Y hk nf (d.center size hn pr
      ((Subgroup.zpowers_le.mpr u.property) (show f ⁅h,a⁆ ∈ U from c.1)) (ordZ _ c ne) _ ?_)⟩
    change f k * f ⁅h,a⁆ = f ⁅h,a⁆ * f k
    rw [← map_mul,← map_mul,eq]

end Lewis
