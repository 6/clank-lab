import LewisFitting.Ito

/- The missing prime, its Sylow subgroup and
the exponent-p dual of the second lower central factor. -/
namespace Lewis
open Subgroup
open scoped commutatorElement
noncomputable section
variable {X : Type} [Group X] {p : ℕ} [Fact p.Prime]

theorem normalFactor [Finite X] (v : vertex X p) (no : ¬ divides (up X) p) :
    ∃ P D : Subgroup X, P.Normal ∧ P ≤ fit X ∧ IsPGroup p P ∧ ¬abel P ∧
      IsComplement' P D ∧ ¬ p ∣ Nat.card D := by
  let S := Classical.arbitrary (Sylow p (fit X))
  have : (S : Subgroup (fit X)).Characteristic := S.characteristic_of_normal inferInstance
  let P := (S : Subgroup (fit X)).map (fit X).subtype
  have nd : ¬p ∣ P.index := by
    unfold P
    rw [index_map_subtype]
    exact v.1.not_dvd_mul S.not_dvd_index fun d => no ⟨v.1,d⟩
  have hp : IsPGroup p P := S.isPGroup'.map _
  obtain ⟨D,hD⟩ := exists_right_complement'_of_coprime (N := P) (hp.toSylow nd).card_coprime_index
  refine ⟨P,D,inferInstance,map_subtype_le _,hp,?_,hD,by rw [← hD.symm.index_eq_card]; exact nd⟩
  intro ab
  obtain ⟨d,⟨ρ,i⟩,dd⟩ := v.2
  apply nd
  let := Fintype.ofFinite X
  exact dvd_trans dd (by simpa using Ito.dvd ρ ab)

namespace Central
variable (P : Subgroup X) [P.Normal]
abbrev N := ⁅P,P⁆
abbrev L := ⁅N P,P⁆

def chars (p : ℕ) : Subgroup (N P →* ℂˣ) where
  carrier := {χ | (∀ x, χ x ^ p = 1) ∧ ∀ x : N P, x.val ∈ L P → χ x = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    exact ⟨fun x => by rw [MonoidHom.mul_apply,mul_pow,ha.1,hb.1,one_mul],
      fun x hx => by rw [MonoidHom.mul_apply,ha.2 x hx,hb.2 x hx,one_mul]⟩
  inv_mem' := by
    intro a ha
    exact ⟨fun x => by rw [MonoidHom.inv_apply,inv_pow,ha.1,inv_one],
      fun x hx => by rw [MonoidHom.inv_apply,ha.2 x hx,inv_one]⟩

theorem proper [Group.IsNilpotent P] (ne : ¬abel P) : ¬ N P ≤ L P := by
  intro le
  have h (n : ℕ) : N P ≤ P.lowerCentralSeries n := by
    induction n with
    | zero => exact commutator_le_left _ _
    | succ n ih => exact le.trans (commutator_mono ih le_rfl)
  have b := h (Group.nilpotencyClass P)
  rw [lowerCentralSeries_eq_bot_of_nilpotencyClass_le le_rfl] at b
  exact ne fun x hx y hy => commutatorElement_eq_one_iff_mul_comm.mp
    (mem_bot.mp (b (commutator_mem_commutator hx hy)))

theorem charsNontrivial [Finite X] (hp : IsPGroup p P) (ne : ¬abel P) :
    Nontrivial (chars P p) := by
  have := hp.isNilpotent
  let U := (L P).subgroupOf (N P)
  let q := QuotientGroup.mk' U
  have sur := QuotientGroup.mk'_surjective U
  let W := N P ⧸ U
  have : Nontrivial W := QuotientGroup.nontrivial_iff.mpr
    (fun e => proper P ne (subgroupOf_eq_top.mp e))
  have comm (x y : W) : x*y = y*x := by
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨b,rfl⟩ := sur y
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (show ⁅a.val,b.val⁆ ∈ L P from
      commutator_mem_commutator a.property (commutator_le_left P P b.property))
  let : CommGroup W := { show Group W from inferInstance with mul_comm := comm }
  have hw : IsPGroup p W := (hp.to_le (commutator_le_left P P)).to_quotient U
  obtain ⟨w,hw'⟩ := exists_ne (1 : W)
  have d : p ∣ Nat.card W := by
    simpa using Summand.dvdPrimary (Fact.out : p.Prime) (hw.to_subgroup ⊤)
      (show w ∈ (⊤ : Subgroup W) from trivial) hw'
  have dc : p ∣ Nat.card (W →* ℂˣ) := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity W ℂ]; exact d
  let := Fintype.ofFinite (W →* ℂˣ)
  obtain ⟨χ,hχ⟩ := exists_prime_orderOf_dvd_card (G := W →* ℂˣ) p (by rwa [Fintype.card_eq_nat_card])
  have pow (x : W) : χ x ^ p = 1 := by
    rw [← MonoidHom.pow_apply,← hχ,pow_orderOf_eq_one]; rfl
  refine ⟨⟨⟨χ.comp q,fun x => pow _,fun x hx => ?_⟩,1,?_⟩⟩
  · rw [MonoidHom.comp_apply,show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx,map_one]
  intro e
  have eq : χ = 1 := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := sur x
    exact DFunLike.congr_fun (congrArg Subtype.val e) a
  exact (Fact.out : p.Prime).ne_one (hχ.symm.trans (orderOf_eq_one_iff.mpr eq))

abbrev A (p : ℕ) := Additive (chars P p)

omit [Fact p.Prime]
variable {P}
def turn (g : X) (f : A P p) : A P p :=
  Additive.ofMul ⟨f.toMul.val.comp (MulAut.conjNormal g (H := N P)).toMonoidHom,
    fun _ => f.toMul.property.1 _,fun _ hx => f.toMul.property.2 _
      ((show (L P).Normal from inferInstance).conj_mem _ hx g)⟩

omit [P.Normal] in
theorem Aext {x y : A P p} (h : ∀ a, x.toMul.val a = y.toMul.val a) : x = y :=
  Additive.toMul.injective (Subtype.ext (MonoidHom.ext h))

theorem turn_mul (g h : X) (f : A P p) :
    turn (g*h) f = turn h (turn g f) := by
  apply Aext
  intro a
  change f.toMul.val (MulAut.conjNormal (g*h) a) =
    f.toMul.val (MulAut.conjNormal g (MulAut.conjNormal h a))
  rw [map_mul]; rfl

theorem turn_one (f : A P p) : turn 1 f = f := by
  apply Aext
  intro a
  change f.toMul.val (MulAut.conjNormal 1 a) = _
  rw [map_one]; rfl

def action (P : Subgroup X) [P.Normal] (p : ℕ) (D : Subgroup X) : D →* AutA (A P p) where
  toFun g := AddEquiv.toIntLinearEquiv {
    toFun := turn g.val⁻¹
    invFun := turn g.val
    left_inv := fun f => by rw [← turn_mul,inv_mul_cancel,turn_one]
    right_inv := fun f => by rw [← turn_mul,mul_inv_cancel,turn_one]
    map_add' := fun _ _ => Aext (fun _ => rfl)
  }
  map_one' := LinearEquiv.ext fun f => by
    change turn (1 : X)⁻¹ f = f
    rw [inv_one,turn_one]
  map_mul' := fun g h => LinearEquiv.ext fun f => by
    change turn (g.val*h.val)⁻¹ f = turn g.val⁻¹ (turn h.val⁻¹ f)
    rw [mul_inv_rev,turn_mul]

theorem stable (x : A P p) {D : Subgroup X} (g : D) :
    g ∈ stab (action P p D) x ↔
      ∀ a, x.toMul.val (MulAut.conjNormal g.val a) = x.toMul.val a := by
  rw [← Subgroup.inv_mem_iff]
  change turn (g.val⁻¹)⁻¹ x = x ↔ _
  rw [inv_inv]
  exact ⟨fun h a => DFunLike.congr_fun (congrArg (fun z : A P p => z.toMul.val) h) a,
    fun h => Aext h⟩

theorem stableP (x : A P p) (g : P) (a : N P) :
    x.toMul.val (MulAut.conjNormal g.val a) = x.toMul.val a := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul]
  apply x.toMul.property.2
  change ⁅g.val,a.val⁆ ∈ L P
  rw [← commutatorElement_inv]
  exact (L P).inv_mem (commutator_mem_commutator a.property g.property)

omit [P.Normal] in
theorem expo (x : A P p) : p • x = 0 := by
  apply Aext
  intro a
  change (x.toMul.val ^ p) a = 1
  rw [MonoidHom.pow_apply]
  exact x.toMul.property.1 a

end Central
end
end Lewis
