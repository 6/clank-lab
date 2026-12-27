import LewisFitting.Basic
import LewisFitting.Nine

/- Both restrictions use the same descent. -/
namespace Lewis
open scoped commutatorElement
variable {H K A B : Type} [Group H] [Group K] [AddCommGroup A] [AddCommGroup B]
  {b : ℕ}

def quiet (K : Type) [Group K] (b : ℕ) : Prop :=
  ¬ (divides (derivedSeries K 2) b ∨ movesDerived K b)

theorem pElement {g : H} (p : b.Prime) (h : ∃ n : ℕ, g ^ (b ^ n) = 1) :
    ∃ S : Sylow b H, g ∈ S := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow p).mp (orderOf_dvd_of_pow_eq_one hn)
  have hp : IsPGroup b (Subgroup.zpowers g) := IsPGroup.of_card ((Nat.card_zpowers g).trans hk)
  obtain ⟨S,hS⟩ := hp.exists_le_sylow
  exact ⟨S,hS (Subgroup.mem_zpowers g)⟩

theorem descent [Finite H] [Finite K] {f : H →* K} (hf : Function.Surjective f)
    (p : b.Prime) (h : ∀ S : Sylow b H,
      derivedSeries H 2 ⊓ (S : Subgroup H) ≤ f.ker ∧ ⁅derivedSeries H 2,(S : Subgroup H)⁆ ≤ f.ker) :
    quiet K b := by
  let : Fact b.Prime := ⟨p⟩
  rintro (⟨_,hd⟩|⟨g,hg,x,hx,ne⟩)
  · let D := derivedSeries H 2
    let E := derivedSeries K 2
    let d := (f.comp D.subtype).codRestrict E (fun y =>
      map_derivedSeries_le_derivedSeries f 2 (Subgroup.mem_map.mpr ⟨_,y.property,rfl⟩))
    have surj : Function.Surjective d := by
      intro y
      obtain ⟨x,hx,eq⟩ := Subgroup.mem_map.mp
        (show y.val ∈ D.map f by unfold D; rw [map_derivedSeries_eq hf]; exact y.property)
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
    let P : Sylow b D := Classical.arbitrary _
    obtain ⟨S,hS⟩ := (P.isPGroup'.map D.subtype).exists_le_sylow
    have he : (P.mapSurjective surj : Subgroup E) = ⊥ := by
      apply (Subgroup.map_eq_bot_iff (P : Subgroup D)).mpr
      intro x hx
      exact Subtype.ext ((h S).1 ⟨x.property,hS (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩)⟩)
    have dvd := (P.mapSurjective surj).dvd_card_of_dvd_card hd
    rw [he,Subgroup.card_bot] at dvd
    exact p.not_dvd_one dvd
  · obtain ⟨T,hT⟩ := pElement p hg
    obtain ⟨S,rfl⟩ := Sylow.mapSurjective_surjective hf b T
    have hc := (Subgroup.map_eq_bot_iff _).mpr (h S).2
    rw [Subgroup.map_commutator,map_derivedSeries_eq hf] at hc
    exact ne (commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.commutator_le.mp (le_of_eq hc) x hx g hT)).symm

theorem normalMeet (E : Subgroup H) [en : E.Normal] (S : Sylow b H)
    (h : E ≤ Subgroup.normalizer (S : Set H)) : (E ⊓ (S : Subgroup H)).Normal := by
  constructor
  intro x hx g
  let f := (MulAut.conj g).toMonoidHom
  have k : (E ⊓ (S : Subgroup H)).map f ≤ E := by
    rintro _ ⟨y,hy,rfl⟩
    exact en.conj_mem y hy.1 g
  exact ⟨en.conj_mem x hx.1 g,inside (S.isPGroup'.to_inf_right.map f) S (k.trans h)
    (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩)⟩

theorem allNorm [Finite H] [Fact b.Prime] {E : Subgroup H} [en : E.Normal]
    (S : Sylow b H) (h : E ≤ Subgroup.normalizer (S : Set H)) (T : Sylow b H) :
    E ≤ Subgroup.normalizer (T : Set H) := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq H S T
  intro x hx
  have eq := Sylow.smul_eq_iff_mem_normalizer.mpr (h (en.conj_mem x hx g⁻¹))
  have u := congrArg (fun P : Sylow b H => g • P) eq
  simp only [← mul_smul, ← mul_assoc, mul_inv_cancel,one_mul,inv_inv] at u
  exact Sylow.smul_eq_iff_mem_normalizer.mp (by rw [← mul_smul]; exact u)

theorem noImage [Finite H] [Finite K] [Fact b.Prime] {f : H →* K}
    (nd : ¬ b ∣ Nat.card K) (S : Sylow b H) : (S : Subgroup H) ≤ f.ker := by
  apply (Subgroup.map_eq_bot_iff _).mp
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp (S.isPGroup'.map f)
  cases n with
  | zero => exact Subgroup.eq_bot_of_card_eq _ (hn.trans (pow_zero _))
  | succ n =>
    exact False.elim (nd (dvd_trans (hn.symm ▸ dvd_pow_self b (Nat.succ_ne_zero n) :
      b ∣ Nat.card ((S : Subgroup H).map f)) (Subgroup.card_subgroup_dvd_card _)))

theorem expUnique [Nontrivial A] {p : ℕ} (hp : p.Prime) (hb : b.Prime)
    (ha : ∀ x : A, p • x = 0) (hc : ∀ x : A, b • x = 0) : p = b := by
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  have u : addOrderOf x ≠ 1 := by
    intro e
    have f := addOrderOf_nsmul_eq_zero x
    rw [e,one_nsmul] at f
    exact hx f
  exact ((Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero (ha x)) |>.resolve_left u).symm.trans
    (((Nat.dvd_prime hb).mp (addOrderOf_dvd_of_nsmul_eq_zero (hc x))).resolve_left u)

abbrev proj (H : Type) [Group H] := QuotientGroup.mk' (fit H)

theorem killed [Finite K] [Fact b.Prime] {E : Subgroup H} (he : E.Normal)
    (hp : IsPGroup b E) {f : H →* K} (hf : Function.Surjective f) :
    E ≤ ((proj K).comp f).ker := by
  have h : E.map f ≤ fit K := le_sSup (s := {N : Subgroup K | N.Normal ∧ Group.IsNilpotent N})
    (a := E.map f) ⟨he.map f hf,(hp.map f).isNilpotent⟩
  rw [← QuotientGroup.ker_mk' (fit K)] at h
  exact Subgroup.map_le_iff_le_comap.mp h

theorem restrictionIIAction [HasCDPS36] [Finite H] [Finite K] [Finite A] [Nontrivial A] [Group.IsSolvable H]
    {p : ℕ} (hp : p.Prime) (hb : b.Prime) (ne : p ≠ b) (ex : ∀ x : A, p • x = 0)
    {ρ : H →* AutA A} (points : Points ρ b) {f : H →* K} (hf : Function.Surjective f) :
    quiet (up K) b := by
  let : Fact b.Prime := ⟨hb⟩
  let : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  obtain ⟨a,ha⟩ := exists_ne (0 : A)
  obtain ⟨T,_,hn⟩ := points a ha
  have norm : ρ.ker ≤ Subgroup.normalizer (T : Set H) := by
    intro g hg
    apply hn
    rw [MonoidHom.mem_ker.mp hg]
    rfl
  apply descent (f := (proj K).comp f) ((QuotientGroup.mk'_surjective (fit K)).comp hf) hb
  intro S
  have en := allNorm T norm S
  have hn' := normalMeet _ S en
  have kill := killed hn' S.isPGroup'.to_inf_right hf
  by_cases d : b ∣ Nat.card ρ.range
  · obtain ⟨q,hq,eq,alt⟩ := classify hb d points
    have hm : derivedSeries ρ.range 2 = ⊥ := by
      rcases alt with ⟨e1,e2,_⟩|⟨L,_,_,_,⟨semi⟩⟩
      · exact False.elim (ne ((expUnique hp hq ex eq).trans (e1.trans e2.symm)))
      · exact semi.metabelian
    have sub : derivedSeries H 2 ≤ ρ.ker := by
      have k := (Subgroup.map_eq_bot_iff _).mp
        ((map_derivedSeries_eq ρ.rangeRestrict_surjective 2).trans hm)
      exact fun x hx => congrArg Subtype.val (MonoidHom.mem_ker.mp (k hx))
    refine ⟨(inf_le_inf_right _ sub).trans kill, le_trans ?_ kill⟩
    apply le_inf ((Subgroup.commutator_le_left _ _).trans sub)
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    rw [commutatorElement_def]
    exact (S : Subgroup H).mul_mem
      ((Subgroup.mem_normalizer_iff.mp (en (sub hx)) y).mp hy) ((S : Subgroup H).inv_mem hy)
  · have sub : (S : Subgroup H) ≤ ρ.ker := fun x hx =>
      congrArg Subtype.val (MonoidHom.mem_ker.mp (noImage (f := ρ.rangeRestrict) d S hx))
    rw [inf_eq_right.mpr sub] at hn' kill
    exact ⟨inf_le_right.trans kill,(Subgroup.commutator_le_right _ _).trans kill⟩

def abel (P : Subgroup H) : Prop := ∀ x ∈ P, ∀ y ∈ P, x*y = y*x

theorem conjugateAll [Finite H] [Fact b.Prime] {P : Sylow b H} (T : Sylow b H) :
    ∃ g : H, (T : Subgroup H) = (P : Subgroup H).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq H P T
  exact ⟨g,rfl⟩

theorem abelMap {P : Subgroup H} (a : abel P) (f : H →* K) : abel (P.map f) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [← map_mul,← map_mul,a x hx y hy]

theorem abelQuot [Finite H] [Fact b.Prime] {P : Sylow b H} (a : abel (P : Subgroup H))
    {f : H →* K} (hf : Function.Surjective f) (T : Sylow b K) : abel (T : Subgroup K) := by
  obtain ⟨S,rfl⟩ := Sylow.mapSurjective_surjective hf b T
  apply abelMap (P := (S : Subgroup H)) _ f
  obtain ⟨g,eq⟩ := conjugateAll (P := P) S
  rw [eq]
  exact abelMap a _

def Combined (ρ : H →* AutA A) (τ : H →* AutA B) (b : ℕ) : Prop :=
  ∀ x : A, x ≠ 0 → ∀ w : B, ∃ S : Sylow b H, (∀ g ∈ S, ρ g x = x ∧ τ g w = w) ∧
    ∀ g, ρ g x = x → τ g w = w → g ∈ Subgroup.normalizer (S : Set H)

variable {ρ : H →* AutA A} {τ : H →* AutA B}

theorem Combined.points (h : Combined ρ τ b) : Points ρ b := by
  intro x hx
  obtain ⟨S,f,n⟩ := h x hx 0
  exact ⟨S,fun g hg => (f g hg).1,fun g hg => n g hg (map_zero _)⟩

theorem Combined.trivial [Nontrivial A] [Finite H] [Fact b.Prime]
    (h : Combined ρ τ b) (S : Sylow b H) : (S : Subgroup H) ≤ τ.ker := by
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  obtain ⟨P,_,uniq⟩ := point_unique (h.points x hx)
  have hp : (P : Subgroup H) ≤ τ.ker := by
    intro g hg
    apply LinearEquiv.ext
    intro w
    obtain ⟨Q,hq,_⟩ := h x hx w
    have e := uniq Q (fun k hk => (hq k hk).1)
    subst Q
    exact (hq g hg).2
  obtain ⟨g,eq⟩ := conjugateAll (P := P) S
  rw [eq]
  rintro _ ⟨x,hx,rfl⟩
  exact (inferInstance : τ.ker.Normal).conj_mem _ (hp hx) g

theorem Combined.div [Finite H] [Nontrivial A] [Fact b.Prime]
    (h : Combined ρ τ b) (faith : ρ.ker ⊓ τ.ker = ⊥) (hd : b ∣ Nat.card H) :
    b ∣ Nat.card ρ.range := by
  let : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  by_contra no
  let P : Sylow b H := Classical.arbitrary _
  have ha := noImage (f := ρ.rangeRestrict) no P
  rw [MonoidHom.ker_rangeRestrict] at ha
  have bot := eq_bot_iff.mpr ((le_inf ha (h.trivial P)).trans (le_of_eq faith))
  have d := P.dvd_card_of_dvd_card hd
  rw [bot,Subgroup.card_bot] at d
  exact (Fact.out : b.Prime).not_dvd_one d

def cut (τ : H →* AutA B) := derivedSeries H 2 ⊓ τ.ker
instance : (cut τ).Normal := by unfold cut; infer_instance

theorem cutPush (ρ : H →* AutA A) (τ : H →* AutA B) :
    (cut τ).map ρ.rangeRestrict ≤ derivedSeries ρ.range 2 :=
  (Subgroup.map_mono (show cut τ ≤ derivedSeries H 2 from inf_le_left)).trans
    (map_derivedSeries_le_derivedSeries _ _)

theorem cutBack (faith : ρ.ker ⊓ τ.ker = ⊥) {g : H} (hg : g ∈ cut τ)
    (eq : ρ.rangeRestrict g = 1) : g = 1 := by
  have h : g ∈ ρ.ker ⊓ τ.ker := ⟨congrArg Subtype.val eq,hg.2⟩
  rwa [faith, Subgroup.mem_bot] at h

theorem cutCases [HasCDPS36] [Finite H] [Group.IsSolvable H] [Nontrivial A] [Finite A]
    (p : b.Prime) (hd : b ∣ Nat.card H) (faith : ρ.ker ⊓ τ.ker = ⊥)
    (h : Combined ρ τ b) :
    (b = 3 ∧ Nat.card A = 9 ∧ IsPGroup 2 (cut τ)) ∨
    (cut τ = ⊥ ∧ derivedSeries ρ.range 2 = ⊥) := by
  let : Fact b.Prime := ⟨p⟩
  obtain ⟨q,_,ex,alt⟩ := classify p (h.div faith hd) h.points
  rcases alt with ⟨rfl',eb,ha⟩|⟨L,_,_,_,⟨semi⟩⟩
  · subst q
    refine Or.inl ⟨eb,ha,?_⟩
    intro g
    have hg := cutPush ρ τ (Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩)
    obtain ⟨n,hn⟩ := exceptional ha ex ρ.range ⟨_,hg⟩
    refine ⟨n,Subtype.ext (cutBack faith (g ^ (2 ^ n)).property ?_)⟩
    rw [Subgroup.coe_pow,map_pow]
    exact congrArg Subtype.val hn
  · refine Or.inr ⟨eq_bot_iff.mpr ?_,semi.metabelian⟩
    intro g hg
    apply cutBack faith hg
    have k := cutPush ρ τ (Subgroup.mem_map.mpr ⟨g,hg,rfl⟩)
    rwa [semi.metabelian,Subgroup.mem_bot] at k

theorem restrictionIAction [HasCDPS36] [Finite H] [Group.IsSolvable H] [Nontrivial A] [Finite A]
    (p : b.Prime) (hd : b ∣ Nat.card H) (faith : ρ.ker ⊓ τ.ker = ⊥)
    (h : Combined ρ τ b) : quiet (up H) b ∧ ¬ divides (derivedSeries H 2) b := by
  let : Fact b.Prime := ⟨p⟩
  have pair : cut τ ≤ fit H ∧ ∀ S : Sylow b H, derivedSeries H 2 ⊓ (S : Subgroup H) = ⊥ := by
    have sub (S : Sylow b H) : derivedSeries H 2 ⊓ (S : Subgroup H) ≤ cut τ :=
      inf_le_inf_left _ (h.trivial S)
    rcases cutCases p hd faith h with ⟨e,_,hp⟩|⟨eq,_⟩
    · refine ⟨le_sSup (s := {N : Subgroup H | N.Normal ∧ Group.IsNilpotent N})
        (a := cut τ) ⟨inferInstance,hp.isNilpotent⟩, fun S => ?_⟩
      exact eq_bot_iff.mpr ((le_inf (sub S) inf_le_right).trans
        (IsPGroup.disjoint_of_ne 2 b (by rw [e]; decide) _ _ hp S.isPGroup').le_bot)
    · rw [eq]
      exact ⟨bot_le,fun S => eq_bot_iff.mpr ((sub S).trans (le_of_eq eq))⟩
  constructor
  · apply descent (QuotientGroup.mk'_surjective (fit H)) p
    intro S
    rw [pair.2 S,QuotientGroup.ker_mk']
    exact ⟨bot_le,(le_inf (Subgroup.commutator_le_left _ _)
      ((Subgroup.commutator_mono le_rfl (h.trivial S)).trans
        (Subgroup.commutator_le_right _ _))).trans pair.1⟩
  · rintro ⟨_,d⟩
    let D := derivedSeries H 2
    let P : Sylow b D := Classical.arbitrary _
    obtain ⟨S,hs⟩ := (P.isPGroup'.map D.subtype).exists_le_sylow
    have bot : (P : Subgroup D) = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have k : x.val ∈ derivedSeries H 2 ⊓ (S : Subgroup H) :=
        ⟨x.property,hs (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩)⟩
      rw [pair.2 S,Subgroup.mem_bot] at k
      exact Subtype.ext k
    have hd' := P.dvd_card_of_dvd_card d
    rw [bot,Subgroup.card_bot] at hd'
    exact p.not_dvd_one hd'

end Lewis
