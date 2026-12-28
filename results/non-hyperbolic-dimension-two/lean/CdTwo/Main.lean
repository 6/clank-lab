import CdTwo.Count
import CdTwo.Free
import CdTwo.Hyp
import CdTwo.Res
import CdTwo.Tors

/-!
The group, and the main theorem.

The four cited theorems are hypotheses of the main theorem, written as the propositions `CAT0Input`,
`FlatInput`, `HypInput` and `ExtInput`. None is an axiom.
-/

open Finset

namespace CdTwo

/-! ### Baumslag–Solitar groups -/

/-- `BS(p, q) = ⟨x, t | t x ^ p t⁻¹ = x ^ q⟩`. The generator `x` is `false`, and `t` is `true`. -/
abbrev BS (p q : ℤ) : Type := PresentedGroup
  ({FreeGroup.of true * FreeGroup.of false ^ p * (FreeGroup.of true)⁻¹ * (FreeGroup.of false ^ q)⁻¹} :
    Set (FreeGroup Bool))

/-- A free abelian subgroup of rank two. -/
def HasZ2 (G : Type) [Group G] : Prop :=
  ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f

/-- **Cited input I3** (Gardam, Kielak and Logan, Algebraically hyperbolic groups, Section 1 and Example
2.3, from Bridson and Haefliger, Corollary III.Γ.3.10). A torsion-free hyperbolic group has no free abelian
subgroup of rank two, and conjugate powers of a nontrivial element have equal absolute exponents. -/
def HypInput : Prop := ∀ (G : Type) [Group G], HypGroup G → (∀ x : G, IsOfFinOrder x → x = 1) →
  ¬ HasZ2 G ∧ ∀ (x t : G) (m n : ℤ), x ≠ 1 → t * x ^ m * t⁻¹ = x ^ n → |m| = |n|

/-- **Cited input I4** (Dahmani, Krishna M S and Mutanguha, Proposition 5.2). If `G` is hyperbolic and
some extension `G ⋊ ℤ` does not contain a copy of `ℤ²`, then `G` has a characteristic finite-index
subgroup that is a free product of closed surface groups and free groups. -/
def ExtInput : Prop := ∀ (G : Type) [Group G] (θ : Multiplicative ℤ →* MulAut G), HypGroup G →
  ¬ HasZ2 (G ⋊[θ] Multiplicative ℤ) →
  ∃ K : Subgroup G, K.Characteristic ∧ K.FiniteIndex ∧
    ∃ (I : Type) (A : I → Type) (_ : ∀ i, Group (A i)),
      (∀ i, IsSurf (A i) ∨ IsFree (A i)) ∧ Nonempty (K ≃* Monoid.CoprodI A)

namespace BS

variable {p q : ℤ}

/-- The generators. -/
def x : BS p q := PresentedGroup.of false
def t : BS p q := PresentedGroup.of true

lemma rel : (t : BS p q) * x ^ p * t⁻¹ = x ^ q := by
  have : (PresentedGroup.mk _ (FreeGroup.of true * FreeGroup.of false ^ p * (FreeGroup.of true)⁻¹ *
    (FreeGroup.of false ^ q)⁻¹) : BS p q) = 1 := PresentedGroup.one_of_mem rfl
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, map_zpow, mul_inv_eq_one] at this
  exact this

/-- Homomorphisms out of `BS(p, q)`. -/
lemma lift {K : Type} [Group K] (a b : K) (h : b * a ^ p * b⁻¹ = a ^ q) :
    ∃ f : BS p q →* K, f x = a ∧ f t = b := by
  refine ⟨PresentedGroup.toGroup (f := fun i => if i then b else a) ?_, ?_, ?_⟩
  · rintro r rfl
    simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]; exact h
  · exact PresentedGroup.toGroup.of _
  · exact PresentedGroup.toGroup.of _

/-- The base has infinite order: let it translate the line by one, and `t` scale by `q / p`. -/
lemma x_inf (hp : p ≠ 0) (hq : q ≠ 0) (k : ℤ) (h : (x : BS p q) ^ k = 1) : k = 0 := by
  have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  let a : Multiplicative ℚ →* Equiv.Perm ℚ :=
    { toFun := fun r => Equiv.addRight (Multiplicative.toAdd r)
      map_one' := by ext y; simp
      map_mul' := fun r s => by ext y; simp [add_comm, add_left_comm] }
  have ha : ∀ (k : ℤ) y, (a (Multiplicative.ofAdd 1) ^ k) y = y + k := fun k y => by
    rw [← MonoidHom.map_zpow, ← ofAdd_zsmul]; simp [a]
  let b : Equiv.Perm ℚ := Equiv.mulRight₀ ((q : ℚ) / p) (div_ne_zero hq' hp')
  obtain ⟨f, hf, -⟩ := lift (p := p) (q := q) (a (Multiplicative.ofAdd 1)) b (by
    rw [mul_inv_eq_iff_eq_mul]
    ext y
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, ha]
    show (y + p) * ((q : ℚ) / p) = y * ((q : ℚ) / p) + q
    field_simp)
  have h1 := congrArg f h
  rw [map_zpow, hf, MonoidHom.map_one] at h1
  have h2 := ha k 0
  rw [h1] at h2
  have h2 : (0 : ℚ) = 0 + k := h2
  rw [zero_add] at h2
  exact_mod_cast h2.symm

/-- With equal absolute exponents there is a free abelian subgroup of rank two. -/
lemma hasZ2 (hp : p ≠ 0) (hq : q ≠ 0) (h : |p| = |q|) : HasZ2 (BS p q) := by
  let u : BS p q := x ^ p
  let s : BS p q := t ^ 2
  have hsu : s * u = u * s := by
    have r : (t : BS p q) * u * t⁻¹ = x ^ q := rel
    have r2 : (t : BS p q) * (t * u * t⁻¹) * t⁻¹ = u := by
      rcases abs_eq_abs.mp h with e | e
      · have e1 : (x : BS p q) ^ q = u := congrArg (fun m => (x : BS p q) ^ m) e.symm
        rw [r, e1, r, e1]
      · have e1 : (x : BS p q) ^ q = u⁻¹ := by
          
          exact (congrArg (fun m => (x : BS p q) ^ m) (by omega : q = -p)).trans (zpow_neg _ _)
        have : (t : BS p q) * u⁻¹ * t⁻¹ = (t * u * t⁻¹)⁻¹ := by group
        rw [r, e1, this, r, e1, inv_inv]
    calc s * u = (t * (t * u * t⁻¹) * t⁻¹) * s := by
          show t ^ 2 * u = _ * t ^ 2; rw [pow_two]; group
      _ = u * s := by rw [r2]
  have hc : Commute u s := hsu.symm
  let f : Multiplicative (ℤ × ℤ) →* BS p q :=
    { toFun := fun z => u ^ (Multiplicative.toAdd z).1 * s ^ (Multiplicative.toAdd z).2
      map_one' := by simp
      map_mul' := fun z w => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add]
        have := (hc.zpow_zpow (Multiplicative.toAdd w).1 (Multiplicative.toAdd z).2).eq
        rw [mul_assoc, ← mul_assoc (u ^ _) (s ^ _) (s ^ _), this]; group }
  refine ⟨f, (injective_iff_map_eq_one f).mpr fun z hz => ?_⟩
  have hz : u ^ (Multiplicative.toAdd z).1 * s ^ (Multiplicative.toAdd z).2 = 1 := hz
  obtain ⟨g, gx, gt⟩ := lift (p := p) (q := q) (1 : Multiplicative ℤ) (Multiplicative.ofAdd 1)
    (by simp)
  have h2 : (Multiplicative.toAdd z).2 = 0 := by
    have := congrArg (fun y => Multiplicative.toAdd (g y)) hz
    simp only [u, s, map_mul, map_zpow, map_pow, gx, gt, one_zpow, one_mul, map_one, toAdd_zpow,
      toAdd_pow, toAdd_ofAdd, toAdd_one, smul_eq_mul, nsmul_eq_mul] at this
    push_cast at this; omega
  have h1 : (Multiplicative.toAdd z).1 = 0 := by
    rw [h2, zpow_zero, mul_one] at hz
    have hz : ((x : BS p q) ^ p) ^ (Multiplicative.toAdd z).1 = 1 := hz
    rw [← zpow_mul] at hz
    exact (mul_eq_zero.mp (x_inf hp hq _ hz)).resolve_left hp
  exact Multiplicative.toAdd.injective (Prod.ext h1 h2)

end BS

lemma HasZ2.map {G L : Type} [Group G] [Group L] (h : HasZ2 G) (f : G →* L)
    (hf : Function.Injective f) : HasZ2 L := by
  obtain ⟨g, hg⟩ := h; exact ⟨f.comp g, hf.comp hg⟩

/-- Subgroups of hyperbolic groups contain no Baumslag–Solitar group. -/
theorem no_BS (I3 : HypInput) {H G : Type} [Group H] [Group G] (hH : HypGroup H)
    (hT : ∀ x : H, IsOfFinOrder x → x = 1) (j : G →* H)
    (hj : Function.Injective j) {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ¬ ∃ f : BS p q →* G, Function.Injective f := by
  rintro ⟨f, hf⟩
  obtain ⟨h1, h2⟩ := I3 H hH hT
  let F := j.comp f
  have hF : Function.Injective F := hj.comp hf
  have ho : F BS.x ≠ 1 := fun h =>
    one_ne_zero (BS.x_inf hp hq 1 (hF (by rw [zpow_one, h, map_one])))
  have := h2 (F BS.x) (F BS.t) p q ho (by
    rw [← map_zpow, ← map_mul, ← map_inv, ← map_mul, BS.rel, map_zpow])
  exact h1 ((BS.hasZ2 hp hq this).map F hF)

/-! ### The fibre group -/

section fibre

variable {Z : Cx (Fin 3)} (B : Based Z)

lemma cross_ne {t : ℤ}
    (ht : 1 + Nat.card (B.Cr t 2) < Nat.card (B.Cr t 1) + Nat.card (B.Cr t 3)) :
    (B.U.cross t).Nonempty := by
  have key : ∀ k, 0 < Nat.card (B.Cr t k) → (B.U.cross t).Nonempty := by
    intro k hk
    obtain ⟨⟨⟨⟨c, m⟩, hc, ⟨a, ha⟩, h1, h2⟩⟩, -⟩ := Nat.card_pos_iff.mp hk
    have hc : (Z.col c).card = k := hc
    have ha : Multiplicative.toAdd (B.φ a) = m := ha
    subst ha
    refine ⟨(c, a), h1, ?_⟩
    show t < Multiplicative.toAdd (B.φ a) + B.pot (B.lv c) + ((Z.col c).card : ℤ)
    rw [hc]; exact h2
  rcases Nat.eq_zero_or_pos (Nat.card (B.Cr t 1)) with h | h
  · exact key 3 (by omega)
  · exact key 1 h

/-- The kernel of the height homomorphism is not hyperbolic, if some level has alternating sum above
one. -/
theorem not_hyp (I1 : CAT0Input) (I3 : HypInput) (I4 : ExtInput) (hf : Flag Z) [Finite Z.Cube]
    (D : ∀ ε, ConeData Z ε) (hH : HypGroup B.H)
    (hT : ∀ x : B.H, IsOfFinOrder x → x = 1) {t : ℤ} (hfin : ∀ k, Finite (B.Cr t k))
    (ht : 1 + Nat.card (B.Cr t 2) < Nat.card (B.Cr t 1) + Nat.card (B.Cr t 3)) :
    ¬ HypGroup B.N := by
  intro hN
  -- the semidirect product embeds in the deck group
  obtain ⟨h, h0, -, hh⟩ := B.period (D false)
  obtain ⟨a, ha⟩ := (hh h).mpr dvd_rfl
  let θ : Multiplicative ℤ →* MulAut B.N := zpowersHom _ (MulAut.conjNormal a)
  have hθ : ∀ (k : Multiplicative ℤ) (n : B.N),
      ((θ k n : B.N) : B.H) = a ^ (Multiplicative.toAdd k) * n * (a ^ (Multiplicative.toAdd k))⁻¹ := by
    intro k n
    show ((MulAut.conjNormal a ^ (Multiplicative.toAdd k)) n : B.H) = _
    rw [← map_zpow, MulAut.conjNormal_apply]
  let E : B.N ⋊[θ] Multiplicative ℤ →* B.H :=
    SemidirectProduct.lift B.N.subtype (zpowersHom _ a) fun k => by
      ext n; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply, hθ]; rfl
  have hE : Function.Injective E := by
    refine (injective_iff_map_eq_one E).mpr fun z hz => ?_
    have hz : (z.left : B.H) * a ^ (Multiplicative.toAdd z.right) = 1 := hz
    have h1 := congrArg (fun y => Multiplicative.toAdd (B.φ y)) hz
    simp only [MonoidHom.map_mul, MonoidHom.mem_ker.mp z.left.2, one_mul, map_zpow, toAdd_zpow, ha,
      MonoidHom.map_one, toAdd_one, smul_eq_mul] at h1
    have h2 : Multiplicative.toAdd z.right = 0 := (mul_eq_zero.mp h1).resolve_right (by omega)
    rw [h2, zpow_zero, mul_one] at hz
    exact SemidirectProduct.ext (Subtype.ext hz) (Multiplicative.toAdd.injective h2)
  obtain ⟨K, -, hK, I, A, _, hA, ⟨e⟩⟩ := I4 B.N θ hN fun h => (I3 _ hH hT).1 (h.map E hE)
  -- a presentation of `K` with few relators
  obtain ⟨hfp, hex⟩ := B.fibre I1 hf D t
  have : Group.FG B.N := by
    obtain ⟨m, f, hs, -⟩ := hfp.out
    exact Group.fg_of_surjective hs
  have : Group.FG K := inferInstance
  obtain ⟨α, β, _, ⟨j⟩, ⟨P⟩⟩ := exists_pres e hA
  -- a resolution for `K`
  have hKa : B.U.Acts K := B.actsSub K
  have hfree : ∀ k (n : B.N) (s : B.U.Sl B.acts t k), n • s = s → n = 1 := fun k n s h =>
    B.acts.free' n s.1 (congrArg Subtype.val h)
  have hcard : ∀ k, Nat.card (Orb K (B.U.Sl hKa t k)) = K.index * Nat.card (B.Cr t k) := fun k => by
    rw [← Nat.card_congr (B.orbEquiv t k)]; exact card_orb (hfree k) K
  have hi : K.index ≠ 0 := hK.index_ne_zero
  have hfN : ∀ k, Finite (Orb B.N (B.U.Sl B.acts t k)) := fun k =>
    have := hfin k
    Finite.of_equiv _ (B.orbEquiv t k).symm
  have hfK : ∀ k, Finite (Orb K (B.U.Sl hKa t k)) := fun k =>
    have := hfN k
    finite_orb (hfree k) K
  have R := CubeCx.finRes hKa t (fun c => card_finset_fin_le _) hex (cross_ne B ht) hfK
  have := R.le_of_pres j P
  rw [hcard, hcard, hcard] at this
  have h2 := Nat.mul_le_mul_left K.index (Nat.succ_le_of_lt ht)
  have h3 : 1 ≤ K.index := Nat.one_le_iff_ne_zero.mpr hi
  rw [Nat.succ_eq_add_one, mul_add, mul_add, mul_add] at h2
  omega

/-- The kernel has cohomological dimension two. -/
theorem res (I1 : CAT0Input) (hf : Flag Z) [Finite Z.Cube] (D : ∀ ε, ConeData Z ε) {t : ℤ}
    (hfin : ∀ k, Finite (B.Cr t k))
    (ht : 1 + Nat.card (B.Cr t 2) < Nat.card (B.Cr t 1) + Nat.card (B.Cr t 3)) :
    FinRes B.N (Nat.card (B.Cr t 3)) (Nat.card (B.Cr t 2)) (Nat.card (B.Cr t 1)) := by
  obtain ⟨-, hex⟩ := B.fibre I1 hf D t
  have hfN : ∀ k, Finite (Orb B.N (B.U.Sl B.acts t k)) := fun k =>
    have := hfin k
    Finite.of_equiv _ (B.orbEquiv t k).symm
  have R := CubeCx.finRes B.acts t (fun c => card_finset_fin_le _) hex (cross_ne B ht) hfN
  rwa [Nat.card_congr (B.orbEquiv t 1), Nat.card_congr (B.orbEquiv t 2),
    Nat.card_congr (B.orbEquiv t 3)] at R

end fibre

/-- **Main theorem.** From the four cited theorems: there is a finitely presented group `G` of
integral cohomological dimension exactly two, with a finite free resolution of length two, that
contains no Baumslag–Solitar group `BS(p, q)` with `p, q ≠ 0` and is not hyperbolic. It is a subgroup
of a hyperbolic group. -/
theorem main (I1 : CAT0Input) (I2 : FlatInput) (I3 : HypInput) (I4 : ExtInput) :
    ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
      (∃ c₂ c₁ c₀, FinRes G c₂ c₁ c₀) ∧ ¬ CdLeOne G ∧
      (∀ p q : ℤ, p ≠ 0 → q ≠ 0 → ¬ ∃ f : BS p q →* G, Function.Injective f) ∧ ¬ HypGroup G ∧
      ∃ (H : Type) (_ : Group H) (j : G →* H), HypGroup H ∧ Function.Injective j := by
  let n : ℕ := 2 ^ 65 + 1
  have hn : 2 ^ 64 < n := by norm_num [n]
  have hn1 : 1 < n := by norm_num [n]
  have hodd : Odd n := ⟨2 ^ 64, by norm_num [n]⟩
  have : NeZero n := ⟨by omega⟩
  clear_value n
  have hnum : ∀ k, num (X n) k = cnt n k := fun k => Nat.card_eq_fintype_card
  obtain ⟨b, hb, hcb⟩ := exists_comp (low n) (by
    rw [hnum, hnum, hnum, hnum]; exact count hodd hn)
  let B := based (low n) hb
  have hf : Flag (comp (low n) b) := (flag n).pull (incl (low n) b)
  have hfc : Finite (comp (low n) b).Cube := Subtype.finite
  let D : ∀ ε, ConeData (comp (low n) b) ε := fun ε => (links hodd hn1 ε).pull (incl (low n) b)
  obtain ⟨t, hfin, ht⟩ := B.exists_level (D false) hcb
  have hH : HypGroup B.H := B.hypGroup I2 hn (incl (low n) b) hf
  have R := res B I1 hf D hfin ht
  have hT := B.torsionFree (B.fibre I1 hf D t).2 (cross_ne B ht)
  exact ⟨B.N, inferInstance, (B.fibre I1 hf D t).1, ⟨_, _, _, R⟩, R.not_cdLeOne (by omega),
    fun p q hp hq => no_BS I3 hH hT B.N.subtype B.N.subtype_injective hp hq,
    not_hyp B I1 I3 I4 hf D hH hT hfin ht, B.H, inferInstance, B.N.subtype, hH, B.N.subtype_injective⟩

end CdTwo
