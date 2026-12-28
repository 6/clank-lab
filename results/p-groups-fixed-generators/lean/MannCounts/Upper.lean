import MannCounts.Rank
import MannCounts.Bridge

/-! # The upper bound: `a_{m+1} ≤ a_m p^{d + (d-1) m}` -/

namespace Mann

open Subgroup
open scoped commutatorElement

theorem card_hom {p : ℕ} (hp : p.Prime) {Q : Type*} [CommGroup Q] [Finite Q]
    (h : ∀ q : Q, q ^ p = 1) :
    Finite (Q →* Multiplicative (ZMod p)) ∧
      Nat.card (Q →* Multiplicative (ZMod p)) = Nat.card Q := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule (n := p) fun q => h q
  let e : (Q →* Multiplicative (ZMod p)) ≃ (Additive Q →ₗ[ZMod p] ZMod p) :=
    (MonoidHom.toAdditiveLeft (α := Q) (β := ZMod p)).trans
      { toFun := fun f => f.toZModLinearMap p
        invFun := fun f => f.toAddMonoidHom
        left_inv := fun f => by ext; rfl
        right_inv := fun f => by ext; rfl }
  have : Module.Finite (ZMod p) (Additive Q) := Module.Finite.of_finite
  have : Finite (Additive Q →ₗ[ZMod p] ZMod p) := Module.finite_of_finite (ZMod p)
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod p),
    show Nat.card Q = Nat.card (Additive Q) from rfl,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive Q)]
  congr 1
  exact Subspace.dual_finrank_eq

variable {F : Type*} [Group F] {p : ℕ}

theorem quot_star_comm (T : Subgroup F) [T.Normal] (a b : T ⧸ (star p T).subgroupOf T) :
    a * b = b * a := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [← commutatorElement_eq_one_iff_mul_comm]
  exact (QuotientGroup.eq_one_iff ⁅a, b⁆).2 (comm_mem_star (T := T) (t := (a : F)) a.2 b)

theorem quot_star_pow (T : Subgroup F) [T.Normal] (a : T ⧸ (star p T).subgroupOf T) :
    a ^ p = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  exact (QuotientGroup.eq_one_iff (a ^ p)).2 (pow_mem_star (T := T) (t := (a : F)) a.2)

/-- A subgroup of index `p` between `T^p[T,F]` and `T` is the kernel of a functional. -/
theorem exists_functional (hp : p.Prime) {T W : Subgroup F} [T.Normal] [W.Normal]
    (h2 : star p T ≤ W) (h3 : W.relIndex T = p) :
    ∃ f : (T ⧸ (star p T).subgroupOf T) →* Multiplicative (ZMod p),
      (f.comp (QuotientGroup.mk' _)).ker = W.subgroupOf T := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : Nat.card (T ⧸ W.subgroupOf T) = p := h3
  have : IsCyclic (T ⧸ W.subgroupOf T) := isCyclic_of_prime_card hc
  let e : (T ⧸ W.subgroupOf T) ≃* Multiplicative (ZMod p) :=
    mulEquivOfCyclicCardEq (by rw [hc]; simp)
  refine ⟨e.toMonoidHom.comp (QuotientGroup.map _ _ (MonoidHom.id T) fun x hx => h2 hx), ?_⟩
  ext t
  rw [MonoidHom.mem_ker]
  change e ((QuotientGroup.mk t : T ⧸ W.subgroupOf T)) = 1 ↔ _
  rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]

instance {n d : ℕ} (W : NormalOfIndex n d) : W.1.Normal := W.2.1

theorem closure_of (d : ℕ) :
    closure (Set.range (FreeGroup.of : Fin d → FreeGroup (Fin d))) = ⊤ :=
  FreeGroup.closure_range_of _

theorem numNormal_succ (hp : p.Prime) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    numNormal (p ^ (m + 1)) d ≤ numNormal (p ^ m) d * p ^ (d + (d - 1) * m) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let H : NormalOfIndex (p ^ m) d → Type := fun U =>
    ((U.1 ⧸ (star p U.1).subgroupOf U.1) →* Multiplicative (ZMod p))
  have hH : ∀ U, Finite (H U) ∧ Nat.card (H U) ≤ p ^ (d + (d - 1) * m) := by
    intro U
    have := U.2.1
    obtain ⟨h1, h2⟩ := rank_bound hp hd (closure_of d) m U.1 U.2.2
    let _ : CommGroup (U.1 ⧸ (star p U.1).subgroupOf U.1) :=
      { (inferInstance : Group (U.1 ⧸ (star p U.1).subgroupOf U.1)) with
        mul_comm := quot_star_comm U.1 }
    have : Finite (U.1 ⧸ (star p U.1).subgroupOf U.1) := Nat.finite_of_card_ne_zero h1
    obtain ⟨h3, h4⟩ := card_hom hp (quot_star_pow (p := p) U.1)
    exact ⟨h3, h4.trans_le h2⟩
  have : ∀ U, Finite (H U) := fun U => (hH U).1
  have hex : ∀ W : NormalOfIndex (p ^ (m + 1)) d, ∃ y : Σ U, H U,
      W.1 = ((y.2.comp (QuotientGroup.mk' _)).ker).map y.1.1.subtype := by
    intro W
    have := W.2.1
    obtain ⟨U, hU, h1, h2, h3, h4⟩ := exists_upper hp W.2.2
    obtain ⟨f, hf⟩ := exists_functional hp h4 h3
    refine ⟨⟨⟨U, hU, h2⟩, f⟩, ?_⟩
    dsimp only
    rw [hf, subgroupOf_map_subtype, inf_eq_left.2 h1]
  choose y hy using hex
  have hinj : Function.Injective y := fun W W' h => Subtype.ext (by rw [hy W, hy W', h])
  have := Fintype.ofFinite (NormalOfIndex (p ^ m) d)
  refine (Nat.card_le_card_of_injective y hinj).trans ?_
  rw [Nat.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ _ fun U _ => (hH U).2).trans (le_of_eq ?_)
  rw [smul_eq_mul, Finset.card_univ, numNormal, Nat.card_eq_fintype_card]

/-- **Upper bound.** -/
theorem numNormal_upper (hp : p.Prime) {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    numNormal (p ^ m) d ≤ p ^ (d * m + (d - 1) * (∑ i ∈ Finset.range m, i)) := by
  induction m with
  | zero =>
    have : Subsingleton (NormalOfIndex (p ^ 0) d) := ⟨fun W W' => Subtype.ext (by
      have h := W.2.2; have h' := W'.2.2
      simp only [pow_zero, index_eq_one] at h h'
      rw [h, h'])⟩
    simpa [numNormal] using Finite.card_le_one_iff_subsingleton.2 this
  | succ m ih =>
    refine (numNormal_succ hp hd m).trans ((Nat.mul_le_mul_right _ ih).trans (le_of_eq ?_))
    rw [← pow_add, Finset.sum_range_succ]
    congr 1; ring

end Mann
