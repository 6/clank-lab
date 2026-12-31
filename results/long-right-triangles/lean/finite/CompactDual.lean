import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Order.Zorn

/-!
# Compact Duals and Connectedness of the Quotient Kernel

This module formalizes the Pontryagin-dual algebra and topology used in
Appendix A:

1. **Eventual integer sequences (`EventualInt`)**: the quotient `(ℕ → ℤ) ⧸ eventualZeroSubgroup`
   of integer sequences modulo eventual equality is torsion-free (`eventualInt_isTorsionFree`),
   and for any subgroup `Γ` containing the constant sequence `constOne`, the quotient
   `Γ ⧸ ℤ·constOne` is also torsion-free (`quot_constOne_isTorsionFree`).
2. **Compact dual `CompactDual A`**: the closed subgroup of `A → AddCircle (1 : ℝ)` consisting
   of group homomorphisms is a compact Hausdorff topological abelian group (and second-countable
   whenever `A` is countable).
3. **Divisibility and Zorn extension (`exists_extend_hom`)**: any homomorphism from a subgroup
   `H ≤ A` to `AddCircle (1 : ℝ)` extends to `CompactDual A`. Consequently, evaluation at any
   infinite-order element (in particular `constOne ∈ Γ`) is surjective (`dual_eval_surjective`).
4. **Connectedness (`dual_connected_of_torsionFree`, `dualKernel_connected`)**: for any
   torsion-free abelian group `A`, `CompactDual A` is connected (proved directly via product
   topology saturation of clopen sets, `exists_extend_hom`, and `Module.basisOfFiniteTypeTorsionFree`
   on finitely generated subgroups). Hence the kernel `K = ker(π : CompactDual Γ → AddCircle 1)`
   is a compact connected Hausdorff abelian group (and second-countable when `Γ` is countable),
   satisfying all topological group hypotheses of `ArcOverlap.ChristIliopoulouThm1_5`.
-/

namespace Graham.Pontryagin

open Set Filter Topology

/-! ### 1. Eventual integer sequences and torsion-freeness -/

/-- The subgroup of integer sequences that are eventually zero. -/
def eventualZeroSubgroup : AddSubgroup (ℕ → ℤ) where
  carrier := {u | ∃ N : ℕ, ∀ n ≥ N, u n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨Nu, hu⟩ ⟨Nv, hv⟩
    exact ⟨max Nu Nv, fun n hn => by
      simp [hu n (le_of_max_le_left hn), hv n (le_of_max_le_right hn)]⟩
  neg_mem' := by
    rintro u ⟨N, hu⟩
    exact ⟨N, fun n hn => by simp [hu n hn]⟩

/-- Integer sequences modulo eventual equality. -/
abbrev EventualInt : Type := (ℕ → ℤ) ⧸ eventualZeroSubgroup

/-- The class of the constant-1 sequence in `EventualInt`. -/
def constOne : EventualInt := QuotientAddGroup.mk (fun _ : ℕ => (1 : ℤ))

/-- `EventualInt` is torsion-free as a `ℤ`-module. -/
instance eventualInt_isTorsionFree : Module.IsTorsionFree ℤ EventualInt := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun k x hkx => ?_
  by_cases hk : k = 0
  · exact Or.inl hk
  · right
    refine Quotient.inductionOn' x (fun u hu => ?_) hkx
    change QuotientAddGroup.mk (k • u) = 0 at hu
    rw [QuotientAddGroup.eq_zero_iff] at hu
    obtain ⟨N, hN⟩ := hu
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨N, fun n hn => ?_⟩
    have hmul : k * u n = 0 := by simpa [zsmul_eq_mul] using hN n hn
    exact (mul_eq_zero.mp hmul).resolve_left hk

/-- `constOne` has infinite order in `EventualInt`. -/
theorem constOne_infinite_order {k : ℤ} (hk : k • constOne = 0) : k = 0 := by
  have h : k = 0 ∨ constOne = 0 := smul_eq_zero.mp hk
  refine h.resolve_right fun h0 => ?_
  rw [constOne, QuotientAddGroup.eq_zero_iff] at h0
  obtain ⟨N, hN⟩ := h0
  have := hN N le_rfl
  change (1 : ℤ) = 0 at this
  omega

/-- for any subgroup `Γ ≤ EventualInt` containing `constOne`,
`Γ ⧸ ℤ·constOne` is torsion-free. -/
instance quot_constOne_isTorsionFree (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) :
    Module.IsTorsionFree ℤ (Γ ⧸ AddSubgroup.zmultiples (⟨constOne, h1⟩ : Γ)) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun k q hkq => ?_
  by_cases hk : k = 0
  · exact Or.inl hk
  · right
    refine Quotient.inductionOn' q (fun x hx => ?_) hkq
    change QuotientAddGroup.mk (k • x) = 0 at hx
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨m, hm⟩ := hx
    have hm_val : (m • constOne : EventualInt) = k • x.1 := by
      have := congrArg Subtype.val hm
      simpa using this
    rcases Quotient.exists_rep x.1 with ⟨u, hu⟩
    have hdiff : QuotientAddGroup.mk (fun n => m - k * u n) = (0 : EventualInt) := by
      have h1' : (m • constOne : EventualInt) = QuotientAddGroup.mk (fun _ => m) := by
        change m • QuotientAddGroup.mk (fun _ : ℕ => (1 : ℤ)) = _
        rw [← QuotientAddGroup.mk_zsmul]
        congr 1; ext n; simp
      have h2' : (k • x.1 : EventualInt) = QuotientAddGroup.mk (fun n => k * u n) := by
        rw [← hu, ← QuotientAddGroup.mk_zsmul]
        congr 1
      have hsub : (m • constOne - k • x.1 : EventualInt) = 0 := sub_eq_zero.mpr hm_val
      rw [h1', h2', ← QuotientAddGroup.mk_sub] at hsub
      exact hsub
    rw [QuotientAddGroup.eq_zero_iff] at hdiff
    obtain ⟨N, hN⟩ := hdiff
    have hN0 : m = k * u N := sub_eq_zero.mp (hN N le_rfl)
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨u N, Subtype.ext ?_⟩
    show u N • constOne = x.1
    rw [← hu]
    have h1' : u N • constOne = QuotientAddGroup.mk (fun _ => u N) := by
      change u N • QuotientAddGroup.mk (fun _ : ℕ => (1 : ℤ)) = _
      rw [← QuotientAddGroup.mk_zsmul]
      congr 1; ext n; simp
    rw [h1', QuotientAddGroup.eq]
    refine ⟨N, fun n hn => ?_⟩
    have hn_eq : m = k * u n := sub_eq_zero.mp (hN n hn)
    have hmul : k * (u n - u N) = 0 := by linarith
    have heq : u n = u N := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk)
    change -u N + u n = 0
    omega

/-! ### 2. Compact Pontryagin Dual `CompactDual A` -/

/-- The subgroup of all group homomorphisms inside `A → AddCircle (1 : ℝ)`. -/
def dualSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup (A → AddCircle (1 : ℝ)) where
  carrier := {f | ∀ a b : A, f (a + b) = f a + f b}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {f g} hf hg a b => by
    simp only [Pi.add_apply, hf a b, hg a b]
    abel
  neg_mem' := fun {f} hf a b => by
    simp only [Pi.neg_apply, hf a b, neg_add]

/-- The compact dual of a discrete abelian group `A`, with the topology of pointwise convergence. -/
abbrev CompactDual (A : Type*) [AddCommGroup A] : Type _ := dualSubgroup A

lemma isClosed_dualSubgroup (A : Type*) [AddCommGroup A] :
    IsClosed (dualSubgroup A : Set (A → AddCircle (1 : ℝ))) := by
  have hEq : (dualSubgroup A : Set (A → AddCircle (1 : ℝ))) =
      ⋂ a : A, ⋂ b : A, {f : A → AddCircle (1 : ℝ) | f (a + b) = f a + f b} := by
    ext f; simp [dualSubgroup]
  rw [hEq]
  refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
  exact isClosed_eq (continuous_apply (a + b))
    ((continuous_apply a).add (continuous_apply b))

/-- `CompactDual A` is a compact space (closed subset of the compact product `A → AddCircle 1`). -/
instance compactSpace_compactDual (A : Type*) [AddCommGroup A] : CompactSpace (CompactDual A) :=
  isCompact_iff_compactSpace.mp (isClosed_dualSubgroup A).isCompact

/-- Convert an element of `CompactDual A` to an `AddMonoidHom A (AddCircle (1 : ℝ))`. -/
def CompactDual.toAddMonoidHom {A : Type*} [AddCommGroup A] (χ : CompactDual A) :
    A →+ AddCircle (1 : ℝ) where
  toFun := χ.1
  map_zero' := by
    have h := χ.2 0 0
    rw [add_zero] at h
    simpa using (add_left_cancel (a := χ.1 0) (by simpa using h.symm))
  map_add' := χ.2

/-- Construct an element of `CompactDual A` from an `AddMonoidHom A (AddCircle (1 : ℝ))`. -/
def CompactDual.ofAddMonoidHom {A : Type*} [AddCommGroup A] (φ : A →+ AddCircle (1 : ℝ)) :
    CompactDual A :=
  ⟨φ, φ.map_add⟩

@[simp] lemma CompactDual.ofAddMonoidHom_apply {A : Type*} [AddCommGroup A]
    (φ : A →+ AddCircle (1 : ℝ)) (a : A) :
    (CompactDual.ofAddMonoidHom φ).1 a = φ a := rfl

/-! ### 3. Divisibility of `AddCircle 1` and Zorn extension of characters -/

/-- `AddCircle (1 : ℝ)` is divisible by every positive natural number. -/
theorem addCircle_divisible {n : ℕ} (hn : 0 < n) (y : AddCircle (1 : ℝ)) :
    ∃ z : AddCircle (1 : ℝ), n • z = y := by
  refine Quotient.inductionOn' y fun t => ?_
  refine ⟨QuotientAddGroup.mk (t / (n : ℝ)), ?_⟩
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  simp only [nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp

/-- One-step extension of a homomorphism `φ : H →+ AddCircle (1 : ℝ)` to `H ⊔ ℤ·x`. -/
theorem extend_hom_one {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    (φ : H →+ AddCircle (1 : ℝ)) (x : A) :
    ∃ ψ : (H ⊔ AddSubgroup.zmultiples x : AddSubgroup A) →+ AddCircle (1 : ℝ),
      ∀ h : H, ψ ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ = φ h := by
  classical
  -- Choose `z : AddCircle 1` to be the image of `x`, respecting the minimal `m > 0` with `m • x ∈ H`.
  have hz_exists : ∃ z : AddCircle (1 : ℝ), ∀ (k : ℤ) (hk : k • x ∈ H), φ ⟨k • x, hk⟩ = k • z := by
    by_cases hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x ∈ H
    · let m : ℕ := Nat.find hex
      have hm_pos : 0 < m := (Nat.find_spec hex).1
      have hm_mem : (m : ℤ) • x ∈ H := (Nat.find_spec hex).2
      obtain ⟨z, hz⟩ := addCircle_divisible hm_pos (φ ⟨(m : ℤ) • x, hm_mem⟩)
      refine ⟨z, fun k hk => ?_⟩
      -- Write `k = q * m + r` with `0 ≤ r < m`.
      have hm_zpos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
      let q : ℤ := k / (m : ℤ)
      let r : ℤ := k % (m : ℤ)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (ne_of_gt hm_zpos)
      have hr_lt : r < (m : ℤ) := Int.emod_lt_of_pos k hm_zpos
      have hk_eq : k = (m : ℤ) * q + r := (Int.mul_ediv_add_emod k (m : ℤ)).symm
      have hr_mem : r • x ∈ H := by
        have h1 : r • x = k • x - q • ((m : ℤ) • x) := by
          have hk' : k = r + q * (m : ℤ) := by linarith
          rw [hk', add_zsmul, mul_zsmul]
          abel
        rw [h1]
        exact H.sub_mem hk (H.zsmul_mem hm_mem q)
      have hr_zero : r = 0 := by
        by_contra hne
        have hr_pos : 0 < r.toNat := by omega
        have hr_lt_m : r.toNat < m := by omega
        have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
        have hmem' : (r.toNat : ℤ) • x ∈ H := by rwa [hr_cast]
        exact Nat.find_min hex hr_lt_m ⟨hr_pos, hmem'⟩
      have hk_mul : k = q * (m : ℤ) := by linarith
      have hsub : (⟨k • x, hk⟩ : H) = q • ⟨(m : ℤ) • x, hm_mem⟩ := by
        apply Subtype.ext
        show k • x = q • ((m : ℤ) • x)
        rw [← mul_zsmul, hk_mul]
      rw [hsub, map_zsmul, ← hz, hk_mul, mul_zsmul]
      rfl
    · refine ⟨0, fun k hk => ?_⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hnat_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hne
        have hmem : (k.natAbs : ℤ) • x ∈ H := by
          rcases Int.natAbs_eq k with h | h
          · rwa [← h]
          · have : (k.natAbs : ℤ) • x = -(k • x) := by rw [← neg_zsmul]; congr 1; omega
            rw [this]; exact H.neg_mem hk
        exact hex ⟨k.natAbs, hnat_pos, hmem⟩
      subst hk0
      simp only [zero_zsmul]
      exact φ.map_zero
  obtain ⟨z, hz⟩ := hz_exists
  -- Every `y ∈ H ⊔ ℤ·x` can be written as `h + k • x` with `h ∈ H, k : ℤ`.
  have hrep : ∀ y : (H ⊔ AddSubgroup.zmultiples x : AddSubgroup A),
      ∃ p : H × ℤ, y.1 = p.1.1 + p.2 • x := by
    intro y
    obtain ⟨h, hh, w, hw, hy⟩ := AddSubgroup.mem_sup.mp y.2
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
    exact ⟨(⟨h, hh⟩, k), hy.symm⟩
  -- Well-definedness of `φ h + k • z`.
  have hwd : ∀ (h₁ h₂ : H) (k₁ k₂ : ℤ),
      h₁.1 + k₁ • x = h₂.1 + k₂ • x → φ h₁ + k₁ • z = φ h₂ + k₂ • z := by
    intro h₁ h₂ k₁ k₂ heq
    have hkx : (k₁ - k₂) • x ∈ H := by
      have : (k₁ - k₂) • x = h₂.1 - h₁.1 := by
        rw [sub_zsmul]
        have h' := congrArg (· - h₁.1 - k₂ • x) heq
        abel_nf at h' ⊢
        exact h'
      rw [this]
      exact H.sub_mem h₂.2 h₁.2
    have hsubH : (⟨(k₁ - k₂) • x, hkx⟩ : H) = h₂ - h₁ := by
      apply Subtype.ext
      show (k₁ - k₂) • x = h₂.1 - h₁.1
      rw [sub_zsmul]
      have h' := congrArg (· - h₁.1 - k₂ • x) heq
      abel_nf at h' ⊢
      exact h'
    have hφ := hz (k₁ - k₂) hkx
    rw [hsubH, map_sub, sub_zsmul] at hφ
    have hadd : φ h₁ + k₁ • z - (φ h₂ + k₂ • z) = 0 := by
      have : φ h₁ + k₁ • z - (φ h₂ + k₂ • z) = (k₁ • z - k₂ • z) - (φ h₂ - φ h₁) := by abel
      rw [this, hφ]
      abel
    exact sub_eq_zero.mp hadd
  let ψFun : (H ⊔ AddSubgroup.zmultiples x : AddSubgroup A) → AddCircle (1 : ℝ) := fun y =>
    let p := (hrep y).choose
    φ p.1 + p.2 • z
  have hψ_eval : ∀ (y : (H ⊔ AddSubgroup.zmultiples x : AddSubgroup A)) (h : H) (k : ℤ),
      y.1 = h.1 + k • x → ψFun y = φ h + k • z := fun y h k hy =>
    hwd (hrep y).choose.1 h (hrep y).choose.2 k ((hrep y).choose_spec.symm.trans hy)
  refine ⟨{
    toFun := ψFun
    map_zero' := by
      rw [hψ_eval 0 0 0 (by simp)]
      simp
    map_add' := fun y₁ y₂ => by
      obtain ⟨⟨h₁, k₁⟩, hy₁⟩ := hrep y₁
      obtain ⟨⟨h₂, k₂⟩, hy₂⟩ := hrep y₂
      rw [hψ_eval y₁ h₁ k₁ hy₁, hψ_eval y₂ h₂ k₂ hy₂]
      have hy12 : (y₁ + y₂).1 = (h₁ + h₂).1 + (k₁ + k₂) • x := by
        show y₁.1 + y₂.1 = h₁.1 + h₂.1 + (k₁ + k₂) • x
        rw [hy₁, hy₂, add_zsmul]; abel
      rw [hψ_eval (y₁ + y₂) (h₁ + h₂) (k₁ + k₂) hy12, map_add, add_zsmul]
      abel
  }, fun h => ?_⟩
  show ψFun ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ = φ h
  rw [hψ_eval ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ h 0 (by simp)]
  simp

/-- Partial extensions of a homomorphism `φ : H →+ AddCircle 1` for Zorn's lemma. -/
private structure PartialExt {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    (φ : H →+ AddCircle (1 : ℝ)) where
  dom : AddSubgroup A
  hom : dom →+ AddCircle (1 : ℝ)
  le_dom : H ≤ dom
  extends_φ : ∀ h : H, hom ⟨h.1, le_dom h.2⟩ = φ h

private instance {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    (φ : H →+ AddCircle (1 : ℝ)) : PartialOrder (PartialExt H φ) where
  le p q := ∃ hle : p.dom ≤ q.dom, ∀ x : p.dom, q.hom ⟨x.1, hle x.2⟩ = p.hom x
  le_refl p := ⟨le_rfl, fun _ => rfl⟩
  le_trans p q r := by
    rintro ⟨hpq, h1⟩ ⟨hqr, h2⟩
    exact ⟨hpq.trans hqr, fun x => (h2 ⟨x.1, hpq x.2⟩).trans (h1 x)⟩
  le_antisymm p q := by
    rintro ⟨hpq, h1⟩ ⟨hqp, _⟩
    cases p with | mk dp hp hlp hep =>
    cases q with | mk dq hq hlq heq =>
    have hdom : dp = dq := le_antisymm hpq hqp
    subst hdom
    congr 1
    ext x
    exact (h1 x).symm

/-- Zorn extension theorem: every homomorphism from a subgroup `H ≤ A` to `AddCircle (1 : ℝ)`
extends to a character in `CompactDual A`. -/
theorem exists_extend_hom {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    (φ : H →+ AddCircle (1 : ℝ)) :
    ∃ χ : CompactDual A, ∀ h : H, χ.1 h.1 = φ h := by
  classical
  let base : PartialExt H φ := ⟨H, φ, le_rfl, fun _ => rfl⟩
  have hchain : ∀ c : Set (PartialExt H φ), IsChain (· ≤ ·) c →
      ∃ ub : PartialExt H φ, ∀ p ∈ c, p ≤ ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · -- Union of the domains in the chain is an `AddSubgroup A`.
      have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
      let D : AddSubgroup A := {
        carrier := ⋃ p ∈ c, (p.dom : Set A)
        zero_mem' := by
          obtain ⟨p₀, hp₀⟩ := hne
          exact mem_biUnion hp₀ p₀.dom.zero_mem
        add_mem' := by
          intro x y hx hy
          obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
          obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hy
          obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
          exact mem_biUnion hr (r.dom.add_mem (hpr.1 hxp) (hqr.1 hyq))
        neg_mem' := by
          intro x hx
          obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
          exact mem_biUnion hp (p.dom.neg_mem hxp)
      }
      have hcompat : ∀ (p q : PartialExt H φ), p ∈ c → q ∈ c →
          ∀ (x : A) (hxp : x ∈ p.dom) (hxq : x ∈ q.dom), p.hom ⟨x, hxp⟩ = q.hom ⟨x, hxq⟩ := by
        intro p q hp hq x hxp hxq
        rcases hc.total hp hq with hpq | hqp
        · exact (hpq.2 ⟨x, hxp⟩).symm
        · exact hqp.2 ⟨x, hxq⟩
      let homFun : D → AddCircle (1 : ℝ) := fun x =>
        let hp := mem_iUnion₂.mp x.2
        hp.choose.hom ⟨x.1, hp.choose_spec.choose_spec⟩
      have hhom_eq : ∀ (p : PartialExt H φ) (hp : p ∈ c) (x : A) (hxp : x ∈ p.dom),
          homFun ⟨x, mem_biUnion hp hxp⟩ = p.hom ⟨x, hxp⟩ := by
        intro p hp x hxp
        dsimp only [homFun]
        set hex := mem_iUnion₂.mp (mem_biUnion hp hxp : x ∈ D)
        exact hcompat hex.choose p hex.choose_spec.choose hp x hex.choose_spec.choose_spec hxp
      let Dhom : D →+ AddCircle (1 : ℝ) := {
        toFun := homFun
        map_zero' := by
          obtain ⟨p₀, hp₀⟩ := hne
          show homFun ⟨0, _⟩ = 0
          rw [hhom_eq p₀ hp₀ 0 p₀.dom.zero_mem]
          exact p₀.hom.map_zero
        map_add' := fun x y => by
          obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp x.2
          obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp y.2
          obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
          have hxr : x.1 ∈ r.dom := hpr.1 hxp
          have hyr : y.1 ∈ r.dom := hqr.1 hyq
          have hxyr : x.1 + y.1 ∈ r.dom := r.dom.add_mem hxr hyr
          have hx1 : homFun x = r.hom ⟨x.1, hxr⟩ := hhom_eq r hr x.1 hxr
          have hy1 : homFun y = r.hom ⟨y.1, hyr⟩ := hhom_eq r hr y.1 hyr
          have hxy1 : homFun (x + y) = r.hom ⟨x.1 + y.1, hxyr⟩ := hhom_eq r hr (x.1 + y.1) hxyr
          rw [hxy1, hx1, hy1]
          exact r.hom.map_add ⟨x.1, hxr⟩ ⟨y.1, hyr⟩
      }
      obtain ⟨p₀, hp₀⟩ := hne
      have hleD : H ≤ D := fun x hx => mem_biUnion hp₀ (p₀.le_dom hx)
      refine ⟨⟨D, Dhom, hleD, fun h => ?_⟩, fun p hp => ⟨fun x hx => mem_biUnion hp hx, fun x => ?_⟩⟩
      · exact (hhom_eq p₀ hp₀ h.1 (p₀.le_dom h.2)).trans (p₀.extends_φ h)
      · exact hhom_eq p hp x.1 x.2
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨base, fun _ hp => False.elim hp⟩
  obtain ⟨m, hm_max⟩ := zorn_le hchain
  -- Show `m.dom = ⊤`.
  have htop : ∀ x : A, x ∈ m.dom := by
    intro x
    obtain ⟨ψ, hψ⟩ := extend_hom_one m.dom m.hom x
    let m' : PartialExt H φ := {
      dom := m.dom ⊔ AddSubgroup.zmultiples x
      hom := ψ
      le_dom := m.le_dom.trans le_sup_left
      extends_φ := fun h => (hψ ⟨h.1, m.le_dom h.2⟩).trans (m.extends_φ h)
    }
    have hle : m ≤ m' := ⟨le_sup_left, hψ⟩
    have hm_eq : m' ≤ m := hm_max hle
    exact hm_eq.1 (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x))
  refine ⟨CompactDual.ofAddMonoidHom {
    toFun := fun x => m.hom ⟨x, htop x⟩
    map_zero' := m.hom.map_zero
    map_add' := fun x y => m.hom.map_add ⟨x, htop x⟩ ⟨y, htop y⟩
  }, fun h => m.extends_φ h⟩

/-- Evaluation at an infinite-order element `a : A` is a surjective homomorphism
`CompactDual A →+ AddCircle (1 : ℝ)`. -/
theorem dual_eval_surjective {A : Type*} [AddCommGroup A] {a : A}
    (hinf : ∀ k : ℤ, k • a = 0 → k = 0) :
    Function.Surjective (fun χ : CompactDual A => χ.1 a) := by
  intro y
  have huniq : ∀ x : AddSubgroup.zmultiples a, ∃ k : ℤ, k • a = x.1 := fun x =>
    AddSubgroup.mem_zmultiples_iff.mp x.2
  have hwd : ∀ (k₁ k₂ : ℤ), k₁ • a = k₂ • a → k₁ • y = k₂ • y := fun k₁ k₂ h => by
    have hk : k₁ - k₂ = 0 := hinf (k₁ - k₂) (by rw [sub_zsmul, h]; abel)
    have : k₁ = k₂ := sub_eq_zero.mp hk
    rw [this]
  let φ : AddSubgroup.zmultiples a →+ AddCircle (1 : ℝ) := {
    toFun := fun x => (huniq x).choose • y
    map_zero' := by
      have h0 : (huniq 0).choose • a = (0 : ℤ) • a := by
        simpa using (huniq 0).choose_spec
      rw [hwd _ 0 h0, zero_zsmul]
    map_add' := fun x₁ x₂ => by
      have h1 := (huniq x₁).choose_spec
      have h2 := (huniq x₂).choose_spec
      have h12 : (huniq (x₁ + x₂)).choose • a = ((huniq x₁).choose + (huniq x₂).choose) • a := by
        rw [add_zsmul, h1, h2]
        exact (huniq (x₁ + x₂)).choose_spec
      rw [hwd _ _ h12, add_zsmul]
  }
  obtain ⟨χ, hχ⟩ := exists_extend_hom (AddSubgroup.zmultiples a) φ
  refine ⟨χ, ?_⟩
  have ha_mem : a ∈ AddSubgroup.zmultiples a := AddSubgroup.mem_zmultiples a
  dsimp only
  rw [hχ ⟨a, ha_mem⟩]
  change (huniq ⟨a, ha_mem⟩).choose • y = y
  have h1 : (huniq ⟨a, ha_mem⟩).choose • a = (1 : ℤ) • a := by
    simpa using (huniq ⟨a, ha_mem⟩).choose_spec
  rw [hwd _ 1 h1, one_zsmul]

/-! ### 4. Connectedness of `CompactDual A` for torsion-free `A` -/

/-- The restriction map `CompactDual A → CompactDual H` for a subgroup `H ≤ A`. -/
def dualRestrict {A : Type*} [AddCommGroup A] (H : AddSubgroup A) :
    CompactDual A → CompactDual H :=
  fun χ => ⟨fun h => χ.1 h.1, fun h₁ h₂ => χ.2 h₁.1 h₂.1⟩

lemma continuous_dualRestrict {A : Type*} [AddCommGroup A] (H : AddSubgroup A) :
    Continuous (dualRestrict H) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun h => ?_
  exact (continuous_apply h.1).comp continuous_subtype_val

lemma surjective_dualRestrict {A : Type*} [AddCommGroup A] (H : AddSubgroup A) :
    Function.Surjective (dualRestrict H) := by
  intro ψ
  obtain ⟨χ, hχ⟩ := exists_extend_hom H ψ.toAddMonoidHom
  refine ⟨χ, Subtype.ext ?_⟩
  ext h
  exact hχ h

private lemma connectedSpace_addCircle_one : ConnectedSpace (AddCircle (1 : ℝ)) := by
  rw [connectedSpace_iff_univ, ← QuotientAddGroup.mk_surjective.range_eq, ← Set.image_univ]
  exact isConnected_univ.image _ continuous_quot_mk.continuousOn

/-- For a finitely generated torsion-free abelian group `H`, `CompactDual H` is connected. -/
private lemma connectedSpace_compactDual_of_finset_closure {A : Type*} [AddCommGroup A]
    [Module.IsTorsionFree ℤ A] (F : Finset A) :
    ConnectedSpace (CompactDual (AddSubgroup.closure (F : Set A))) := by
  let H : AddSubgroup A := AddSubgroup.closure (F : Set A)
  have : Module.IsTorsionFree ℤ H :=
    Function.Injective.moduleIsTorsionFree (Subtype.val : H → A) Subtype.val_injective (fun _ _ => rfl)
  let s : F → H := fun x => ⟨x.1, AddSubgroup.subset_closure x.2⟩
  have hs : Submodule.span ℤ (Set.range s) = ⊤ := by
    rw [eq_top_iff]
    intro h _
    have hmem : h.1 ∈ AddSubgroup.closure (F : Set A) := h.2
    refine AddSubgroup.closure_induction
      (p := fun a (ha : a ∈ H) => (⟨a, ha⟩ : H) ∈ Submodule.span ℤ (Set.range s))
      ?_ ?_ ?_ ?_ hmem
    · intro a ha
      exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · exact Submodule.zero_mem _
    · intro a b ha hb ha' hb'
      exact Submodule.add_mem _ ha' hb'
    · intro a ha ha'
      exact Submodule.neg_mem _ ha'
  obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree hs
  -- Continuous surjection `Φ : (Fin d → AddCircle 1) → CompactDual H`.
  let Φ : (Fin d → AddCircle (1 : ℝ)) → CompactDual H := fun v =>
    CompactDual.ofAddMonoidHom {
      toFun := fun h => ∑ i : Fin d, (b.repr h i) • v i
      map_zero' := by simp
      map_add' := fun h₁ h₂ => by
        simp only [map_add, Finsupp.add_apply, add_zsmul, Finset.sum_add_distrib]
    }
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun h => ?_
    refine continuous_finsetSum (f := fun i (v : Fin d → AddCircle (1 : ℝ)) => (b.repr h i) • v i)
      Finset.univ fun i _ => ?_
    exact (continuous_zsmul (b.repr h i)).comp (continuous_apply i)
  have hΦ_surj : Function.Surjective Φ := by
    intro ψ
    refine ⟨fun i => ψ.1 (b i), Subtype.ext ?_⟩
    ext h
    have hrepr : h = ∑ i : Fin d, (b.repr h i) • b i := (b.sum_repr h).symm
    conv_rhs => rw [hrepr]
    change ∑ i : Fin d, (b.repr h i) • ψ.1 (b i) = ψ.toAddMonoidHom (∑ i : Fin d, (b.repr h i) • b i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (map_zsmul ψ.toAddMonoidHom (b.repr h i) (b i)).symm
  have : ConnectedSpace (AddCircle (1 : ℝ)) := connectedSpace_addCircle_one
  have : ConnectedSpace (Fin d → AddCircle (1 : ℝ)) := inferInstance
  rw [connectedSpace_iff_univ, ← hΦ_surj.range_eq, ← Set.image_univ]
  exact isConnected_univ.image Φ hΦ_cont.continuousOn

/-- the compact dual of any torsion-free abelian group is connected. -/
theorem dual_connected_of_torsionFree (A : Type*) [AddCommGroup A] [Module.IsTorsionFree ℤ A] :
    ConnectedSpace (CompactDual A) := by
  classical
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨0⟩, fun U hUclopen => ?_⟩
  by_cases hUne : U.Nonempty
  · right
    -- Every `χ ∈ U` has a product-topology basic open neighborhood `V_χ ⊆ U` depending on a finite set `F_χ`.
    obtain ⟨W, hWopen, hWU⟩ := isOpen_induced_iff.mp hUclopen.isOpen
    have hopen_cov : ∀ χ ∈ U, ∃ (I : Finset A) (u : A → Set (AddCircle (1 : ℝ))),
        (∀ a ∈ I, IsOpen (u a) ∧ χ.1 a ∈ u a) ∧
        {ψ : CompactDual A | ∀ a ∈ I, ψ.1 a ∈ u a} ⊆ U := by
      intro χ hχ
      have hχW : χ.1 ∈ W := by rwa [← hWU] at hχ
      rw [isOpen_pi_iff] at hWopen
      obtain ⟨I, u, hu, hIsub⟩ := hWopen χ.1 hχW
      exact ⟨I, u, hu, fun ψ hψ => by rw [← hWU]; exact hIsub (fun a ha => hψ a ha)⟩
    choose I u hu hsub using hopen_cov
    let B : ∀ χ : U, Set (CompactDual A) := fun χ => {ψ | ∀ a ∈ I χ.1 χ.2, ψ.1 a ∈ u χ.1 χ.2 a}
    have hB_open : ∀ χ : U, IsOpen (B χ) := fun χ => by
      have hEq : B χ = ⋂ a ∈ I χ.1 χ.2, (fun ψ : CompactDual A => ψ.1 a) ⁻¹' u χ.1 χ.2 a := by
        ext ψ; simp [B]
      rw [hEq]
      exact isOpen_biInter_finset fun a ha =>
        (hu χ.1 χ.2 a ha).1.preimage ((continuous_apply a).comp continuous_subtype_val)
    have hU_compact : IsCompact U := hUclopen.isClosed.isCompact
    have hU_cov : U ⊆ ⋃ χ : U, B χ := fun χ hχ =>
      Set.mem_iUnion.mpr ⟨⟨χ, hχ⟩, fun a ha => (hu χ hχ a ha).2⟩
    obtain ⟨t, ht⟩ := hU_compact.elim_finite_subcover B hB_open hU_cov
    let F : Finset A := t.biUnion fun χ => I χ.1 χ.2
    have hsat : ∀ χ ∈ U, ∀ ψ : CompactDual A, (∀ a ∈ F, ψ.1 a = χ.1 a) → ψ ∈ U := by
      intro χ hχ ψ hψ
      have hmem := ht hχ
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨χ₀, hχ₀t, hχB⟩ := hmem
      refine hsub χ₀.1 χ₀.2 ?_
      intro a ha
      have haF : a ∈ F := Finset.mem_biUnion.mpr ⟨χ₀, hχ₀t, ha⟩
      rw [hψ a haF]
      exact hχB a ha
    -- Restrict to the finitely generated subgroup `H = closure F`.
    let H : AddSubgroup A := AddSubgroup.closure (F : Set A)
    let res := dualRestrict H
    have hres_cont : Continuous res := continuous_dualRestrict H
    have hres_surj : Function.Surjective res := surjective_dualRestrict H
    have hU_pre : U = res ⁻¹' (res '' U) := by
      ext ψ
      constructor
      · exact fun hψ => ⟨ψ, hψ, rfl⟩
      · rintro ⟨χ, hχU, hχψ⟩
        refine hsat χ hχU ψ fun a haF => ?_
        have := congrFun (congrArg Subtype.val hχψ) ⟨a, AddSubgroup.subset_closure haF⟩
        exact this.symm
    -- Since `CompactDual A` is compact and `CompactDual H` is T2, `res` is a closed map.
    have hres_closed : IsClosedMap res := hres_cont.isClosedMap
    have himg_closed : IsClosed (res '' U) := hres_closed U hUclopen.isClosed
    have hcompl_eq : (res '' U)ᶜ = res '' Uᶜ := by
      ext y
      constructor
      · intro hy
        obtain ⟨χ, rfl⟩ := hres_surj y
        refine ⟨χ, fun hχU => hy ⟨χ, hχU, rfl⟩, rfl⟩
      · rintro ⟨χ, hχUc, rfl⟩ ⟨χ', hχ'U, hEq⟩
        apply hχUc
        rw [hU_pre]
        exact ⟨χ', hχ'U, hEq⟩
    have himg_open : IsOpen (res '' U) := by
      rw [← isClosed_compl_iff, hcompl_eq]
      exact hres_closed Uᶜ hUclopen.isOpen.isClosed_compl
    have : ConnectedSpace (CompactDual H) := connectedSpace_compactDual_of_finset_closure F
    have himg_univ : res '' U = Set.univ :=
      isClopen_iff.mp ⟨himg_closed, himg_open⟩ |>.resolve_left (hUne.image res).ne_empty
    rw [hU_pre, himg_univ, Set.preimage_univ]
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hUne

/-! ### 5. The Kernel `K = ker(π : CompactDual Γ → AddCircle 1)` -/

/-- The evaluation homomorphism `π : CompactDual Γ →+ AddCircle (1 : ℝ)` at `constOne`. -/
def dualEvalConstOne (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) :
    CompactDual Γ →+ AddCircle (1 : ℝ) where
  toFun χ := χ.1 ⟨constOne, h1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma continuous_dualEvalConstOne (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) :
    Continuous (dualEvalConstOne Γ h1) :=
  (continuous_apply (⟨constOne, h1⟩ : Γ)).comp continuous_subtype_val

/-- Surjectivity of `π : CompactDual Γ →+ AddCircle (1 : ℝ)`. -/
theorem dualEvalConstOne_surjective (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) :
    Function.Surjective (dualEvalConstOne Γ h1) := by
  refine dual_eval_surjective fun k hk => ?_
  have hk' : k • constOne = 0 := by
    have := congrArg Subtype.val hk
    simpa using this
  exact constOne_infinite_order hk'

/-- The kernel `K = ker(π : CompactDual Γ → AddCircle 1)` as an `AddSubgroup (CompactDual Γ)`. -/
def dualKernelSubgroup (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) :
    AddSubgroup (CompactDual Γ) :=
  (dualEvalConstOne Γ h1).ker

/-- The kernel type `K = ker π`. -/
abbrev DualKernel (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) : Type :=
  dualKernelSubgroup Γ h1

lemma isClosed_dualKernelSubgroup (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) :
    IsClosed (dualKernelSubgroup Γ h1 : Set (CompactDual Γ)) :=
  isClosed_eq (continuous_dualEvalConstOne Γ h1) continuous_const

/-- `K = ker π` is compact. -/
instance compactSpace_dualKernel (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) :
    CompactSpace (DualKernel Γ h1) :=
  isCompact_iff_compactSpace.mp (isClosed_dualKernelSubgroup Γ h1).isCompact

/-- `K = ker π` is second-countable whenever `Γ` is countable. -/
instance secondCountable_dualKernel (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ)
    [Countable Γ] : SecondCountableTopology (DualKernel Γ h1) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have : SecondCountableTopology (AddCircle (1 : ℝ)) := inferInstance
  have : SecondCountableTopology (Γ → AddCircle (1 : ℝ)) := inferInstance
  exact (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal :
    Topology.IsEmbedding (fun x : DualKernel Γ h1 => x.1.1)).secondCountableTopology

/-- the kernel `K = ker(π : CompactDual Γ → AddCircle 1)` is connected! -/
theorem connectedSpace_dualKernel (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) :
    ConnectedSpace (DualKernel Γ h1) := by
  let Q := Γ ⧸ AddSubgroup.zmultiples (⟨constOne, h1⟩ : Γ)
  have : ConnectedSpace (CompactDual Q) := dual_connected_of_torsionFree Q
  -- Continuous surjection `lift : CompactDual Q → DualKernel Γ h1` by precomposing with the quotient map.
  let lift : CompactDual Q → DualKernel Γ h1 := fun ψ =>
    ⟨⟨fun g => ψ.1 (QuotientAddGroup.mk g), fun g₁ g₂ => by
        dsimp only
        rw [QuotientAddGroup.mk_add, ψ.2]⟩, by
      change ψ.1 (QuotientAddGroup.mk (⟨constOne, h1⟩ : Γ)) = 0
      have h0 : (QuotientAddGroup.mk (⟨constOne, h1⟩ : Γ) : Q) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
      rw [h0]
      exact ψ.toAddMonoidHom.map_zero⟩
  have hlift_cont : Continuous lift := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_pi fun g => ?_
    exact (continuous_apply (QuotientAddGroup.mk g : Q)).comp continuous_subtype_val
  have hlift_surj : Function.Surjective lift := by
    intro χ
    have hker : AddSubgroup.zmultiples (⟨constOne, h1⟩ : Γ) ≤ χ.1.toAddMonoidHom.ker := by
      intro g hg
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
      change χ.1.toAddMonoidHom (k • ⟨constOne, h1⟩) = 0
      rw [map_zsmul]
      have h0 : χ.1.toAddMonoidHom ⟨constOne, h1⟩ = 0 := χ.2
      rw [h0, smul_zero]
    let ψhom : Q →+ AddCircle (1 : ℝ) := QuotientAddGroup.lift _ χ.1.toAddMonoidHom hker
    refine ⟨CompactDual.ofAddMonoidHom ψhom, Subtype.ext (Subtype.ext ?_)⟩
    ext g
    rfl
  rw [connectedSpace_iff_univ, ← hlift_surj.range_eq, ← Set.image_univ]
  exact isConnected_univ.image lift hlift_cont.continuousOn

/-- the fibre group `K × (ℝ/ℤ)` is a compact connected
Hausdorff abelian group (and second-countable when `Γ` is countable). -/
theorem connectedSpace_dualKernel_prod_circle (Γ : AddSubgroup EventualInt) (h1 : constOne ∈ Γ) :
    ConnectedSpace (DualKernel Γ h1 × AddCircle (1 : ℝ)) := by
  have : ConnectedSpace (DualKernel Γ h1) := connectedSpace_dualKernel Γ h1
  have : ConnectedSpace (AddCircle (1 : ℝ)) := connectedSpace_addCircle_one
  infer_instance

#print axioms eventualInt_isTorsionFree
#print axioms quot_constOne_isTorsionFree
#print axioms addCircle_divisible
#print axioms extend_hom_one
#print axioms exists_extend_hom
#print axioms dual_eval_surjective
#print axioms dual_connected_of_torsionFree
#print axioms dualEvalConstOne_surjective
#print axioms connectedSpace_dualKernel
#print axioms connectedSpace_dualKernel_prod_circle

end Graham.Pontryagin
