import CdTwo.Res

/-!
The deck groups are torsion-free: a finite cyclic group cannot act freely on an exact level, because
the integers have no finite free resolution over its group ring.
-/

open Finset Module

namespace CdTwo

section ring

variable {K : Type} [Group K] [Fintype K] (g : K)

/-- `g - 1`. -/
noncomputable def dg : ZG K := MonoidAlgebra.single g 1 - 1

variable (K) in
/-- The norm element. -/
noncomputable def nm : ZG K := ∑ k : K, MonoidAlgebra.single k 1

lemma aug_dg : aug K (dg g) = 0 := by rw [dg, map_sub, aug_single, map_one, sub_self]

lemma aug_nm : aug K (nm K) = Fintype.card K := by
  rw [nm, map_sum]; simp

lemma dg_nm : dg g * nm K = 0 := by
  rw [dg, sub_mul, one_mul, sub_eq_zero, nm, mul_sum]
  simp only [MonoidAlgebra.single_mul_single, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

lemma nm_mul (r : ZG K) : nm K * r = MonoidAlgebra.single 1 (aug K r) * nm K := by
  classical
  induction r using ring_ind with
  | h0 => rw [map_zero, MonoidAlgebra.single_zero, mul_zero, zero_mul]
  | ha r r' h h' => rw [mul_add, h, h', map_add, MonoidAlgebra.single_add, add_mul]
  | hs k a =>
    rw [aug_single, nm, sum_mul, mul_sum]
    simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one]
    exact Fintype.sum_equiv (Equiv.mulRight k) _ _ fun _ => rfl

lemma nm_dg : nm K * dg g = 0 := by
  rw [nm_mul, aug_dg, MonoidAlgebra.single_zero, zero_mul]

lemma nm_coeff (a : ℤ) (k : K) : (MonoidAlgebra.single 1 a * nm K : ZG K).coeff k = a := by
  classical
  rw [nm, mul_sum]
  simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have : ∀ s : Finset K, (∑ x ∈ s, (MonoidAlgebra.single x a : ZG K)).coeff k =
      if k ∈ s then a else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih =>
      rw [sum_insert hx, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases h : x = k
      · subst h; simp [hx]
      · simp [h, Ne.symm h]
  rw [this]; simp

variable (hg : ∀ k : K, ∃ i : ℕ, g ^ i = k)
include hg

lemma ker_nm {r : ZG K} (h : nm K * r = 0) : ∃ s, r = dg g * s := by
  have h0 : aug K r = 0 := by
    have := nm_coeff (K := K) (aug K r) 1
    rw [← nm_mul, h] at this; exact this.symm
  have hp : ∀ i : ℕ, ∃ s, (MonoidAlgebra.single (g ^ i) 1 : ZG K) - 1 = dg g * s := by
    intro i
    induction i with
    | zero => exact ⟨0, by rw [pow_zero, mul_zero]; exact sub_self _⟩
    | succ i ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨MonoidAlgebra.single (g ^ i) 1 + s, ?_⟩
      rw [mul_add, ← hs, dg, sub_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul, pow_succ']
      abel
  have hr : ∀ r : ZG K, ∃ s, r - MonoidAlgebra.single 1 (aug K r) = dg g * s := by
    intro r
    induction r using ring_ind with
    | h0 => exact ⟨0, by rw [map_zero, MonoidAlgebra.single_zero, sub_zero, mul_zero]⟩
    | ha r r' h h' =>
      obtain ⟨s, hs⟩ := h; obtain ⟨s', hs'⟩ := h'
      exact ⟨s + s', by rw [map_add, MonoidAlgebra.single_add, add_sub_add_comm, hs, hs', mul_add]⟩
    | hs k a =>
      obtain ⟨i, rfl⟩ := hg k
      obtain ⟨s, hs⟩ := hp i
      refine ⟨a • s, ?_⟩
      have h1 : (1 : ZG K) = MonoidAlgebra.single 1 1 := rfl
      rw [mul_smul_comm, ← hs, aug_single, smul_sub, h1]
      simp only [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  obtain ⟨s, hs⟩ := hr r
  exact ⟨s, by rwa [h0, MonoidAlgebra.single_zero, sub_zero] at hs⟩

lemma ker_dg {r : ZG K} (h : dg g * r = 0) : ∃ s, r = nm K * s := by
  have h1 : MonoidAlgebra.single g 1 * r = r := by
    rw [dg, sub_mul, one_mul] at h; exact sub_eq_zero.mp h
  have h2 : ∀ k, r.coeff (g * k) = r.coeff k := by
    intro k
    conv_lhs => rw [← h1]
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := k) (H := fun _ _ => mul_right_inj g),
      one_mul]
  have h3 : ∀ i : ℕ, r.coeff (g ^ i) = r.coeff 1 := by
    intro i
    induction i with
    | zero => rw [pow_zero]
    | succ i ih => rw [pow_succ', h2, ih]
  refine ⟨MonoidAlgebra.single 1 (r.coeff 1), ?_⟩
  rw [nm_mul, aug_single]
  apply MonoidAlgebra.ext
  ext k
  obtain ⟨i, rfl⟩ := hg k
  rw [nm_coeff, h3]

end ring

/-- Divisibility statements pass from the ring to free modules. -/
lemma lift_div {R M I : Type} [Ring R] [AddCommGroup M] [Module R M] (B : Basis I R M) {a b : R}
    (h : ∀ r, a * r = 0 → ∃ s, r = b * s) (x : M) (hx : a • x = 0) : ∃ y, x = b • y := by
  classical
  have h1 : ∀ i, a * B.repr x i = 0 := fun i => by
    have := congrArg (fun z => B.repr z i) hx
    simpa using this
  let t : R → R := fun r => if r = 0 then 0 else if h' : a * r = 0 then (h r h').choose else 0
  have ht : ∀ r, a * r = 0 → b * t r = r := by
    intro r hr
    by_cases h0 : r = 0
    · simp [t, h0]
    · simp only [t, ite_eq_right h0, dite_eq_left hr]; exact (h r hr).choose_spec.symm
  refine ⟨B.repr.symm ((B.repr x).mapRange t (ite_eq_left rfl)), ?_⟩
  apply B.repr.injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  ext i
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, ht _ (h1 i)]

namespace CubeCx

variable {ι : Type} [LinearOrder ι] {Y : CubeCx ι} {K : Type} [Group K] [MulAction K Y.Cube]

/-- A finite cyclic group acting freely on an exact level is trivial. -/
theorem cyclic_trivial (hN : Y.Acts K) (t : ℤ) (h3 : ∀ c, (Y.col c).card ≤ 3)
    (hE : ∀ x ∈ Y.on (Y.cross t), Y.lbd t x = 0 → Y.laug x = 0 →
      ∃ y ∈ Y.on (Y.cross t), Y.lbd t y = x)
    (hne : (Y.cross t).Nonempty) [Fintype K] (g : K) (hg : ∀ k : K, ∃ i : ℕ, g ^ i = k) :
    Fintype.card K = 1 := by
  have hfree : ∀ k (n : K) (s : Y.Sl hN t k), n • s = s → n = 1 := fun k n s h =>
    hN.free' n s.1 (congrArg Subtype.val h)
  obtain ⟨ex, ex0, inj, ⟨v, hv⟩⟩ := cell_exact hN t h3 hE hne
  have dN : ∀ k (x : Chn K (Y.Sl hN t k)), dg g • x = 0 → ∃ y, x = nm K • y := fun k =>
    lift_div (cbasis (hfree k)) fun _ => ker_dg g hg
  have nD : ∀ k (x : Chn K (Y.Sl hN t k)), nm K • x = 0 → ∃ y, x = dg g • y := fun k =>
    lift_div (cbasis (hfree k)) fun _ => ker_nm g hg
  have e0 : ∀ y, Y.totl hN t (Y.pdl hN t 1 y) = 0 := tot_pd hN t
  have e1 : ∀ y, Y.pdl hN t 1 (Y.pdl hN t 2 y) = 0 := pd_pd hN t 1
  obtain ⟨a₁, h1⟩ := ex0 (dg g • v) (by
    rw [map_smul, triv_smul, aug_dg]; exact zero_mul (show ℤ from Y.totl hN t v))
  obtain ⟨a₂, h2⟩ := ex (nm K • a₁) (by rw [map_smul, h1, smul_smul, nm_dg, zero_smul])
  have h4 : dg g • a₂ = 0 := inj (by rw [map_smul, h2, smul_smul, dg_nm, zero_smul, map_zero])
  obtain ⟨b₂, rfl⟩ := dN _ _ h4
  obtain ⟨b₁, h5⟩ := nD _ (a₁ - Y.pdl hN t 2 b₂) (by rw [smul_sub, ← h2, map_smul, sub_self])
  obtain ⟨b₀, h6⟩ := dN _ (v - Y.pdl hN t 1 b₁) (by
    rw [smul_sub, ← h1, ← map_smul, ← h5, map_sub, e1, sub_zero, sub_self])
  have h7 := congrArg (Y.totl hN t) h6
  rw [map_sub, e0, sub_zero, hv, map_smul, triv_smul, aug_nm] at h7
  have h7 : (1 : ℤ) = (Fintype.card K : ℤ) * (show ℤ from Y.totl hN t b₀) := h7
  have := Int.eq_one_or_neg_one_of_mul_eq_one h7.symm
  omega

end CubeCx

namespace Based

variable {Z : Cx (Fin 3)} (B : Based Z)

/-- Subgroups of the kernel act too. -/
lemma actsSub (K : Subgroup B.N) : B.U.Acts K :=
  ⟨fun n c => B.acts.col n c, fun n ε i c h => B.acts.d n ε i c h, fun n c => B.acts.ht n c,
    fun n c hc h => Subtype.ext (B.acts.free n c hc h)⟩

/-- The deck group is torsion-free. -/
theorem torsionFree {t : ℤ} (hex : ∀ x ∈ B.U.on (B.U.cross t), B.U.lbd t x = 0 → B.U.laug x = 0 →
    ∃ y ∈ B.U.on (B.U.cross t), B.U.lbd t y = x) (hne : (B.U.cross t).Nonempty) (x : B.H)
    (hx : IsOfFinOrder x) : x = 1 := by
  obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have h0 : x ∈ B.N := by
    rw [MonoidHom.mem_ker]
    have := congrArg (fun y => Multiplicative.toAdd (B.φ y)) hxm
    simp only [map_pow, MonoidHom.map_one, toAdd_pow, toAdd_one, nsmul_eq_mul] at this
    exact Multiplicative.toAdd.injective ((mul_eq_zero.mp this).resolve_left (by exact_mod_cast hm.ne'))
  let y : B.N := ⟨x, h0⟩
  have hy : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext hxm⟩
  let K := Subgroup.zpowers y
  have : Finite K := hy.finite_zpowers
  have := Fintype.ofFinite K
  have h1 := CubeCx.cyclic_trivial (B.actsSub K) t (fun c => card_finset_fin_le _) hex hne
    (⟨y, Subgroup.mem_zpowers y⟩ : K) (by
      rintro ⟨k, hk⟩
      obtain ⟨i, hi⟩ := (hy.mem_powers_iff_mem_zpowers).mpr hk
      exact ⟨i, Subtype.ext hi⟩)
  have h2 : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp h1.le
  have h3 : (⟨y, Subgroup.mem_zpowers y⟩ : K) = 1 := Subsingleton.elim _ _
  exact congrArg (fun z : K => ((z : B.N) : B.H)) h3

end Based
end CdTwo
