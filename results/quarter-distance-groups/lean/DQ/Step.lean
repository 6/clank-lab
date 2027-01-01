import DQ.Avg
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow

/-! The induction step of the three-function theorem over a subgroup of index two, and Theorem 3. -/
namespace DQ
open Finset

variable {G : Type*} [Group G] [Finite G]

/-- Averages split over an index-two subgroup, along any two injections with disjoint ranges covering `G`. -/
theorem avg_split_aux {M : Subgroup G} {j : M → G} (hj : Function.Injective j)
    (cov : ∀ x, x ∉ M → ∃ m, j m = x) (dis : ∀ m, j m ∉ M) (F : G → ℝ) :
    avg F = (avg (fun m : M => F m) + avg (fun m : M => F (j m))) / 2 := by
  classical
  have bij : Function.Bijective (Sum.elim (fun m : M => (m : G)) j) := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg _ (Subtype.ext h)
      · exact absurd (show j b ∈ M by have : (a : G) = j b := h; rw [← this]; exact a.2) (dis b)
      · exact absurd (show j a ∈ M by have : j a = (b : G) := h; rw [this]; exact b.2) (dis a)
      · exact congrArg _ (hj h)
    · intro x
      by_cases hx : x ∈ M
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · obtain ⟨m, hm⟩ := cov x hx; exact ⟨Sum.inr m, hm⟩
  rw [← avg_equiv (Equiv.ofBijective _ bij) F]
  let _ := Fintype.ofFinite M
  have c : (Nat.card (M ⊕ M) : ℝ) = 2 * Nat.card M := by
    rw [Nat.card_sum]; push_cast; ring
  have n : (Nat.card M : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have e : avg (fun x => F (Equiv.ofBijective _ bij x)) =
      ((∑ m : M, F m) + ∑ m : M, F (j m)) / (2 * Nat.card M) := by
    unfold avg; rw [c]; congr 1
    refine Eq.trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
      (Fintype.sum_sum_type (fun x => F (Sum.elim (fun m : M => (m : G)) j x)))
  have e1 : avg (fun m : M => F m) = (∑ m : M, F m) / Nat.card M := by
    rfl
  have e2 : avg (fun m : M => F (j m)) = (∑ m : M, F (j m)) / Nat.card M := by
    rfl
  rw [e, e1, e2]; field_simp

variable {M : Subgroup G} (hM : M.index = 2) {τ : G} (hτ : τ ∉ M)
include hM hτ

theorem avg_left (F : G → ℝ) : avg F = (avg (fun m : M => F m) + avg (fun m : M => F (τ * m))) / 2 := by
  refine avg_split_aux (j := fun m : M => τ * (m : G)) (fun a b h => Subtype.ext (mul_left_cancel h)) ?_ ?_ F
  · intro x hx
    have : τ⁻¹ * x ∈ M := (Subgroup.mul_mem_iff_of_index_two hM).2 (by simp [hτ, hx])
    exact ⟨⟨_, this⟩, by simp⟩
  · intro m h; exact hτ ((Subgroup.mul_mem_cancel_right M m.2).1 h)

theorem avg_right (F : G → ℝ) : avg F = (avg (fun m : M => F m) + avg (fun m : M => F (m * τ))) / 2 := by
  refine avg_split_aux (j := fun m : M => (m : G) * τ) (fun a b h => Subtype.ext (mul_right_cancel h)) ?_ ?_ F
  · intro x hx
    have : x * τ⁻¹ ∈ M := (Subgroup.mul_mem_iff_of_index_two hM).2 (by simp [hτ, hx])
    exact ⟨⟨_, this⟩, by simp⟩
  · intro m h; exact hτ ((Subgroup.mul_mem_cancel_left M m.2).1 h)

/-- The four tests on `M`. -/
theorem tri_split (f g h : G → ℝ) : tri f g h =
    (tri (fun m : M => f m) (fun m : M => g m) (fun m : M => h m)
      + tri (fun m : M => f m) (fun m : M => g (m * τ)) (fun m : M => h (m * τ))
      + tri (fun m : M => f (τ * m)) (fun m : M => g m) (fun m : M => h (τ * m))
      + tri (fun m : M => f (τ * m)) (fun m : M => g (m * τ)) (fun m : M => h (τ * m * τ))) / 4 := by
  unfold tri
  rw [avg_left hM hτ]
  have e : ∀ x : G, avg (fun y => f x * g y * h (x * y)) =
      1/2 * avg (fun m : M => f x * g m * h (x * m)) + 1/2 * avg (fun m : M => f x * g (m * τ) * h (x * (m * τ))) := by
    intro x; rw [avg_right hM hτ]; ring
  have e' : ∀ i : M → G, avg (fun x : M => avg fun y => f (i x) * g y * h (i x * y)) =
      1/2 * avg (fun x : M => avg fun m : M => f (i x) * g m * h (i x * m))
        + 1/2 * avg (fun x : M => avg fun m : M => f (i x) * g (m * τ) * h (i x * m * τ)) := by
    intro i
    rw [← avg_mul, ← avg_mul, ← avg_add]; congr 1; funext x
    rw [e]; simp only [mul_assoc]
  rw [e' (fun x => x), e' (fun x => τ * x)]
  simp only [Subgroup.coe_mul, mul_assoc]
  ring

/-- Conjugation of `M` by `τ`. -/
theorem conj_mem (m : M) : τ⁻¹ * m * τ ∈ M := by
  have := Subgroup.normal_of_index_eq_two hM
  simpa using this.conj_mem m m.2 τ⁻¹

omit hM hτ

/-- Theorem 3, the step: a good homomorphism on `M` for the test `00` gives one on `G`. -/
theorem step {z : G} (hz : z ∈ M) (hM : M.index = 2) (hτ : τ ∉ M) {f g h : G → ℝ}
    (hf : Sgn f) (hg : Sgn g) (hh : Sgn h) (ht : 1/2 < tri f g h)
    {ψ : M → ℝ} (hψ : SHom ψ) (oψ : ψ ⟨z, hz⟩ = -1)
    (ha : 1/2 < cor (fun m : M => f m) ψ) (hb : 1/2 < cor (fun m : M => g m) ψ)
    (hc : 1/2 < cor (fun m : M => h m) ψ) :
    ∃ φ : G → ℝ, SHom φ ∧ φ z = -1 ∧ 1/2 < |cor f φ| := by
  have nM := Subgroup.normal_of_index_eq_two hM
  have t2 : τ * τ ∈ M := (Subgroup.mul_mem_iff_of_index_two hM).2 Iff.rfl
  let c : M ≃* M := (MulAut.conjNormal (H := M) τ⁻¹)
  have hcv : ∀ m : M, ((c m : M) : G) = τ⁻¹ * m * τ := by
    intro m; simp [c, MulAut.conjNormal_apply]
  let ψ' : M → ℝ := fun m => ψ (c m)
  have hψ' : SHom ψ' := ⟨fun m => hψ.1 _, fun x y => by simp only [ψ', map_mul, hψ.2]⟩
  let s : M := ⟨τ * τ, t2⟩
  -- functions on `M`
  let f0 : M → ℝ := fun m => f m
  let g0 : M → ℝ := fun m => g m
  let h0 : M → ℝ := fun m => h m
  let f1 : M → ℝ := fun m => f (τ * m)
  let g1 : M → ℝ := fun m => g (m * τ)
  let h1 : M → ℝ := fun m => h (m * τ)
  let h2 : M → ℝ := fun m => h (τ * m)
  let h3 : M → ℝ := fun m => h (τ * m * τ)
  have sf0 : Sgn f0 := fun m => hf _
  have sg0 : Sgn g0 := fun m => hg _
  have sh0 : Sgn h0 := fun m => hh _
  have sf1 : Sgn f1 := fun m => hf _
  have sg1 : Sgn g1 := fun m => hg _
  have sh1 : Sgn h1 := fun m => hh _
  have sh2 : Sgn h2 := fun m => hh _
  have sh3 : Sgn h3 := fun m => hh _
  have cc : ∀ m, ψ' (c m) = ψ m := by
    intro m
    have : c (c m) = s⁻¹ * m * s := by
      apply Subtype.ext; simp only [hcv, Subgroup.coe_mul, Subgroup.coe_inv, s]; group
    simp only [ψ', this, hψ.2, hψ.inv]
    linear_combination (ψ m) * hψ.1.sq s
  have cs : c s = s := by
    apply Subtype.ext; simp only [hcv, s]; group
  -- correlations of `h2`, `h3`
  have e2 : ∀ m, h2 m = h1 (c.symm m) := by
    intro m
    obtain ⟨n, rfl⟩ := c.surjective m
    simp only [MulEquiv.symm_apply_apply, h2, h1, hcv]; congr 1; group
  have e3 : ∀ m, h3 m = h0 (c.symm m * s) := by
    intro m
    obtain ⟨n, rfl⟩ := c.surjective m
    simp only [MulEquiv.symm_apply_apply, h3, h0, hcv, Subgroup.coe_mul, s]; congr 1; group
  have k2 : cor h2 ψ = cor h1 ψ' := by
    unfold cor; rw [← avg_equiv c.toEquiv (fun m => h2 m * ψ m)]
    congr 1; funext m; simp [e2, ψ']
  have k2' : cor h2 ψ' = cor h1 ψ := by
    unfold cor; rw [← avg_equiv c.toEquiv (fun m => h2 m * ψ' m)]
    congr 1; funext m
    show h2 (c m) * ψ' (c m) = _
    rw [cc, e2, MulEquiv.symm_apply_apply]
  have k3 : ∀ χ : M → ℝ, SHom χ → cor h3 (fun m => χ (c.symm m)) = χ s * cor h0 χ := by
    intro χ hχ
    unfold cor
    rw [← avg_equiv c.toEquiv (fun m => h3 m * χ (c.symm m)), ← avg_equiv (Equiv.mulRight s) (fun m => h0 m * χ m), ← avg_mul]
    congr 1; funext m
    show h3 (c m) * χ (c.symm (c m)) = χ s * (h0 (m * s) * χ (m * s))
    rw [e3, MulEquiv.symm_apply_apply, hχ.2]
    linear_combination (-(h0 (m * s) * χ m)) * hχ.1.sq s
  have k3a : cor h3 ψ = ψ s * cor h0 ψ' := by
    have := k3 ψ' hψ'
    simpa [ψ', cs] using this
  have k3b : cor h3 ψ' = ψ s * cor h0 ψ := by
    have := k3 ψ hψ
    rw [← this]; congr 1; funext m
    obtain ⟨n, rfl⟩ := c.surjective m
    rw [cc, MulEquiv.symm_apply_apply]
  -- the tests
  have T0 := lemma1_tri sf0 sg0 sh0 hψ
  have T1 := lemma1_tri sf0 sg1 sh1 hψ
  have T1' := lemma1_tri sf0 sg1 sh1 hψ'
  have T2 := lemma1_tri sf1 sg0 sh2 hψ
  have T2' := lemma1_tri sf1 sg0 sh2 hψ'
  have T3 := lemma1_tri sf1 sg1 sh3 hψ
  have T3' := lemma1_tri sf1 sg1 sh3 hψ'
  rw [k2] at T2; rw [k2'] at T2'; rw [k3a] at T3; rw [k3b] at T3'
  have sum : 2 < tri f0 g0 h0 + tri f0 g1 h1 + tri f1 g0 h2 + tri f1 g1 h3 := by
    have := tri_split hM hτ f g h
    change _ = (tri f0 g0 h0 + tri f0 g1 h1 + tri f1 g0 h2 + tri f1 g1 h3) / 4 at this
    linarith
  have le1 : ∀ {k χ : M → ℝ}, Sgn k → SHom χ → |cor k χ| ≤ 1 := fun a b => cor_le_one a b.1
  by_cases hne : ψ = ψ'
  · rw [← hne] at T2 T3
    rcases hψ.1 s with hs | hs
    · -- Case 1
      rw [hs, one_mul] at T3
      by_contra hcon
      push Not at hcon
      -- the two extensions
      have ext : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∃ φ : G → ℝ, SHom φ ∧ φ z = -1 ∧
          (∀ m : M, φ m = ψ m) ∧ (∀ m : M, φ (τ * m) = e * ψ m) ∧ (∀ m : M, φ (m * τ) = e * ψ m) := by
        intro e he
        have ee : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
        classical
        have tm : ∀ {x : G}, x ∉ M → τ⁻¹ * x ∈ M := fun {x} hx =>
          (Subgroup.mul_mem_iff_of_index_two hM).2 (by simp [hτ, hx])
        let φ : G → ℝ := fun x => if hx : x ∈ M then ψ ⟨x, hx⟩ else e * ψ ⟨τ⁻¹ * x, tm hx⟩
        have p0 : ∀ m : M, φ m = ψ m := fun m => by simp [φ]
        have p1 : ∀ m : M, φ (τ * m) = e * ψ m := fun m => by
          have : τ * (m : G) ∉ M := fun h => hτ ((Subgroup.mul_mem_cancel_right M m.2).1 h)
          simp only [φ, dif_neg this]; congr 2; apply Subtype.ext; simp
        have inv : ∀ m, ψ (c m) = ψ m := fun m => (congrFun hne m).symm
        have p2 : ∀ m : M, φ (m * τ) = e * ψ m := fun m => by
          have : (m : G) * τ = τ * (c m : M) := by rw [hcv]; group
          rw [this, p1, inv]
        refine ⟨φ, ⟨?_, ?_⟩, ?_, p0, p1, p2⟩
        · intro x
          by_cases hx : x ∈ M
          · rw [show x = ((⟨x, hx⟩ : M) : G) from rfl, p0]; exact hψ.1 _
          · rw [show x = τ * ((⟨_, tm hx⟩ : M) : G) by simp, p1]
            rcases he with h | h <;> rcases hψ.1 ⟨_, tm hx⟩ with h' | h' <;> rw [h, h'] <;> norm_num
        · have cases : ∀ x : G, (∃ m : M, x = m) ∨ ∃ m : M, x = τ * m := by
            intro x
            by_cases hx : x ∈ M
            · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
            · exact Or.inr ⟨⟨_, tm hx⟩, by simp⟩
          intro x y
          rcases cases x with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases cases y with ⟨n, rfl⟩ | ⟨n, rfl⟩
          · rw [← Subgroup.coe_mul, p0, p0, p0, hψ.2]
          · have : (m : G) * (τ * n) = τ * ((c m * n : M) : G) := by rw [Subgroup.coe_mul, hcv]; group
            rw [this, p1, p1, p0, hψ.2, inv]; ring
          · rw [mul_assoc, ← Subgroup.coe_mul, p1, p1, p0, hψ.2]; ring
          · have : (τ * (m : G)) * (τ * n) = ((s * c m * n : M) : G) := by
              simp only [Subgroup.coe_mul, hcv, s]; group
            rw [this, p0, p1, p1, hψ.2, hψ.2, inv, hs]
            linear_combination (-(ψ m * ψ n)) * ee
        · rw [show z = ((⟨z, hz⟩ : M) : G) from rfl, p0, oψ]
      have small : ∀ e : ℝ, (e = 1 ∨ e = -1) →
          |(cor f0 ψ + e * cor f1 ψ) / 2| ≤ 1/2 ∧ |(cor g0 ψ + e * cor g1 ψ) / 2| ≤ 1/2 ∧
          |(cor h0 ψ + e * cor h1 ψ) / 2| ≤ 1/2 := by
        intro e he
        obtain ⟨φ, hφ, oφ, p0, p1, p2⟩ := ext e he
        have cf : cor f φ = (cor f0 ψ + e * cor f1 ψ) / 2 := by
          unfold cor; rw [avg_left hM hτ, ← avg_mul]; simp only [p0, p1, f0, f1]
          congr 3; funext m; ring
        have cg : cor g φ = (cor g0 ψ + e * cor g1 ψ) / 2 := by
          unfold cor; rw [avg_right hM hτ, ← avg_mul]; simp only [p0, p2, g0, g1]
          congr 3; funext m; ring
        have ch : cor h φ = (cor h0 ψ + e * cor h1 ψ) / 2 := by
          unfold cor; rw [avg_right hM hτ, ← avg_mul]; simp only [p0, p2, h0, h1]
          congr 3; funext m; ring
        have T := lemma1_tri hf hg hh hφ
        have F := hcon φ hφ oφ
        rw [← cf, ← cg, ← ch]
        refine ⟨F, ?_, ?_⟩
        · by_contra hk
          exact absurd (T.swap12.big ht (not_le.1 hk) (cor_le_one hg hφ.1) (cor_le_one hf hφ.1) (cor_le_one hh hφ.1)).1 (not_lt.2 F)
        · by_contra hk
          exact absurd (T.swap13.big ht (not_le.1 hk) (cor_le_one hh hφ.1) (cor_le_one hg hφ.1) (cor_le_one hf hφ.1)).2.1 (not_lt.2 F)
      obtain ⟨u1, u2, u3⟩ := small 1 (Or.inl rfl)
      obtain ⟨v1, v2, v3⟩ := small (-1) (Or.inr rfl)
      rw [abs_le] at u1 u2 u3 v1 v2 v3
      have := case1 (α := cor f1 ψ) (β := cor g1 ψ) (γ := cor h1 ψ) ha hb hc
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) T0 T1 T2 T3
      linarith
    · -- Case 2
      rw [hs, neg_one_mul] at T3
      have := case2 ha (le_of_abs_le (le1 sf0 hψ)) hb (le_of_abs_le (le1 sg0 hψ)) hc (le_of_abs_le (le1 sh0 hψ))
        (le1 sf1 hψ) (le1 sg1 hψ) (le1 sh1 hψ) T0 T1 T2 T3
      linarith
  · -- Case 3
    have := case3 (σ := ψ s) ha hb hc (hψ.1.abs s)
      (two_homs sf0 hψ hψ' hne) (two_homs sg0 hψ hψ' hne) (two_homs sh0 hψ hψ' hne)
      (two_homs sf1 hψ hψ' hne) (two_homs sg1 hψ hψ' hne) (two_homs sh1 hψ hψ' hne)
      T0 T1 T1' T2 T2' T3 T3'
    linarith

end DQ
