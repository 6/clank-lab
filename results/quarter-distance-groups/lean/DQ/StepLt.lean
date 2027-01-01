import DQ.Strict
import DQ.Window

/-! Lemma 4: the index-two step when the average is only assumed to be at least 1/2. The proof follows `Step.lean`. -/
namespace DQ
open Finset
variable {G : Type*} [Group G] [Finite G] {M : Subgroup G} {τ : G}

/-- Lemma 4, the step: the proof of `step` with equality allowed. -/
theorem step_lt {z : G} (hz : z ∈ M) (hM : M.index = 2) (hτ : τ ∉ M) {f g h : G → ℝ}
    (hf : Sgn f) (hg : Sgn g) (hh : Sgn h) (ht : 1/2 ≤ tri f g h)
    {ψ : M → ℝ} (hψ : SHom ψ) (oψ : ψ ⟨z, hz⟩ = -1)
    (ha : 1/2 < cor (fun m : M => f m) ψ) (hb : 1/2 < cor (fun m : M => g m) ψ)
    (hc : 1/2 < cor (fun m : M => h m) ψ)
    (sa : cor (fun m : M => f m) ψ < 1) (sb : cor (fun m : M => g m) ψ < 1) (sc : cor (fun m : M => h m) ψ < 1)
    (hcon : ∀ φ : G → ℝ, SHom φ → φ z = -1 → |cor f φ| ≤ 1/2 ∧ |cor g φ| ≤ 1/2 ∧ |cor h φ| ≤ 1/2) : False := by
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
  have sum : 2 ≤ tri f0 g0 h0 + tri f0 g1 h1 + tri f1 g0 h2 + tri f1 g1 h3 := by
    have := tri_split hM hτ f g h
    change _ = (tri f0 g0 h0 + tri f0 g1 h1 + tri f1 g0 h2 + tri f1 g1 h3) / 4 at this
    linarith
  have le1 : ∀ {k χ : M → ℝ}, Sgn k → SHom χ → |cor k χ| ≤ 1 := fun a b => cor_le_one a b.1
  by_cases hne : ψ = ψ'
  · rw [← hne] at T2 T3
    rcases hψ.1 s with hs | hs
    · -- Case 1
      rw [hs, one_mul] at T3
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
        rw [← cf, ← cg, ← ch]; exact hcon φ hφ oφ
      obtain ⟨u1, u2, u3⟩ := small 1 (Or.inl rfl)
      obtain ⟨v1, v2, v3⟩ := small (-1) (Or.inr rfl)
      rw [abs_le] at u1 u2 u3 v1 v2 v3
      have := case1 (α := cor f1 ψ) (β := cor g1 ψ) (γ := cor h1 ψ) ha hb hc
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) T0 T1 T2 T3
      linarith
    · -- Case 2
      rw [hs, neg_one_mul] at T3
      have := case2_lt ha sa hb sb hc sc
        (le1 sf1 hψ) (le1 sg1 hψ) (le1 sh1 hψ) T0 T1 T2 T3
      linarith
  · -- Case 3
    have := case3_lt (σ := ψ s) ha hb hc sa sb sc (hψ.1.abs s)
      (two_homs sf0 hψ hψ' hne) (two_homs sg0 hψ hψ' hne) (two_homs sh0 hψ hψ' hne)
      (two_homs sf1 hψ hψ' hne) (two_homs sg1 hψ hψ' hne) (two_homs sh1 hψ hψ' hne)
      T0 T1 T1' T2 T2' T3 T3'
    linarith

end DQ
