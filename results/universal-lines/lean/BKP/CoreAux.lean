import BKP.Basic

/-! Auxiliary algebra: multilinearity of `det4`, independence consequences
of `FourIndep`, and elementary facts about `unitDir` and smooth tangents. -/

open Matrix Filter Topology Set

namespace BKP

/-- The explicit expansion of `det4` along its first column. -/
theorem det4_expand (x y z w : V4) : det4 x y z w =
    x 0 * (y 1 * (z 2 * w 3 - z 3 * w 2) - y 2 * (z 1 * w 3 - z 3 * w 1)
      + y 3 * (z 1 * w 2 - z 2 * w 1))
  - x 1 * (y 0 * (z 2 * w 3 - z 3 * w 2) - y 2 * (z 0 * w 3 - z 3 * w 0)
      + y 3 * (z 0 * w 2 - z 2 * w 0))
  + x 2 * (y 0 * (z 1 * w 3 - z 3 * w 1) - y 1 * (z 0 * w 3 - z 3 * w 0)
      + y 3 * (z 0 * w 1 - z 1 * w 0))
  - x 3 * (y 0 * (z 1 * w 2 - z 2 * w 1) - y 1 * (z 0 * w 2 - z 2 * w 0)
      + y 2 * (z 0 * w 1 - z 1 * w 0)) := by
  rw [det4, ← Matrix.det_transpose]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem det4_sub1 (x x' y z w : V4) : det4 (x - x') y z w = det4 x y z w - det4 x' y z w := by
  simp only [det4_expand, Pi.sub_apply]; ring

theorem det4_sub_comm (x x' y z w : V4) : det4 (x - x') y z w = - det4 (x' - x) y z w := by
  simp only [det4_expand, Pi.sub_apply]; ring

theorem det4_swap23_neg (x y z w : V4) : det4 x y z w = - det4 x z y w := by
  simp only [det4_expand]; ring

theorem det4_rep24 (x y z : V4) : det4 x y z y = 0 := by
  simp only [det4_expand]; ring

theorem det4_rep34 (x y z : V4) : det4 x y z z = 0 := by
  simp only [det4_expand]; ring

/-- `det4 x y z ·` as a linear functional. -/
noncomputable def det4L (x y z : V4) : V4 →ₗ[ℝ] ℝ where
  toFun w := det4 x y z w
  map_add' w w' := by simp only [det4_expand, Pi.add_apply]; ring
  map_smul' c w := by simp only [det4_expand, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem det4L_apply (x y z w : V4) : det4L x y z w = det4 x y z w := rfl

/-- `det4 x · z w` as a linear functional. -/
noncomputable def det4L2 (x z w : V4) : V4 →ₗ[ℝ] ℝ where
  toFun y := det4 x y z w
  map_add' y y' := by simp only [det4_expand, Pi.add_apply]; ring
  map_smul' c y := by simp only [det4_expand, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem det4L2_apply (x y z w : V4) : det4L2 x z w y = det4 x y z w := rfl

/-- `det4 · · z w` as a bilinear form. -/
noncomputable def det4B (z w : V4) : V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => det4 x y z w)
    (fun _ _ _ => by simp only [det4_expand, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [det4_expand, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [det4_expand, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [det4_expand, Pi.smul_apply, smul_eq_mul]; ring)

@[simp] theorem det4B_apply (x y z w : V4) : det4B z w x y = det4 x y z w := rfl

/-- The space carrying `S(s)` in coordinates: a bilinear and a linear form. -/
abbrev PlE := (V4 →ₗ[ℝ] V4 →ₗ[ℝ] ℝ) × (V4 →ₗ[ℝ] ℝ)

/-- The pairing with `ℓ(u)`: `(B, c) ↦ B(x, y) - c(y)`. -/
noncomputable def pairL (x y : V4) : PlE →ₗ[ℝ] ℝ where
  toFun p := p.1 x y - p.2 y
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply]; ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring

@[simp] theorem pairL_apply (x y : V4) (p : PlE) : pairL x y p = p.1 x y - p.2 y := rfl

theorem det4_eq_det (x₁ x₂ x₃ x₄ : V4) :
    det4 x₁ x₂ x₃ x₄ = (Matrix.of ![x₁, x₂, x₃, x₄]).det := by
  rw [det4, ← Matrix.det_transpose]; rfl

/-- A nonzero determinant forbids nontrivial linear relations among its columns. -/
theorem coeffs_zero {x₁ x₂ x₃ x₄ : V4} (h : det4 x₁ x₂ x₃ x₄ ≠ 0) {c₁ c₂ c₃ c₄ : ℝ}
    (hc : c₁ • x₁ + c₂ • x₂ + c₃ • x₃ + c₄ • x₄ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  rw [det4_eq_det] at h
  have hz := Matrix.eq_zero_of_vecMul_eq_zero h (v := ![c₁, c₂, c₃, c₄]) (by
    funext i
    have := congrFun hc i
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four] using this)
  exact ⟨congrFun hz 0, congrFun hz 1, congrFun hz 2, congrFun hz 3⟩

/-- A nonzero determinant: a functional vanishing on the four columns is zero. -/
theorem functional_zero {x₁ x₂ x₃ x₄ : V4} (h : det4 x₁ x₂ x₃ x₄ ≠ 0) (χ : V4 →ₗ[ℝ] ℝ)
    (h₁ : χ x₁ = 0) (h₂ : χ x₂ = 0) (h₃ : χ x₃ = 0) (h₄ : χ x₄ = 0) (y : V4) : χ y = 0 := by
  rw [det4_eq_det] at h
  set c : V4 := fun i => χ fun j => if i = j then 1 else 0 with hcdef
  have key : ∀ x : V4, χ x = x ⬝ᵥ c := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ χ x]
    simp [dotProduct, c]
  have hz : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero h (by
    funext j
    fin_cases j <;> simp [Matrix.mulVec, ← key, h₁, h₂, h₃, h₄])
  rw [key, hz, dotProduct_zero]

theorem exists_other {l r : ℝ} (h : l < r) (F : Finset ℝ) : ∃ w ∈ Ioo l r, w ∉ F :=
  (Set.Ioo_infinite h).exists_notMem_finset F

/-- Three directions at distinct parameters are independent (from `FourIndep`). -/
theorem indep3 {l r : ℝ} {v : ℝ → V4} (h4 : FourIndep (Ioo l r) v) {t₁ t₂ t₃ : ℝ}
    (h₁ : t₁ ∈ Ioo l r) (h₂ : t₂ ∈ Ioo l r) (h₃ : t₃ ∈ Ioo l r)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) {c₁ c₂ c₃ : ℝ}
    (hc : c₁ • v t₁ + c₂ • v t₂ + c₃ • v t₃ = 0) : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  obtain ⟨w, hw, hwF⟩ := exists_other (h₁.1.trans h₁.2) {t₁, t₂, t₃}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwF
  obtain ⟨hw1, hw2, hw3⟩ := hwF
  have hd := h4 t₁ h₁ t₂ h₂ t₃ h₃ w hw h12 h13 (Ne.symm hw1) h23 (Ne.symm hw2) (Ne.symm hw3)
  obtain ⟨e₁, e₂, e₃, -⟩ := coeffs_zero hd (c₄ := 0) (by simpa using hc)
  exact ⟨e₁, e₂, e₃⟩

/-- Two directions at distinct parameters are independent. -/
theorem indep2 {l r : ℝ} {v : ℝ → V4} (h4 : FourIndep (Ioo l r) v) {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ Ioo l r) (h₂ : t₂ ∈ Ioo l r) (h12 : t₁ ≠ t₂) {c₁ c₂ : ℝ}
    (hc : c₁ • v t₁ + c₂ • v t₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨w, hw, hwF⟩ := exists_other (h₁.1.trans h₁.2) {t₁, t₂}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwF
  obtain ⟨e₁, e₂, -⟩ := indep3 h4 h₁ h₂ hw h12 (Ne.symm hwF.1) (Ne.symm hwF.2) (c₃ := 0)
    (by simpa using hc)
  exact ⟨e₁, e₂⟩

theorem v_ne_zero {l r : ℝ} {v : ℝ → V4} (h4 : FourIndep (Ioo l r) v) {t : ℝ}
    (ht : t ∈ Ioo l r) : v t ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hwF⟩ := exists_other (ht.1.trans ht.2) {t}
  simp only [Finset.mem_singleton] at hwF
  have := (indep2 h4 ht hw (Ne.symm hwF) (c₁ := 1) (c₂ := 0) (by simp [h0])).1
  exact one_ne_zero this

theorem proj_ne_zero {l r : ℝ} {v : ℝ → V4} (h4 : FourIndep (Ioo l r) v) {s x : ℝ}
    (hs : s ∈ Ioo l r) (hx : x ∈ Ioo l r) (hxs : x ≠ s) : proj v s x ≠ 0 := by
  intro h
  have hc : (1 : ℝ) • v x + (-((v x ⬝ᵥ v s) / (v s ⬝ᵥ v s))) • v s = 0 := by
    rw [proj] at h; rw [← h]; simp [sub_eq_add_neg, neg_smul]
  exact one_ne_zero (indep2 h4 hx hs hxs hc).1

/-- A functional vanishing at `v s` sees `v x` through `n_s(x)` with a nonnegative factor. -/
theorem map_unitDir (φ : V4 →ₗ[ℝ] ℝ) {v : ℝ → V4} {s : ℝ} (h : φ (v s) = 0) (x : ℝ) :
    φ (unitDir v s x) = (Real.sqrt (proj v s x ⬝ᵥ proj v s x))⁻¹ * φ (v x) := by
  simp [unitDir, proj, map_sub, map_smul, h]

theorem pos_of_map_unitDir {φ : V4 →ₗ[ℝ] ℝ} {v : ℝ → V4} {s : ℝ} (h : φ (v s) = 0) {x : ℝ}
    (hx : 0 < φ (unitDir v s x)) : 0 < φ (v x) := by
  rw [map_unitDir φ h] at hx
  by_contra hn
  rw [not_lt] at hn
  exact absurd hx (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) hn))

theorem neg_of_map_unitDir {φ : V4 →ₗ[ℝ] ℝ} {v : ℝ → V4} {s : ℝ} (h : φ (v s) = 0) {x : ℝ}
    (hx : φ (unitDir v s x) < 0) : φ (v x) < 0 := by
  rw [map_unitDir φ h] at hx
  by_contra hn
  rw [not_lt] at hn
  exact absurd hx (not_lt.mpr (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hn))

theorem unitDir_dot_self {v : ℝ → V4} {s x : ℝ} (hp : proj v s x ≠ 0) :
    unitDir v s x ⬝ᵥ unitDir v s x = 1 := by
  set q := proj v s x ⬝ᵥ proj v s x with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hqne : q ≠ 0 := fun h0 => hp (dotProduct_self_eq_zero.mp h0)
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0
  have hsne : Real.sqrt q ≠ 0 := fun h0 => hqne (by rw [← hsq, h0, zero_mul])
  rw [unitDir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hq]
  calc (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * q)
      = q / (Real.sqrt q * Real.sqrt q) := by field_simp
    _ = 1 := by rw [hsq, div_self hqne]

theorem unitDir_dot_v {v : ℝ → V4} {s : ℝ} (hs0 : v s ≠ 0) (x : ℝ) :
    unitDir v s x ⬝ᵥ v s = 0 := by
  have hne : v s ⬝ᵥ v s ≠ 0 := fun h0 => hs0 (dotProduct_self_eq_zero.mp h0)
  have hp : proj v s x ⬝ᵥ v s = 0 := by
    rw [proj, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
  rw [unitDir, smul_dotProduct, hp, smul_zero]

/-- A smooth tangent is a unit vector orthogonal to `v s`. -/
theorem smooth_facts {l r : ℝ} {v : ℝ → V4} (h4 : FourIndep (Ioo l r) v) {s : ℝ}
    (hs : s ∈ Ioo l r) {k : V4} (hk : SmoothAt v s k) : k ⬝ᵥ v s = 0 ∧ k ⬝ᵥ k = 1 := by
  have hev : Ioo s r ∈ 𝓝[>] s := Ioo_mem_nhdsGT hs.2
  constructor
  · have hc : Continuous fun x : V4 => x ⬝ᵥ v s := continuous_id.dotProduct continuous_const
    have h1 := (hc.tendsto k).comp hk.1
    have h2 : Tendsto (fun x => unitDir v s x ⬝ᵥ v s) (𝓝[>] s) (𝓝 0) := by
      simp only [unitDir_dot_v (v_ne_zero h4 hs)]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  · have hc : Continuous fun x : V4 => x ⬝ᵥ x := continuous_id.dotProduct continuous_id
    have h1 := (hc.tendsto k).comp hk.1
    have h2 : Tendsto (fun x => unitDir v s x ⬝ᵥ unitDir v s x) (𝓝[>] s) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with x hx
      exact (unitDir_dot_self (proj_ne_zero h4 hs ⟨hs.1.trans hx.1, hx.2⟩ (ne_of_gt hx.1))).symm
    exact tendsto_nhds_unique h1 h2

/-- If `k ∉ span (v u, v s)` (as an explicit combination), then `v u, v s, k` are independent. -/
theorem indep_of_not_span {l r : ℝ} {v : ℝ → V4} (h4 : FourIndep (Ioo l r) v) {u s : ℝ}
    (hu : u ∈ Ioo l r) (hs : s ∈ Ioo l r) (hus : u ≠ s) {k : V4}
    (hnot : ¬ ∃ α β : ℝ, k = α • v u + β • v s) : LinearIndependent ℝ ![v u, v s, k] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc
  have hc2 : c 2 = 0 := by
    by_contra h
    apply hnot
    refine ⟨-(c 0 / c 2), -(c 1 / c 2), ?_⟩
    have hk2 : c 2 • k = -(c 0 • v u + c 1 • v s) :=
      eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hc)
    calc k = (c 2)⁻¹ • (c 2 • k) := by rw [smul_smul, inv_mul_cancel₀ h, one_smul]
      _ = (c 2)⁻¹ • (-(c 0 • v u + c 1 • v s)) := by rw [hk2]
      _ = -(c 0 / c 2) • v u + -(c 1 / c 2) • v s := by
        simp only [smul_neg, smul_add, smul_smul, neg_smul, neg_add, div_eq_inv_mul]
  rw [hc2, zero_smul, add_zero] at hc
  obtain ⟨h0, h1⟩ := indep2 h4 hu hs hus hc
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact hc2

/-- A unit tangent orthogonal to `v s` lies in `span (v u, v s)` for at most one `u ≠ s`. -/
theorem two_span_false {l r : ℝ} {v : ℝ → V4} (h4 : FourIndep (Ioo l r) v) {u₁ u₂ s : ℝ}
    (hu₁ : u₁ ∈ Ioo l r) (hu₂ : u₂ ∈ Ioo l r) (hs : s ∈ Ioo l r) (h12 : u₁ ≠ u₂)
    (h1s : u₁ ≠ s) (h2s : u₂ ≠ s) {k : V4} (hkv : k ⬝ᵥ v s = 0) (hkk : k ⬝ᵥ k = 1)
    {α₁ β₁ α₂ β₂ : ℝ} (e₁ : k = α₁ • v u₁ + β₁ • v s) (e₂ : k = α₂ • v u₂ + β₂ • v s) :
    False := by
  have hrel : α₁ • v u₁ + (-α₂) • v u₂ + (β₁ - β₂) • v s = 0 := by
    have e := e₁.symm.trans e₂
    rw [neg_smul, sub_smul]
    rw [← sub_eq_zero] at e
    rw [← e]
    abel
  obtain ⟨ha₁, -, -⟩ := indep3 h4 hu₁ hu₂ hs h12 h1s h2s hrel
  rw [ha₁, zero_smul, zero_add] at e₁
  have hne : v s ⬝ᵥ v s ≠ 0 := fun h0 => v_ne_zero h4 hs (dotProduct_self_eq_zero.mp h0)
  have hb : β₁ = 0 := by
    rw [e₁, smul_dotProduct, smul_eq_mul] at hkv
    exact (mul_eq_zero.mp hkv).resolve_right hne
  rw [hb, zero_smul] at e₁
  rw [e₁, dotProduct_zero] at hkk
  exact zero_ne_one hkk

end BKP
