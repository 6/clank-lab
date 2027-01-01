import DQ.StepLt

/-! Theorem 5: threshold 1/2 for one odd function. -/
namespace DQ
universe u

/-- `F` or `-F` is close to an odd homomorphism. -/
def Near {G : Type*} [Group G] [Finite G] (F : G → ℝ) (z : G) : Prop :=
  ∃ ψ : G → ℝ, SHom ψ ∧ ψ z = -1 ∧ 1 ≤ 2 * (cor F ψ * cor F ψ)

section
variable {G : Type*} [Group G] [Finite G]

theorem cor_eq_one {k ψ : G → ℝ} (hk : Sgn k) (hψ : Sgn ψ) (h : |cor k ψ| = 1) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ m, k m = e * ψ m := by
  have key : ∀ e : ℝ, (e = 1 ∨ e = -1) → cor k ψ = e → ∀ m, k m = e * ψ m := by
    intro e he hc m
    have ee : e * e = 1 := by rcases he with r | r <;> rw [r] <;> norm_num
    have := avg_eq_zero (f := fun m => 1 - e * (k m * ψ m))
      (fun m => by
        rcases he with r | r <;> rcases hk m with a | a <;> rcases hψ m with b | b <;> rw [r, a, b] <;> norm_num)
      (by rw [avg_sub, avg_const, avg_mul]; show 1 - e * cor k ψ = 0; rw [hc, ee]; ring) m
    rcases he with r | r <;> rcases hk m with a | a <;> rcases hψ m with b | b <;> rw [r, a, b] at this ⊢ <;> first | (norm_num; done) | (norm_num at this; done)
  rcases abs_cases (cor k ψ) with ⟨a, _⟩ | ⟨a, _⟩
  · exact ⟨1, Or.inl rfl, key 1 (Or.inl rfl) (by linarith)⟩
  · exact ⟨-1, Or.inr rfl, key (-1) (Or.inr rfl) (by linarith)⟩

/-- Triple correlation when one function is a homomorphism. -/
theorem tri_hom1 {ψ g h : G → ℝ} (hψ : SHom ψ) : tri ψ g h = cor g ψ * cor h ψ := by
  unfold tri
  rw [avg_comm]
  have : ∀ y, avg (fun x => ψ x * g y * h (x * y)) = g y * ψ y * cor h ψ := by
    intro y
    unfold cor
    rw [← avg_equiv (Equiv.mulRight y) (fun x => h x * ψ x), ← avg_mul]
    congr 1; funext x
    simp only [Equiv.coe_mulRight, hψ.2]
    linear_combination (-(ψ x * g y * h (x * y))) * hψ.1.sq y
  simp only [this]; rw [avg_mul_right]; rfl

theorem tri_hom3 {ψ f g : G → ℝ} (hψ : SHom ψ) : tri f g ψ = cor f ψ * cor g ψ := by
  unfold tri cor
  rw [← avg_mul_right]; congr 1; funext x
  rw [← avg_mul]; congr 1; funext y
  rw [hψ.2]; ring

theorem tri_hom2 {ψ f h : G → ℝ} (hψ : SHom ψ) : tri f ψ h = cor f ψ * cor h ψ := by
  unfold tri
  have : ∀ x, avg (fun y => f x * ψ y * h (x * y)) = f x * ψ x * cor h ψ := by
    intro x
    unfold cor
    rw [← avg_equiv (Equiv.mulLeft x) (fun y => h y * ψ y), ← avg_mul]
    congr 1; funext y
    simp only [Equiv.coe_mulLeft, hψ.2]
    linear_combination (-(f x * ψ y * h (x * y))) * hψ.1.sq x
  simp only [this]; rw [avg_mul_right]; rfl

/-- Conjugation of a subgroup of index two. -/
noncomputable def cj {M : Subgroup G} (hM : M.index = 2) (p : G) : M ≃* M :=
  haveI := Subgroup.normal_of_index_eq_two hM
  MulAut.conjNormal (H := M) p⁻¹

theorem cj_val {M : Subgroup G} (hM : M.index = 2) (p : G) (m : M) : ((cj hM p m : M) : G) = p⁻¹ * m * p := by
  have := Subgroup.normal_of_index_eq_two hM
  simp [cj]

theorem SHom.cj {M : Subgroup G} (hM : M.index = 2) (p : G) {ψ : M → ℝ} (h : SHom ψ) : SHom fun m => ψ (cj hM p m) :=
  ⟨fun _ => h.1 _, fun x y => by simp only [map_mul, h.2]⟩

/-- Extension of an invariant homomorphism from a subgroup of index two. -/
theorem extend {M : Subgroup G} (hM : M.index = 2) {τ : G} (hτ : τ ∉ M) (t2 : τ * τ ∈ M) {ψ : M → ℝ} (hψ : SHom ψ)
    (inv : ∀ m, ψ (DQ.cj hM τ m) = ψ m) (hs : ψ ⟨τ * τ, t2⟩ = 1) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ φ : G → ℝ, SHom φ ∧ (∀ m : M, φ m = ψ m) ∧ ∀ m : M, φ (m * τ) = e * ψ m := by
  have ee : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  classical
  have tm : ∀ {x : G}, x ∉ M → x * τ⁻¹ ∈ M := fun {x} hx =>
    (Subgroup.mul_mem_iff_of_index_two hM).2 (by simp [hτ, hx])
  let φ : G → ℝ := fun x => if hx : x ∈ M then ψ ⟨x, hx⟩ else e * ψ ⟨x * τ⁻¹, tm hx⟩
  have p0 : ∀ m : M, φ m = ψ m := fun m => by simp [φ]
  have p1 : ∀ m : M, φ (m * τ) = e * ψ m := fun m => by
    have : (m : G) * τ ∉ M := fun h => hτ ((Subgroup.mul_mem_cancel_left M m.2).1 h)
    simp only [φ, dif_neg this]; congr 2; apply Subtype.ext; simp
  have cases : ∀ x : G, (∃ m : M, x = m) ∨ ∃ m : M, x = m * τ := by
    intro x
    by_cases hx : x ∈ M
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · exact Or.inr ⟨⟨_, tm hx⟩, by simp⟩
  have inv' : ∀ m n : M, (n : G) = τ * m * τ⁻¹ → ψ n = ψ m := by
    intro m n h
    rw [← inv n]; congr 1; apply Subtype.ext; rw [cj_val, h]; group
  have nM := Subgroup.normal_of_index_eq_two hM
  refine ⟨φ, ⟨?_, ?_⟩, p0, p1⟩
  · intro x
    rcases cases x with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [p0]; exact hψ.1 _
    · rw [p1]; rcases he with h | h <;> rcases hψ.1 m with h' | h' <;> rw [h, h'] <;> norm_num
  · intro x y
    rcases cases x with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases cases y with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [← Subgroup.coe_mul, p0, p0, p0, hψ.2]
    · rw [← mul_assoc, ← Subgroup.coe_mul, p1, p1, p0, hψ.2]; ring
    · have hn : τ * (n : G) * τ⁻¹ ∈ M := nM.conj_mem n n.2 τ
      have : (m : G) * τ * n = ((m * ⟨_, hn⟩ : M) : G) * τ := by simp only [Subgroup.coe_mul]; group
      rw [this, p1, p1, p0, hψ.2, inv' n ⟨_, hn⟩ rfl]; ring
    · have hn : τ * (n : G) * τ⁻¹ ∈ M := nM.conj_mem n n.2 τ
      have : (m : G) * τ * (n * τ) = ((m * ⟨_, hn⟩ * ⟨τ * τ, t2⟩ : M) : G) := by simp only [Subgroup.coe_mul]; group
      rw [this, p0, p1, p1, hψ.2, hψ.2, inv' n ⟨_, hn⟩ rfl, hs]
      linear_combination (-(ψ m * ψ n)) * ee

/-- The averages of signs on a set of `2^n` elements never square to `1/3`. -/
theorem no_third {n : ℕ} (hG : Nat.card G = 2 ^ n) {f : G → ℝ} (hf : Sgn f) : 3 * (avg f * avg f) ≠ 1 := by
  let _ := Fintype.ofFinite G
  have k : avg f = (∑ x, f x) / Nat.card G := rfl
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (∑ x, f x) = a := by
    choose g hg using fun x => show ∃ a : ℤ, f x = a by
      rcases hf x with h | h
      · exact ⟨1, by rw [h]; norm_num⟩
      · exact ⟨-1, by rw [h]; norm_num⟩
    exact ⟨∑ x, g x, by push_cast; exact Finset.sum_congr rfl fun x _ => hg x⟩
  intro h
  rw [k, ha, hG] at h
  have p : ((2:ℝ) ^ n) ≠ 0 := by positivity
  push_cast at h
  field_simp at h
  have h' : 3 * a ^ 2 = (2 ^ n) ^ 2 := by exact_mod_cast h
  have d : (3 : ℤ) ∣ (2 ^ n) ^ 2 := ⟨_, h'.symm⟩
  have := Int.prime_three.dvd_of_dvd_pow (Int.prime_three.dvd_of_dvd_pow d)
  norm_num at this
end

/-- What we know of a putative counterexample to "`ν` has a zero". -/
structure Bad {G : Type*} [Group G] [Finite G] (F : G → ℝ) : Prop where
  sF : Sgn F
  sg : ∀ x, F x * nu F x = |nu F x|
  nz : ∀ x, nu F x ≠ 0

namespace Bad
variable {G : Type*} [Group G] [Finite G] {F : G → ℝ} (E : Bad F)
include E

theorem one : F 1 = 1 := by have := E.sg 1; rw [nu_one E.sF] at this; simpa using this
theorem sym (x : G) : F x⁻¹ = F x := by
  have a := E.sg x; have b := E.sg x⁻¹
  rw [nu_inv] at b; exact mul_right_cancel₀ (E.nz x) (b.trans a.symm)

variable {M : Subgroup G} (hM : M.index = 2)
include hM

theorem nu_half {w : G} (hw : w ∉ M) (m : M) :
    nu F m = (nu (fun y : M => F y) m + avg (fun y : M => F (y * w) * F (m * y * w))) / 2 := by
  unfold nu; rw [avg_right hM hw]
  simp only [Subgroup.coe_mul, mul_assoc]

/-- No two-sided translate of `F` restricts to `±` a homomorphism on `M`, unless `F` does. -/
theorem noHom (hn : ¬ ∃ χ : M → ℝ, SHom χ ∧ ∀ m : M, F m = χ m) (p q : G) {χ : M → ℝ} (hχ : SHom χ)
    {e : ℝ} (he : e = 1 ∨ e = -1) (h : ∀ m : M, F (p * m * q) = e * χ m) : False := by
  have hχ' := SHom.cj hM p hχ
  set χ' : M → ℝ := fun m => χ (cj hM p m) with hd
  have h' : ∀ m : M, F (m * (p * q)) = e * χ' m := by
    intro m; rw [hd]; show _ = e * χ (cj hM p m); rw [← h, cj_val]; congr 1; group
  have ee : e * e = 1 := by rcases he with r | r <;> rw [r] <;> norm_num
  by_cases hw : p * q ∈ M
  · apply hn
    let w : M := ⟨p * q, hw⟩
    have a : ∀ m : M, F m = e * χ' w⁻¹ * χ' m := by
      intro m
      have := h' (m * w⁻¹)
      rw [show ((m * w⁻¹ : M) : G) * (p * q) = m by simp only [Subgroup.coe_mul, Subgroup.coe_inv, w]; group, hχ'.2] at this
      rw [this]; ring
    have b := a 1
    rw [hχ'.one, mul_one, Subgroup.coe_one, E.one] at b
    exact ⟨χ', hχ', fun m => by rw [a, ← b, one_mul]⟩
  · apply hn
    refine ⟨χ', hχ', fun m => ?_⟩
    have a := E.nu_half hM hw m
    have b : avg (fun y : M => F (y * (p * q)) * F (m * y * (p * q))) = χ' m := by
      have : ∀ y : M, F (y * (p * q)) * F (m * y * (p * q)) = χ' m := by
        intro y
        have h2 := h' (m * y)
        rw [Subgroup.coe_mul] at h2
        rw [h' y, h2, hχ'.2]
        linear_combination (χ' m * χ' y * χ' y) * ee + (χ' m) * hχ'.1.sq y
      calc _ = avg (fun _ : M => χ' m) := congrArg avg (funext this)
        _ = _ := avg_const _
    rw [b] at a
    have c := abs_le.1 (nu_abs_le (F := fun y : M => F y) (fun y => E.sF y) m)
    have d := E.sg m
    have n := abs_pos.2 (E.nz m)
    rcases E.sF m with r | r <;> rcases hχ'.1 m with r' | r' <;> rw [r] at d ⊢ <;> rw [r'] at a ⊢ <;> linarith

/-- The case in which `F` restricts to a homomorphism on a subgroup of index two. -/
theorem hom_case {n : ℕ} (cM : Nat.card M = 2 ^ n) (ht : tri F F F = 1/2) {ψ : M → ℝ} (hψ : SHom ψ)
    (h0 : ∀ m : M, F m = ψ m) : False := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ∉ M := by
    by_contra hcon; push Not at hcon
    rw [(Subgroup.eq_top_iff' M).2 hcon, Subgroup.index_top] at hM; norm_num at hM
  have t2 : τ * τ ∈ M := (Subgroup.mul_mem_iff_of_index_two hM).2 Iff.rfl
  let s : M := ⟨τ * τ, t2⟩
  let c := cj hM τ
  have hc : ∀ m : M, ((c m : M) : G) = τ⁻¹ * m * τ := cj_val hM τ
  let ψ' : M → ℝ := fun m => ψ (c m)
  have hψ' : SHom ψ' := SHom.cj hM τ hψ
  have cc : ∀ m, ψ' (c m) = ψ m := by
    intro m
    have : c (c m) = s⁻¹ * m * s := by
      apply Subtype.ext; simp only [hc, Subgroup.coe_mul, Subgroup.coe_inv, s]; group
    simp only [ψ', this, hψ.2, hψ.inv]
    linear_combination (ψ m) * hψ.1.sq s
  let f1 : M → ℝ := fun m => F (τ * m)
  let g1 : M → ℝ := fun m => F (m * τ)
  let h3 : M → ℝ := fun m => F (τ * m * τ)
  have sg1 : Sgn g1 := fun m => E.sF _
  have fc : ∀ m, f1 (c m) = g1 m := by intro m; simp only [f1, g1, hc]; congr 1; group
  have hc3 : ∀ m, h3 (c m) = ψ s * ψ' (c m) := by
    intro m
    rw [cc]; simp only [h3, hc]
    rw [show τ * (τ⁻¹ * (m : G) * τ) * τ = ((m * s : M) : G) by simp only [Subgroup.coe_mul, s]; group, h0, hψ.2, mul_comm]
  have hh3 : h3 = fun m => ψ s * ψ' m := by
    funext m; obtain ⟨k, rfl⟩ := c.surjective m; exact hc3 k
  have c1 : cor f1 ψ = cor g1 ψ' := by
    unfold cor; rw [← avg_equiv c.toEquiv (fun m => f1 m * ψ m)]
    congr 1; funext m; show f1 (c m) * ψ (c m) = _; rw [fc]
  have c2 : cor f1 ψ' = cor g1 ψ := by
    unfold cor; rw [← avg_equiv c.toEquiv (fun m => f1 m * ψ' m)]
    congr 1; funext m; show f1 (c m) * ψ' (c m) = _; rw [fc, cc]
  have T := tri_split hM hτ F F F
  have e0 : (fun m : M => F m) = ψ := funext h0
  have corψ : cor ψ ψ = 1 := by unfold cor; simp only [hψ.1.sq]; exact avg_const _
  have q1 : tri ψ ψ ψ = 1 := by rw [tri_hom1 hψ, corψ, one_mul]
  have q2 : tri ψ g1 g1 = cor g1 ψ * cor g1 ψ := tri_hom1 hψ
  have q3 : tri f1 ψ f1 = cor g1 ψ' * cor g1 ψ' := by rw [tri_hom2 hψ, c1]
  have q4 : tri f1 g1 h3 = ψ s * (cor g1 ψ * cor g1 ψ') := by
    have := tri_smul (1:ℝ) 1 (ψ s) f1 g1 ψ'
    simp only [one_mul] at this
    rw [hh3, this, tri_hom3 hψ', c2]
  rw [e0] at T
  change _ = (tri ψ ψ ψ + tri ψ g1 g1 + tri f1 ψ f1 + tri f1 g1 h3) / 4 at T
  rw [ht, q1, q2, q3, q4] at T
  -- if `F` is `±ψ` on `Mτ`, then `ψ' = ψ` and `ψ(τ²) = 1`
  have A : |cor g1 ψ| = 1 → False := by
    intro ha
    obtain ⟨e, he, hg⟩ := cor_eq_one sg1 hψ.1 ha
    have ee : e * e = 1 := by rcases he with r | r <;> rw [r] <;> norm_num
    have k : ∀ m, ψ' m * ψ s = ψ m := by
      intro m
      have a := E.sym (m * τ)
      have b := hg (c m⁻¹ * s⁻¹)
      simp only [g1, Subgroup.coe_mul, Subgroup.coe_inv, hc, s] at b
      rw [show τ⁻¹ * (m : G)⁻¹ * τ * (τ * τ)⁻¹ * τ = ((m : G) * τ)⁻¹ by group, a, hψ.2, hψ.inv] at b
      have b' := hg m
      simp only [g1] at b'
      rw [b'] at b
      have d : ψ (c m⁻¹) = ψ' m := by rw [map_inv, hψ.inv]
      rw [d] at b
      linear_combination e * (-b) + (ψ m - ψ' m * ψ s) * ee
    have s1 : ψ s = 1 := by have := k 1; rwa [hψ'.one, hψ.one, one_mul] at this
    have e' : ψ' = ψ := funext fun m => by have := k m; rwa [s1, mul_one] at this
    have q : cor g1 ψ * cor g1 ψ = 1 := by rw [← abs_mul_abs_self, ha]; norm_num
    rw [e', s1, q] at T; norm_num at T
  have B : |cor g1 ψ'| = 1 → ψ' = ψ := by
    intro ha
    obtain ⟨e, he, hg⟩ := cor_eq_one sg1 hψ'.1 ha
    have ee : e * e = 1 := by rcases he with r | r <;> rw [r] <;> norm_num
    funext m
    have a := E.nu_half hM hτ m
    have b : avg (fun y : M => F (y * τ) * F (m * y * τ)) = ψ' m := by
      have : ∀ y : M, F (y * τ) * F (m * y * τ) = ψ' m := by
        intro y
        have h1 := hg y
        have h2 := hg (m * y)
        simp only [g1, Subgroup.coe_mul] at h1 h2
        rw [h1, h2, hψ'.2]
        linear_combination (ψ' m * ψ' y * ψ' y) * ee + (ψ' m) * hψ'.1.sq y
      simp only [this]; exact avg_const _
    have b0 : nu (fun y : M => F y) m = ψ m := by
      rw [e0]; unfold nu
      have : ∀ y, ψ y * ψ (m * y) = ψ m := fun y => by rw [hψ.2]; linear_combination (ψ m) * hψ.1.sq y
      simp only [this]; exact avg_const _
    rw [b, b0] at a
    have := E.nz m
    rcases hψ.1 m with r | r <;> rcases hψ'.1 m with r' | r' <;> rw [r, r'] at a ⊢ <;>
      first | rfl | exact absurd (by rw [a]; norm_num) this
  by_cases hne : ψ = ψ'
  · rw [← hne] at T
    rcases hψ.1 s with r | r
    · rw [r] at T
      exact no_third cM (f := fun m => g1 m * ψ m)
        (fun m => by
          show g1 m * ψ m = 1 ∨ g1 m * ψ m = -1
          rcases sg1 m with a | a <;> rcases hψ.1 m with b | b <;> rw [a, b] <;> norm_num)
        (by change 3 * (cor g1 ψ * cor g1 ψ) = 1; linarith)
    · rw [r] at T
      apply A
      have : |cor g1 ψ| * |cor g1 ψ| = 1 := by rw [abs_mul_abs_self]; linarith
      nlinarith [abs_nonneg (cor g1 ψ)]
  · have t := two_homs sg1 hψ hψ' hne
    set x := |cor g1 ψ| with hx
    set y := |cor g1 ψ'| with hy
    have x0 : 0 ≤ x := abs_nonneg _
    have y0 : 0 ≤ y := abs_nonneg _
    have xx : cor g1 ψ * cor g1 ψ = x * x := (abs_mul_abs_self _).symm
    have yy : cor g1 ψ' * cor g1 ψ' = y * y := (abs_mul_abs_self _).symm
    have xy : ψ s * (cor g1 ψ * cor g1 ψ') ≤ x * y := by
      calc _ ≤ |ψ s * (cor g1 ψ * cor g1 ψ')| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_mul, hψ.1.abs, one_mul]
    rw [xx, yy] at T
    have z : x * y = 0 := by nlinarith [mul_nonneg x0 y0]
    rcases mul_eq_zero.1 z with r | r
    · rw [r] at T t xy
      exact hne (B (by nlinarith)).symm
    · rw [r] at T t xy
      exact A (by nlinarith)

end Bad

theorem exists_index_two {G : Type u} [Group G] [Finite G] {n : ℕ} (hG : Nat.card G = 2 ^ (n + 1)) (hn : 0 < n)
    {z : G} (zz : z * z = 1) (z1 : z ≠ 1) : ∃ M : Subgroup G, z ∈ M ∧ Nat.card M = 2 ^ n ∧ M.index = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have cz : Nat.card (Subgroup.zpowers z) = 2 ^ 1 := by
    rw [Nat.card_zpowers, pow_one]; exact orderOf_eq_prime (by rw [pow_two, zz]) z1
  obtain ⟨M, cM, zM⟩ := Sylow.exists_subgroup_card_pow_prime_le (G := G) 2 (m := n)
    (by rw [hG]; exact pow_dvd_pow 2 (Nat.le_succ n)) (Subgroup.zpowers z) cz hn
  refine ⟨M, zM (Subgroup.mem_zpowers z), cM, ?_⟩
  have := M.card_mul_index
  rw [cM, hG, pow_succ] at this
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

theorem half_of_not_near {G : Type u} [Group G] [Finite G] {F : G → ℝ} {z : G} (hF : Sgn F) (hn : ¬ Near F z)
    (ht : tri F F F = 1/2) {φ : G → ℝ} (hφ : SHom φ) (oφ : φ z = -1) : |cor F φ| ≤ 1/2 := by
  by_contra hc
  push Not at hc
  apply hn
  refine ⟨φ, hφ, oφ, ?_⟩
  have := (lemma1_tri hF hF hF hφ).1
  unfold Bd at this
  rw [ht, abs_mul_self] at this
  have a := le_abs_self (cor F φ * (cor F φ * cor F φ))
  rw [abs_mul, abs_mul_self] at a
  have : 0 ≤ (2 * |cor F φ| - 1) * (2 * (cor F φ * cor F φ) - 1) := by linarith
  have := nonneg_of_mul_nonneg_right this (by linarith)
  linarith

/-- **Theorem 5**, existence of a zero. -/
theorem zero_exists (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = 2 ^ n →
    ∀ z : G, z * z = 1 → (∀ x, z * x = x * z) → ∀ F : G → ℝ, Sgn F → Odd' z F → ¬ Near F z → tri F F F = 1/2 →
    ∃ g, nu F g = 0 := by
  induction n with
  | zero =>
    intro G _ _ hG z _ _ F hF oF _ _
    exfalso
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 (by simpa using hG)).1
    have k := oF 1
    rw [Subsingleton.elim (z * 1) 1] at k
    rcases hF 1 with l | l <;> rw [l] at k <;> norm_num at k
  | succ n ih =>
    intro G _ _ hG z zz zc F hF oF hn ht
    have z1 : z ≠ 1 := by
      rintro rfl
      have k := oF 1
      rw [one_mul] at k
      rcases hF 1 with l | l <;> rw [l] at k <;> norm_num at k
    -- `F` is the sign of `ν`
    have sgν : ∀ x, F x * nu F x = |nu F x| := by
      classical
      let χ : G → ℝ := fun x => if nu F x = 0 then F x else if 0 < nu F x then 1 else -1
      have sχ : Sgn χ := by intro x; simp only [χ]; split_ifs; exacts [hF x, Or.inl rfl, Or.inr rfl]
      have χν : ∀ x, χ x * nu F x = |nu F x| := by
        intro x; simp only [χ]; split_ifs with a b
        · rw [a]; simp
        · rw [abs_of_pos b, one_mul]
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 b) a)]; ring
      have oχ : Odd' z χ := by
        intro x; simp only [χ, nu_z oF, neg_eq_zero, oF x]
        split_ifs with a b c c <;> first | rfl | (exfalso; linarith) | norm_num
        exact a (le_antisymm (not_lt.1 c) (by linarith))
      have tχ : tri χ F F = avg fun x => |nu F x| := by
        unfold tri; congr 1; funext x; rw [← χν]; unfold nu; rw [← avg_mul]; congr 1; funext y; ring
      have le : avg (fun x => |nu F x|) ≤ 1/2 := by
        by_contra hc
        obtain ⟨φ, hφ, oφ, -, -, q, -⟩ := three_functions hG zz zc sχ hF hF oχ oF oF (by rw [tχ]; linarith)
        rw [abs_mul_self] at q
        exact hn ⟨φ, hφ, oφ, by linarith⟩
      rw [tri_eq_nu] at ht
      have m := avg_mono (F_nu_le hF)
      intro x
      have := avg_eq_zero (f := fun x => |nu F x| - F x * nu F x) (fun x => sub_nonneg.2 (F_nu_le hF x))
        (by rw [avg_sub, ht]; linarith) x
      linarith
    by_contra hz
    push Not at hz
    have E : Bad F := ⟨hF, sgν, hz⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · -- `G = {1, z}`: `F` is a homomorphism
      have two : ∀ x : G, x = 1 ∨ x = z := by
        obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : G)).1 (by simpa using hG)
        intro x
        by_cases hx : x = 1
        · exact Or.inl hx
        · exact Or.inr ((hy x hx).trans (hy z z1).symm)
      have fz : F z = -1 := by have := oF 1; rwa [mul_one, E.one] at this
      apply hn
      refine ⟨F, ⟨hF, ?_⟩, fz, ?_⟩
      · intro x y
        rcases two x with rfl | rfl <;> rcases two y with rfl | rfl <;> simp only [one_mul, mul_one, zz, fz, E.one] <;> norm_num
      · have : cor F F = 1 := by unfold cor; simp only [hF.sq]; exact avg_const _
        rw [this]; norm_num
    obtain ⟨M, hzM, cM, hM⟩ := exists_index_two hG hpos zz z1
    by_cases hhom : ∃ χ : M → ℝ, SHom χ ∧ ∀ m : M, F m = χ m
    · obtain ⟨χ, hχ, h⟩ := hhom
      exact E.hom_case hM cM ht hχ h
    obtain ⟨τ, hτ⟩ : ∃ τ, τ ∉ M := by
      by_contra hcon; push Not at hcon
      rw [(Subgroup.eq_top_iff' M).2 hcon, Subgroup.index_top] at hM; norm_num at hM
    have ps : ∀ p x, p * (z * x) = z * (p * x) := fun p x => by rw [← mul_assoc, ← zc p, mul_assoc]
    have half := fun {φ : G → ℝ} => half_of_not_near (φ := φ) hF hn ht
    -- each of the four tests is at most 1/2
    have le : ∀ p q : G, tri (fun m : M => F (p * m)) (fun m : M => F (m * q)) (fun m : M => F (p * m * q)) ≤ 1/2 := by
      intro p q
      by_contra hc
      push Not at hc
      have s1 : Sgn fun m : M => F (p * m) := fun m => hF _
      have s2 : Sgn fun m : M => F (m * q) := fun m => hF _
      have s3 : Sgn fun m : M => F (p * m * q) := fun m => hF _
      obtain ⟨ψ, hψ, oψ, r1, r2, r3, pos⟩ := three_functions (z := (⟨z, hzM⟩ : M)) cM (Subtype.ext zz) (fun x => Subtype.ext (zc x))
        s1 s2 s3 (fun x => by show F (p * (z * x)) = _; rw [ps, oF])
        (fun x => by show F (z * x * q) = _; rw [mul_assoc, oF])
        (fun x => by show F (p * (z * x) * q) = _; rw [ps, mul_assoc, oF]) hc
      set a := cor (fun m : M => F (p * m)) ψ
      set b := cor (fun m : M => F (m * q)) ψ
      set c := cor (fun m : M => F (p * m * q)) ψ
      have la : |a| ≤ 1 := cor_le_one s1 hψ.1
      have lb : |b| ≤ 1 := cor_le_one s2 hψ.1
      have lc : |c| ≤ 1 := cor_le_one s3 hψ.1
      rw [abs_mul] at r1 r2 r3
      have ga : 1/2 < |a| := by nlinarith [abs_nonneg a, abs_nonneg b]
      have gb : 1/2 < |b| := by nlinarith [abs_nonneg a, abs_nonneg b]
      have gc : 1/2 < |c| := by nlinarith [abs_nonneg a, abs_nonneg c]
      have la' : |a| < 1 := lt_of_le_of_ne la fun k => by
        obtain ⟨e, he, h⟩ := cor_eq_one s1 hψ.1 k
        exact E.noHom hM hhom p 1 hψ he (fun m => by rw [mul_one]; exact h m)
      have lb' : |b| < 1 := lt_of_le_of_ne lb fun k => by
        obtain ⟨e, he, h⟩ := cor_eq_one s2 hψ.1 k
        exact E.noHom hM hhom 1 q hψ he (fun m => by rw [one_mul]; exact h m)
      have lc' : |c| < 1 := lt_of_le_of_ne lc fun k => by
        obtain ⟨e, he, h⟩ := cor_eq_one s3 hψ.1 k
        exact E.noHom hM hhom p q hψ he h
      obtain ⟨e1, i1, k1⟩ := sgn_fix ga
      obtain ⟨e2, i2, k2⟩ := sgn_fix gb
      obtain ⟨e3, i3, k3⟩ := sgn_fix gc
      have prod : e1 * e2 * e3 = 1 := by
        have : 0 < e1 * e2 * e3 := by
          have q : 0 < (e1 * e2 * e3) * (a * (b * c)) := by
            have : (e1 * e2 * e3) * (a * (b * c)) = |a| * |b| * |c| := by rw [← k1, ← k2, ← k3]; ring
            rw [this]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
          exact (pos_iff_pos_of_mul_pos q).2 pos
        rcases i1 with r | r <;> rcases i2 with r' | r' <;> rcases i3 with r'' | r'' <;>
          rw [r, r', r''] at this ⊢ <;> first | (norm_num; done) | (norm_num at this; done)
      have abse : ∀ {e : ℝ}, (e = 1 ∨ e = -1) → |e| = 1 := by rintro e (r | r) <;> rw [r] <;> norm_num
      refine step_lt (f := fun x => e1 * F (p * x)) (g := fun x => e2 * F (x * q)) (h := fun x => e3 * F (p * x * q))
        hzM hM hτ (Sgn.smul (fun x => hF _) i1) (Sgn.smul (fun x => hF _) i2) (Sgn.smul (fun x => hF _) i3) ?_ hψ oψ
        ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [tri_smul e1 e2 e3 (fun x => F (p * x)) (fun x => F (x * q)) (fun x => F (p * x * q)), prod, one_mul, tri_shift, ht]
      · have := cor_smul e1 (fun m : M => F (p * m)) ψ; rw [this, k1]; exact ga
      · have := cor_smul e2 (fun m : M => F (m * q)) ψ; rw [this, k2]; exact gb
      · have := cor_smul e3 (fun m : M => F (p * m * q)) ψ; rw [this, k3]; exact gc
      · have := cor_smul e1 (fun m : M => F (p * m)) ψ; rw [this, k1]; exact la'
      · have := cor_smul e2 (fun m : M => F (m * q)) ψ; rw [this, k2]; exact lb'
      · have := cor_smul e3 (fun m : M => F (p * m * q)) ψ; rw [this, k3]; exact lc'
      · intro φ hφ oφ
        have l : ∀ p, cor (fun x => F (p * x)) φ = φ p * cor F φ := by
          intro p; unfold cor
          rw [← avg_equiv (Equiv.mulLeft p) (fun x => F x * φ x), ← avg_mul]
          congr 1; funext x
          simp only [Equiv.coe_mulLeft, hφ.2]
          linear_combination (-(F (p * x) * φ x)) * hφ.1.sq p
        have r : ∀ (k : G → ℝ) q, cor (fun x => k (x * q)) φ = φ q * cor k φ := by
          intro k q; unfold cor
          rw [← avg_equiv (Equiv.mulRight q) (fun x => k x * φ x), ← avg_mul]
          congr 1; funext x
          simp only [Equiv.coe_mulRight, hφ.2]
          linear_combination (-(k (x * q) * φ x)) * hφ.1.sq q
        have hh := half hφ oφ
        refine ⟨?_, ?_, ?_⟩
        · rw [cor_smul, l, abs_mul, abs_mul, abse i1, hφ.1.abs, one_mul, one_mul]; exact hh
        · rw [cor_smul, r F, abs_mul, abs_mul, abse i2, hφ.1.abs, one_mul, one_mul]; exact hh
        · have := r (fun x => F (p * x)) q
          simp only [← mul_assoc] at this
          rw [cor_smul, this, l, abs_mul, abs_mul, abs_mul, abse i3, hφ.1.abs, hφ.1.abs, one_mul, one_mul, one_mul]; exact hh
    have T := tri_split hM hτ F F F
    have l1 := le 1 1
    have l2 := le 1 τ
    have l3 := le τ 1
    have l4 := le τ τ
    simp only [one_mul, mul_one] at l1 l2 l3 l4
    rw [ht] at T
    have t1 : tri (fun m : M => F m) (fun m : M => F m) (fun m : M => F m) = 1/2 := by linarith
    have t2' : tri (fun m : M => F m) (fun m : M => F (m * τ)) (fun m : M => F (m * τ)) = 1/2 := by linarith
    have t3 : tri (fun m : M => F (τ * m)) (fun m : M => F m) (fun m : M => F (τ * m)) = 1/2 := by linarith
    have t4 : tri (fun m : M => F (τ * m)) (fun m : M => F (m * τ)) (fun m : M => F (τ * m * τ)) = 1/2 := by linarith
    have sf0 : Sgn fun m : M => F m := fun m => hF _
    by_cases hn0 : Near (fun m : M => F m) (⟨z, hzM⟩ : M)
    swap
    · obtain ⟨g, hg⟩ := ih M cM ⟨z, hzM⟩ (Subtype.ext zz) (fun x => Subtype.ext (zc x)) _ sf0 (fun x => oF x) hn0 t1
      obtain ⟨N, r, m, W⟩ := theorem6 (z := (⟨z, hzM⟩ : M)) sf0 (fun x => oF x) (fun x => Subtype.ext (zc x)) hg t1
      exact W.asym (E.sym _)
    obtain ⟨ψ, hψ, oψ, ha⟩ := hn0
    have t2 : τ * τ ∈ M := (Subgroup.mul_mem_iff_of_index_two hM).2 Iff.rfl
    let s : M := ⟨τ * τ, t2⟩
    let c := cj hM τ
    have hc : ∀ m : M, ((c m : M) : G) = τ⁻¹ * m * τ := cj_val hM τ
    let f1 : M → ℝ := fun m => F (τ * m)
    let g1 : M → ℝ := fun m => F (m * τ)
    let h3 : M → ℝ := fun m => F (τ * m * τ)
    have sf1 : Sgn f1 := fun m => hF _
    have sg1 : Sgn g1 := fun m => hF _
    have sh3 : Sgn h3 := fun m => hF _
    set a := cor (fun m : M => F m) ψ with hadef
    have big : ∀ x : ℝ, 1 ≤ 2 * (x * x) → 7/10 < |x| := by
      intro x hx; rw [← abs_mul_abs_self] at hx; nlinarith [abs_nonneg x]
    have a1 := cor_le_one sf0 hψ.1
    rw [← hadef] at a1
    have apos : 0 < a := by
      by_contra hneg
      have := (lemma1_tri sf0 sf0 sf0 hψ).1
      unfold Bd at this
      rw [t1, ← hadef, abs_of_nonpos (not_lt.1 hneg), abs_mul_self] at this
      have b := big a ha
      rw [abs_of_nonpos (not_lt.1 hneg)] at b a1
      nlinarith
    have abig := big a ha
    rw [abs_of_pos apos] at abig a1
    have sq : ∀ {k : M → ℝ}, Sgn k → tri (fun m : M => F m) k k = 1/2 → 1 ≤ 2 * (cor k ψ * cor k ψ) := by
      intro k hk h
      have := (lemma1_tri sf0 hk hk hψ).1
      unfold Bd at this
      rw [h, ← hadef, abs_of_pos apos, abs_mul_self] at this
      have : 0 ≤ (2 * a - 1) * (2 * (cor k ψ * cor k ψ) - 1) := by linarith
      have := nonneg_of_mul_nonneg_right this (by linarith); linarith
    have hb := sq sg1 t2'
    have hb' : 1 ≤ 2 * (cor f1 ψ * cor f1 ψ) := by
      have := (lemma1_tri sf1 sf0 sf1 hψ).2.1
      unfold Bd at this
      rw [show tri f1 (fun m : M => F m) f1 = 1/2 from t3, ← hadef, abs_of_pos apos, abs_mul_self] at this
      have : 0 ≤ (2 * a - 1) * (2 * (cor f1 ψ * cor f1 ψ) - 1) := by linarith
      have := nonneg_of_mul_nonneg_right this (by linarith); linarith
    have fc : ∀ m, f1 (c m) = g1 m := by intro m; simp only [f1, g1, hc]; congr 1; group
    have c1 : cor f1 ψ = cor g1 (fun m => ψ (c m)) := by
      unfold cor; rw [← avg_equiv c.toEquiv (fun m => f1 m * ψ m)]
      congr 1; funext m; show f1 (c m) * ψ (c m) = _; rw [fc]
    have inv : ∀ m, ψ (c m) = ψ m := by
      by_contra hcon
      have hne : ψ ≠ fun m => ψ (c m) := fun h => hcon fun m => (congrFun h m).symm
      have := two_homs sg1 hψ (SHom.cj hM τ hψ) hne
      rw [c1] at hb'
      have b1 := big _ hb
      have b2 := big _ hb'
      have : |cor g1 ψ| + |cor g1 (fun m => ψ (c m))| ≤ 1 := this
      linarith
    have c1' : cor f1 ψ = cor g1 ψ := by rw [c1]; congr 1; funext m; exact inv m
    set b := cor g1 ψ with hbdef
    have b1 := cor_le_one sg1 hψ.1
    rw [← hbdef] at b1
    have bbig := big b hb
    rcases hψ.1 s with hs | hs
    · -- extension of `ψ`
      obtain ⟨e, he, hk⟩ := sgn_fix (show 1/2 < |b| by linarith)
      obtain ⟨φ, hφ, p0, p1⟩ := extend hM hτ t2 hψ inv hs he
      apply hn
      refine ⟨φ, hφ, by rw [show z = ((⟨z, hzM⟩ : M) : G) from rfl, p0, oψ], ?_⟩
      have cf : cor F φ = (a + |b|) / 2 := by
        rw [← hk, hadef, hbdef]
        unfold cor; rw [avg_right hM hτ, ← avg_mul]; simp only [p0, p1, g1]
        congr 3; funext m; ring
      rw [cf]
      have bb : 1 ≤ 2 * (|b| * |b|) := by rw [abs_mul_abs_self]; exact hb
      have ab : 1 ≤ 2 * (a * |b|) := by
        by_contra hc'
        have h1 : 0 ≤ a * |b| := by positivity
        have h2 : 1 ≤ (2 * (a * a)) * (2 * (|b| * |b|)) := one_le_mul_of_one_le_of_one_le ha bb
        nlinarith
      nlinarith
    · -- the test `11` is too small
      have hc3 : cor h3 ψ = -a := by
        have : cor h3 ψ = ψ s * a := by
          rw [hadef]; unfold cor
          rw [← avg_equiv c.toEquiv (fun m => h3 m * ψ m), ← avg_equiv (Equiv.mulRight s) (fun m : M => F m * ψ m), ← avg_mul]
          congr 1; funext m
          show h3 (c m) * ψ (c m) = ψ s * (F ((m * s : M) : G) * ψ (m * s))
          rw [inv, hψ.2]; simp only [h3, hc]
          rw [show τ * (τ⁻¹ * (m : G) * τ) * τ = ((m * s : M) : G) by simp only [Subgroup.coe_mul, s]; group]
          linear_combination (-(F ((m * s : M) : G) * ψ m)) * hψ.1.sq s
        rw [this, hs]; ring
      have := (lemma1_tri sf1 sg1 sh3 hψ).2.2
      unfold Bd at this
      rw [show tri f1 g1 h3 = 1/2 from t4, hc3, c1', ← hbdef, abs_neg, abs_of_pos apos, abs_mul_self] at this
      have bb : 1/2 ≤ b * b := by linarith
      nlinarith

/-- **Theorems 5 and 6 together.** -/
theorem extremal {G : Type u} [Group G] [Finite G] {n : ℕ} (hG : Nat.card G = 2 ^ n) {z : G} (zz : z * z = 1)
    (zc : ∀ x, z * x = x * z) {F : G → ℝ} (hF : Sgn F) (oF : Odd' z F) (hn : ¬ Near F z) :
    tri F F F ≤ 1/2 ∧ (tri F F F = 1/2 → ∃ (N : Subgroup G) (r : G) (M : ℕ), Window F z N r M) := by
  constructor
  · by_contra hc
    obtain ⟨φ, hφ, oφ, q, -⟩ := three_functions hG zz zc hF hF hF oF oF oF (not_le.1 hc)
    rw [abs_mul_self] at q
    exact hn ⟨φ, hφ, oφ, by linarith⟩
  · intro ht
    obtain ⟨g, hg⟩ := zero_exists n G hG z zz zc F hF oF hn ht
    exact theorem6 hF oF zc hg ht

end DQ
