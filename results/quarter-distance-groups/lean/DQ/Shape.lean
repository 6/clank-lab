import DQ.Cover

/-! Section 4, first half: which pairs pass, read off from the window. -/
namespace DQ
universe u

/-- The half-open window of length `2m`. -/
def W (m k : ℤ) : Prop := -m < k ∧ k ≤ m

/-- Passing pairs, cyclic part. -/
structure PassC {G : Type*} [Group G] (P : G → G → Prop) (S : Subgroup G) (a : G) (m : ℤ) : Prop where
  nor : S.Normal
  m1 : 1 ≤ m
  am : a ^ (2 * m) ∈ S
  pc : ∀ i j, W m i → W m j → ∀ s ∈ S, ∀ s' ∈ S, (P (a ^ i * s) (a ^ j * s') ↔ W m (i + j))

/-- Passing pairs, dihedral part. -/
structure PassD {G : Type*} [Group G] (P : G → G → Prop) (S : Subgroup G) (a b : G) (m : ℤ) : Prop where
  bb : b * b ∈ S
  ba : b * a * b⁻¹ * a ∈ S
  p10 : ∀ i j, W m i → W m j → ∀ s ∈ S, ∀ s' ∈ S, (P (b * (a ^ i * s)) (a ^ j * s') ↔ W m (i + j))
  p01 : ∀ i j, W m i → W m j → ∀ s ∈ S, ∀ s' ∈ S, (P (a ^ i * s) (b * (a ^ j * s')) ↔ W m (j - i))
  p11 : ∀ i j, W m i → W m j → ∀ s ∈ S, ∀ s' ∈ S, (P (b * (a ^ i * s)) (b * (a ^ j * s')) ↔ W m (j - i))
  cov : ∀ x, ∃ k : ℤ, ∃ s ∈ S, x = a ^ k * s ∨ x = b * (a ^ k * s)

theorem shape {G : Type u} [Group G] [Finite G] {P : G → G → Prop} (h : Windowed P) :
    ∃ (S : Subgroup G) (a : G) (m : ℤ), PassC P S a m ∧
      ((∀ x, ∃ k : ℤ, ∃ s ∈ S, x = a ^ k * s) ∨ ∃ b, PassD P S a b m) := by
  obtain ⟨Γ, _, _, p, z, F, N, r, M, C, sF, oF, w, e⟩ := h
  haveI := w.nor
  have M1 : (1:ℤ) ≤ M := by exact_mod_cast w.M1
  have FR : ∀ y, ∀ n ∈ N, F (y * n) = F y := by
    intro y n hn
    have : y * n = (y * n * y⁻¹) * y := by group
    rw [this, w.FN _ (w.nor.conj_mem n hn y)]
  have win : ∀ k, W M k → F (r ^ k) = 1 := by
    intro k ⟨h1, h2⟩; rw [w.win k (by linarith) (by linarith), if_pos ⟨h1, h2⟩]
  have win' : ∀ k, -(2*(M:ℤ)) ≤ k → k ≤ 2*M → (F (r ^ k) = 1 ↔ W M k) := by
    intro k h1 h2; rw [w.win k (by linarith) (by linarith)]
    by_cases h : -(M:ℤ) < k ∧ k ≤ M
    · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [if_neg h]; exact ⟨fun q => by norm_num at q, fun q => absurd q h⟩
  have pull : ∀ (j : ℤ), ∀ n ∈ N, ∀ n' ∈ N, ∃ q ∈ N, n * (r ^ j * n') = r ^ j * q := by
    intro j n hn n' hn'
    exact ⟨(r ^ j)⁻¹ * n * r ^ j * n', N.mul_mem (by simpa using w.nor.conj_mem n hn (r ^ j)⁻¹) hn', by group⟩
  refine ⟨N.map p, p r, M, ⟨Subgroup.Normal.map w.nor p C.surj, M1, ?_, ?_⟩, ?_⟩
  · refine ⟨_, w.rz, ?_⟩
    rw [C.pzx, map_pow, ← zpow_natCast]; push_cast; rfl
  · rintro i j hi hj _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩
    rw [← map_zpow, ← map_zpow, ← map_mul, ← map_mul, e, FR _ _ hn, FR _ _ hn', win i hi, win j hj]
    obtain ⟨q, hq, e1⟩ := pull j n hn n' hn'
    rw [mul_assoc (r ^ i), e1, ← mul_assoc, ← zpow_add, FR _ _ hq, one_mul, one_mul]
    exact win' _ (by linarith [hi.1, hj.1]) (by linarith [hi.2, hj.2])
  rcases w.type with t | ⟨ρ, Fρ, ρρ, ρr, -, cov⟩
  · left
    intro x; obtain ⟨y, rfl⟩ := C.surj x
    obtain ⟨k, n, hn, rfl⟩ := t y
    exact ⟨k, p n, ⟨n, hn, rfl⟩, by rw [map_mul, map_zpow]⟩
  · right
    have sw : ∀ k : ℤ, ∃ q ∈ N, r ^ k * ρ = ρ * (r ^ (-k) * q) := by
      intro k
      refine ⟨(ρ * r ^ (-k))⁻¹ * (r ^ k * ρ), ?_, by group⟩
      have h1 : (ρ : Γ ⧸ N) * r * (ρ : Γ ⧸ N)⁻¹ = (r : Γ ⧸ N)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one]; exact (QuotientGroup.eq_one_iff _).2 ρr
      rw [← QuotientGroup.eq]
      show (ρ : Γ ⧸ N) * (r : Γ ⧸ N) ^ (-k) = (r : Γ ⧸ N) ^ k * ρ
      have h2 := conj_zpow (a := (ρ : Γ ⧸ N)) (b := (r : Γ ⧸ N)) (i := -k)
      rw [h1, inv_zpow, zpow_neg, inv_inv] at h2
      rw [h2, zpow_neg, inv_mul_cancel_right]
    have mid : ∀ i j : ℤ, ∀ n ∈ N, ∀ n' ∈ N, F (r ^ i * n * (ρ * (r ^ j * n'))) = F (r ^ (j - i)) := by
      intro i j n hn n' hn'
      have hm : ρ⁻¹ * n * ρ ∈ N := by simpa using w.nor.conj_mem n hn ρ⁻¹
      obtain ⟨q, hq, e1⟩ := sw i
      obtain ⟨q', hq', e2⟩ := pull j _ (N.mul_mem hq hm) n' hn'
      have : r ^ i * n * (ρ * (r ^ j * n')) = ρ * (r ^ (j - i) * q') := by
        calc r ^ i * n * (ρ * (r ^ j * n')) = (r ^ i * ρ) * (ρ⁻¹ * n * ρ) * (r ^ j * n') := by group
          _ = ρ * r ^ (-i) * ((q * (ρ⁻¹ * n * ρ)) * (r ^ j * n')) := by rw [e1]; group
          _ = _ := by rw [e2, sub_eq_neg_add, zpow_add]; group
      rw [this, Fρ, FR _ _ hq']
    refine ⟨p ρ, ⟨ρ * ρ, ρρ, map_mul _ _ _⟩, ⟨_, ρr, by simp only [map_mul, map_inv]⟩, ?_, ?_, ?_, ?_⟩
    · rintro i j hi hj _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩
      rw [← map_zpow, ← map_zpow, ← map_mul, ← map_mul, ← map_mul, e, Fρ, FR _ _ hn, FR _ _ hn', win i hi, win j hj]
      obtain ⟨q, hq, e1⟩ := pull j n hn n' hn'
      rw [mul_assoc ρ, Fρ, mul_assoc (r ^ i), e1, ← mul_assoc, ← zpow_add, FR _ _ hq, one_mul, one_mul]
      exact win' _ (by linarith [hi.1, hj.1]) (by linarith [hi.2, hj.2])
    · rintro i j hi hj _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩
      rw [← map_zpow, ← map_zpow, ← map_mul, ← map_mul, ← map_mul, e, Fρ, mid _ _ _ hn _ hn', FR _ _ hn, FR _ _ hn',
        win i hi, win j hj, one_mul, one_mul]
      exact win' _ (by linarith [hi.2, hj.1]) (by linarith [hi.1, hj.2])
    · rintro i j hi hj _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩
      rw [← map_zpow, ← map_zpow, ← map_mul, ← map_mul, ← map_mul, ← map_mul, e, mul_assoc ρ (r ^ i * n), Fρ, Fρ, Fρ,
        mid _ _ _ hn _ hn', FR _ _ hn, FR _ _ hn', win i hi, win j hj, one_mul, one_mul]
      exact win' _ (by linarith [hi.2, hj.1]) (by linarith [hi.1, hj.2])
    · intro x; obtain ⟨y, rfl⟩ := C.surj x
      obtain ⟨k, n, hn, h⟩ := cov y
      refine ⟨k, p n, ⟨n, hn, rfl⟩, ?_⟩
      rcases h with rfl | rfl
      · left; rw [map_mul, map_zpow]
      · right; rw [map_mul, map_mul, map_zpow, mul_assoc]

end DQ
