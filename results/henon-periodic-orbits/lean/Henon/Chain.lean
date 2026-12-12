import Henon.Eigen
import Henon.Block
import Henon.Saddle

/-!
# The chain lemma (the paper, Lemma 8) and the rate
-/

namespace Henon

open Matrix Polynomial

/-- The chain `n₀ = 0`, `n_{k+1} = n_k + ℓ(n_k)`. -/
def chainSeq (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => chainSeq L k + L (chainSeq L k)

theorem uref_ne_zero {a b : ℝ} (hb : b ≠ 0) (m : ℕ) (x : ℤ → ℝ) (n : ℤ) :
    uref a b m x n ≠ 0 := by
  intro h
  have he : e ≠ 0 := fun h' => by
    have := congrFun h' 0
    simp [e] at this
  have : (Pi a b x (n - (m : ℤ)) m).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨e, he, h⟩
  rw [det_Pi] at this
  exact pow_ne_zero _ (neg_ne_zero.mpr hb) this

theorem uref_shift {a b : ℝ} {m p : ℕ} {x : ℤ → ℝ} (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n)
    (n : ℤ) (q : ℕ) : uref a b m x (n + ((p * q : ℕ) : ℤ)) = uref a b m x n := by
  simp only [uref]
  rw [show n + ((p * q : ℕ) : ℤ) - (m : ℤ) = (n - m) + ((p * q : ℕ) : ℤ) by ring,
    Pi_shift_mul hper]

theorem chain_steps {a b g σ : ℝ} {m : ℕ} {x : ℤ → ℝ} (hg : 1 < g) (L : ℕ → ℕ)
    (hL1 : ∀ n, 1 ≤ L n)
    (hmap : ∀ n : ℕ, ∀ v ∈ Cone σ (uref a b m x ((n : ℤ) + (m : ℤ))),
      g * nrm v ≤ nrm (Pi a b x ((n : ℤ) + (m : ℤ)) (L n) *ᵥ v) ∧
      Pi a b x ((n : ℤ) + (m : ℤ)) (L n) *ᵥ v ∈
        Cone σ (uref a b m x ((n : ℤ) + (m : ℤ) + (L n : ℤ))))
    (i k : ℕ) :
    ∃ D : ℕ, chainSeq L (i + k) = chainSeq L i + D ∧ k ≤ D ∧
      (∀ ℓmax : ℕ, (∀ n, L n ≤ ℓmax) → D ≤ k * ℓmax) ∧
      ∀ v ∈ Cone σ (uref a b m x ((chainSeq L i : ℤ) + (m : ℤ))),
        g ^ k * nrm v ≤ nrm (Pi a b x ((chainSeq L i : ℤ) + (m : ℤ)) D *ᵥ v) ∧
        Pi a b x ((chainSeq L i : ℤ) + (m : ℤ)) D *ᵥ v ∈
          Cone σ (uref a b m x ((chainSeq L i : ℤ) + (m : ℤ) + (D : ℤ))) := by
  induction k with
  | zero =>
    refine ⟨0, by simp, le_refl _, fun _ _ => by simp, fun v hv => ?_⟩
    have h1 : Pi a b x ((chainSeq L i : ℤ) + (m : ℤ)) 0 = 1 := rfl
    rw [h1, one_mulVec, Nat.cast_zero, add_zero, pow_zero, one_mul]
    exact ⟨le_refl _, hv⟩
  | succ k ih =>
    obtain ⟨D, hD, hkD, hDmax, hDmap⟩ := ih
    refine ⟨D + L (chainSeq L (i + k)), ?_, ?_, ?_, ?_⟩
    · show chainSeq L (i + k) + L (chainSeq L (i + k)) = _
      omega
    · have := hL1 (chainSeq L (i + k)); omega
    · intro ℓmax hl
      calc D + L (chainSeq L (i + k)) ≤ k * ℓmax + ℓmax :=
            Nat.add_le_add (hDmax ℓmax hl) (hl _)
        _ = (k + 1) * ℓmax := by ring
    · intro v hv
      obtain ⟨h1, h2⟩ := hDmap v hv
      have hs : ((chainSeq L i : ℤ) + (m : ℤ) + (D : ℤ)) = (chainSeq L (i + k) : ℤ) + (m : ℤ) := by
        rw [hD]; push_cast; ring
      rw [hs] at h2
      obtain ⟨h3, h4⟩ := hmap (chainSeq L (i + k)) _ h2
      have hP : Pi a b x ((chainSeq L i : ℤ) + (m : ℤ)) (D + L (chainSeq L (i + k))) *ᵥ v =
          Pi a b x ((chainSeq L (i + k) : ℤ) + (m : ℤ)) (L (chainSeq L (i + k))) *ᵥ
            (Pi a b x ((chainSeq L i : ℤ) + (m : ℤ)) D *ᵥ v) := by
        rw [Pi_add, hs, mulVec_mulVec]
      have hc : ((chainSeq L i : ℤ) + (m : ℤ) + ((D + L (chainSeq L (i + k)) : ℕ) : ℤ)) =
          (chainSeq L (i + k) : ℤ) + (m : ℤ) + (L (chainSeq L (i + k)) : ℤ) := by
        rw [hD]; push_cast; ring
      rw [hP, hc]
      refine ⟨?_, h4⟩
      calc g ^ (k + 1) * nrm v = g * (g ^ k * nrm v) := by ring
        _ ≤ g * nrm (Pi a b x ((chainSeq L i : ℤ) + (m : ℤ)) D *ᵥ v) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ _ := h3

theorem chain_core {a b g σ : ℝ} {m p : ℕ} {x : ℤ → ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hg : 1 < g)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 ≤ p) (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n)
    (L : ℕ → ℕ) (hL1 : ∀ n, 1 ≤ L n)
    (hmap : ∀ n : ℕ, ∀ v ∈ Cone σ (uref a b m x ((n : ℤ) + (m : ℤ))),
      g * nrm v ≤ nrm (Pi a b x ((n : ℤ) + (m : ℤ)) (L n) *ᵥ v) ∧
      Pi a b x ((n : ℤ) + (m : ℤ)) (L n) *ᵥ v ∈
        Cone σ (uref a b m x ((n : ℤ) + (m : ℤ) + (L n : ℤ)))) :
    ∃ l₁ l₂ : ℝ, (Pi a b x 0 p).charpoly = (X - C l₁) * (X - C l₂) ∧ 1 < |l₁| ∧ |l₂| < 1 ∧
      ∀ ℓmax : ℕ, (∀ n, L n ≤ ℓmax) → g ^ p ≤ |l₁| ^ ℓmax := by
  obtain ⟨i, j, hij, hmod⟩ : ∃ i j : ℕ, i < j ∧ chainSeq L i % p = chainSeq L j % p := by
    have hcard : Fintype.card (Fin p) < Fintype.card (Fin (p + 1)) := by simp
    obtain ⟨u, v, huv, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (p + 1) => (⟨chainSeq L k % p, Nat.mod_lt _ (by omega)⟩ : Fin p)) hcard
    have hf' : chainSeq L u % p = chainSeq L v % p := congrArg Fin.val hf
    have huv' : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne huv' with h | h
    · exact ⟨u, v, h, hf'⟩
    · exact ⟨v, u, h, hf'.symm⟩
  obtain ⟨D, hD, hkD, hDmax, hDmap⟩ := chain_steps hg L hL1 hmap i (j - i)
  rw [Nat.add_sub_cancel' hij.le] at hD
  have hDmod : D % p = 0 := by
    have := Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
    rwa [hD, Nat.add_sub_cancel_left] at this
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hDmod
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  subst hq
  have hu := uref_ne_zero (a := a) hb0.ne' m x ((chainSeq L i : ℤ) + (m : ℤ))
  rw [uref_shift hper] at hDmap
  have hT : ∀ w ∈ Cone σ (uref a b m x ((chainSeq L i : ℤ) + (m : ℤ))),
      (Pi a b x ((chainSeq L i : ℤ) + (m : ℤ)) p) ^ q *ᵥ w ∈
        Cone σ (uref a b m x ((chainSeq L i : ℤ) + (m : ℤ))) := by
    intro w hw; rw [← Pi_mul_period hper]; exact (hDmap w hw).2
  obtain ⟨w, hw, Λ, hΛ⟩ := cone_eigen _ hσ0 hσ1 hu hT
  have hw0 : w ≠ 0 := hw.1
  have hgrow := (hDmap w hw).1
  rw [Pi_mul_period hper, hΛ, nrm_smul] at hgrow
  have hgk : g ^ (j - i) ≤ |Λ| := le_of_mul_le_mul_right hgrow (nrm_pos hw0)
  have hgk1 : 1 < g ^ (j - i) := one_lt_pow₀ hg (by omega)
  have hΛ1 : 1 < |Λ| := lt_of_lt_of_le hgk1 hgk
  have hdetM : |(Pi a b x ((chainSeq L i : ℤ) + (m : ℤ)) p).det| < 1 := by
    rw [det_Pi, abs_pow, abs_neg, abs_of_pos hb0]; exact pow_lt_one₀ hb0.le hb1 (by omega)
  obtain ⟨l₁, l₂, hc, hl1, hl2⟩ := pow_eig _ hdetM hq1 hw0 hΛ1 hΛ
  refine ⟨l₁, l₂, ?_, ?_, hl2, ?_⟩
  · rw [← hc]
    exact charpoly_eq_of_trace_det (trace_Pi_shift hb0.ne' hper _).symm (by rw [det_Pi, det_Pi])
  · by_contra h
    have h' : |l₁| ≤ 1 := le_of_not_gt h
    have : |l₁| ^ q ≤ 1 := pow_le_one₀ (abs_nonneg _) h'
    rw [← abs_pow, hl1] at this; linarith
  · intro ℓmax hl
    have hDle := hDmax ℓmax hl
    have h1 : (g ^ p) ^ q ≤ (|l₁| ^ ℓmax) ^ q := by
      calc (g ^ p) ^ q = g ^ (p * q) := (pow_mul g p q).symm
        _ ≤ g ^ ((j - i) * ℓmax) := pow_le_pow_right₀ hg.le hDle
        _ = (g ^ (j - i)) ^ ℓmax := pow_mul g _ _
        _ ≤ |Λ| ^ ℓmax := pow_le_pow_left₀ (by positivity) hgk ℓmax
        _ = (|l₁| ^ q) ^ ℓmax := by rw [← hl1, abs_pow]
        _ = (|l₁| ^ ℓmax) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp h1

theorem periodic_shift {x : ℤ → ℝ} {p : ℕ} (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (y z : ℤ) :
    x (y + p * z) = x y := by
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih => rw [show y + (p : ℤ) * (z + 1) = (y + p * z) + p by ring, hper, ih]
  | pred z ih =>
    have := hper (y + p * (-(z : ℤ) - 1))
    rw [show y + (p : ℤ) * (-(z : ℤ) - 1) + p = y + p * (-z) by ring, ih] at this
    exact this.symm

theorem periodic_bounded {x : ℤ → ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) : IsBounded x := by
  refine ⟨∑ r ∈ Finset.range p, |x r|, fun n => ?_⟩
  have hpz : (0 : ℤ) < p := by omega
  have hnn := Int.emod_nonneg n hpz.ne'
  have h1 : x n = x ((n % p).toNat) := by
    rw [Int.toNat_of_nonneg hnn]
    conv_lhs => rw [← Int.emod_add_mul_ediv n p]
    exact periodic_shift hper _ _
  have h2 : (n % p).toNat < p := by
    have := Int.emod_lt_of_pos n hpz
    omega
  rw [h1]
  exact Finset.single_le_sum (f := fun r : ℕ => |x r|) (fun r _ => abs_nonneg _)
    (Finset.mem_range.mpr h2)

theorem exists_root {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) :
    ∃ R : ℝ, 0 < R ∧ a * R ^ 2 = 1 + (1 + b) * R := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = (1 + b) ^ 2 + 4 * a :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  refine ⟨((1 + b) + s) / (2 * a), by positivity, ?_⟩
  have ha' : a ≠ 0 := ha.ne'
  have hR : 2 * a * (((1 + b) + s) / (2 * a)) = (1 + b) + s := by field_simp
  generalize ((1 + b) + s) / (2 * a) = R at hR ⊢
  have key : 4 * a * (a * R ^ 2 - (1 + (1 + b) * R)) = 0 := by
    linear_combination (2 * a * R + ((1 + b) + s) - 2 * (1 + b)) * hR + hs
  have h4 : (4 * a) ≠ 0 := by positivity
  have := (mul_eq_zero.mp key).resolve_left h4
  linarith

/-- From the certificate: a length `L n ≥ 1` with `z_n ∈ B (L n)` for every `n ≥ 0`, and the block lemma
at each `z_n`. -/
theorem chain_setup {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {E C : Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E C B) {x : ℤ → ℝ} (hx : IsOrbit a b x) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (hC : ∀ n : ℤ, pt x n ∉ C) :
    ∃ L : ℕ → ℕ, (∀ n, 1 ≤ L n) ∧ (∀ n : ℕ, pt x n ∈ B (L n)) ∧
      ∀ n : ℕ, ∀ v ∈ Cone σ (uref a b m x ((n : ℤ) + (m : ℤ))),
        g * nrm v ≤ nrm (Pi a b x ((n : ℤ) + (m : ℤ)) (L n) *ᵥ v) ∧
        Pi a b x ((n : ℤ) + (m : ℤ)) (L n) *ᵥ v ∈
          Cone σ (uref a b m x ((n : ℤ) + (m : ℤ) + (L n : ℤ))) := by
  have hbd := periodic_bounded hp hper
  obtain ⟨R, hR, hroot⟩ := exists_root ha hb0
  have hxR := orbit_bound' ha hb0 hR hroot hx hbd
  have hc1 : 0 < a * R - (1 + b) := by
    by_contra h
    have h' : a * R - (1 + b) ≤ 0 := le_of_not_gt h
    nlinarith [mul_le_mul_of_nonneg_left h' hR.le]
  have hRρ : R ≤ ρ := by
    by_contra h
    have h' : ρ < R := lt_of_not_ge h
    nlinarith [cert.root, mul_pos (sub_pos.mpr h') (add_pos hc1 (mul_pos ha cert.rho_pos))]
  have hex : ∀ n : ℕ, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ pt x n ∈ B ℓ := by
    intro n
    rcases cert.cover (pt x n) ((hxR _).trans hRρ) ((hxR _).trans hRρ) with h | h | h
    · exact absurd h (cert.empty x hx hbd n)
    · exact absurd h (hC n)
    · exact h
  choose L hL1 hLB using hex
  exact ⟨L, hL1, hLB, fun n v hv =>
    block_lemma' hb0 hb1 hg hσ0 hσ1 (cert.block (L n) (hL1 n) x hx hbd n (hLB n)) hv⟩

theorem chain_rate' {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {E C : Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E C B) {ℓmax : ℕ} (hℓ : ∀ ℓ : ℕ, (B ℓ).Nonempty → ℓ ≤ ℓmax)
    {x : ℤ → ℝ} (hx : IsOrbit a b x) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (hC : ∀ n : ℤ, pt x n ∉ C) :
    ∃ l₁ l₂ : ℝ,
      (Pi a b x 0 p).charpoly =
          (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
        g ^ p ≤ |l₁| ^ ℓmax ∧ |l₂| < 1 := by
  obtain ⟨L, hL1, hLB, hmap⟩ := chain_setup ha hb0 hb1 hg hσ0 hσ1 cert hx hp hper hC
  obtain ⟨l₁, l₂, hc, -, hl2, hrate⟩ := chain_core hb0 hb1 hg hσ0 hσ1 hp hper L hL1 hmap
  exact ⟨l₁, l₂, hc, hrate ℓmax (fun n => hℓ _ ⟨_, hLB n⟩), hl2⟩

theorem chain_lemma' {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {E C : Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E C B) {x : ℤ → ℝ} (hx : IsOrbit a b x) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (hC : ∀ n : ℤ, pt x n ∉ C) :
    IsSaddle (Pi a b x 0 p) := by
  obtain ⟨L, hL1, hLB, hmap⟩ := chain_setup ha hb0 hb1 hg hσ0 hσ1 cert hx hp hper hC
  obtain ⟨l₁, l₂, hc, hl1, hl2, -⟩ := chain_core hb0 hb1 hg hσ0 hσ1 hp hper L hL1 hmap
  exact ⟨l₁, l₂, hc, hl1, hl2⟩

end Henon
