import Henon.Chain

/-!
# The theorem with a tree, and the endpoint for the map `H`
-/

namespace Henon

open Matrix

theorem tree_theorem' {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {E C : Set (ℝ × ℝ)} {B : ℕ → Set (ℝ × ℝ)}
    (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hg : 1 < g) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (cert : Certificate a b m g σ ρ E C B) {p : ℕ} (hp : 1 ≤ p) (hs : Searched a b C p)
    {x : ℤ → ℝ} (hx : IsOrbit a b x) (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) :
    IsSaddle (Pi a b x 0 p) := by
  by_cases hC : ∀ n : ℤ, pt x n ∉ C
  · exact chain_lemma' ha hb0 hb1 hg hσ0 hσ1 cert hx hp hper hC
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, pt x n ∈ C := by
      by_contra h'
      exact hC fun n hn => h' ⟨n, hn⟩
    have hx' : IsOrbit a b (fun k => x (k + n)) := by
      intro k
      simp only
      rw [show k + 1 + n = (k + n) + 1 by ring, hx, show k - 1 + n = k + n - 1 by ring]
    have hper' : ∀ k : ℤ, (fun k => x (k + n)) (k + (p : ℤ)) = (fun k => x (k + n)) k := by
      intro k
      simp only
      rw [show k + (p : ℤ) + n = (k + n) + p by ring, hper]
    have hpt : pt (fun k => x (k + n)) 0 = pt x n := by
      simp only [pt]
      rw [show (0 : ℤ) - 1 + n = n - 1 by ring, zero_add]
    have htr := hs _ hx' hper' (hpt ▸ hn)
    have hPi : ∀ k : ℕ, Pi a b (fun k => x (k + n)) 0 k = Pi a b x n k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Pi_succ, Pi_succ, ih]
        have hD : D a b (fun k => x (k + n)) (0 + (k : ℤ)) = D a b x (n + k) := by
          simp only [D]
          rw [show (0 : ℤ) + k + n = n + k by ring]
        rw [hD]
    rw [hPi] at htr
    have hdet : |(Pi a b x n p).det| < 1 := by
      rw [det_Pi, abs_pow, abs_neg, abs_of_pos hb0]; exact pow_lt_one₀ hb0.le hb1 (by omega)
    have hsad := (saddle_iff' _ hdet).mpr (by rw [det_Pi]; exact htr)
    exact isSaddle_of_trace_det (trace_Pi_shift hb0.ne' hper n) (by rw [det_Pi, det_Pi]) hsad

/-- `diag(1, b)`. -/
def Sm (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, b]

/-- `diag(1, 1/b)`. -/
noncomputable def Sinv (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, b⁻¹]

theorem main_of_inputs' {a b : ℝ} {m : ℕ} {g σ ρ : ℝ} {N : ℕ} {E C : Set (ℝ × ℝ)}
    {B : ℕ → Set (ℝ × ℝ)} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hg : 1 < g)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (h : Inputs a b m g σ ρ N E C B) : Claim a b N := by
  intro p hp hpN z hz
  have hp0 : (0 : ℤ) < p := by omega
  have hyper : ∀ k : ℕ, (H a b)^[k + p] z = (H a b)^[k] z := by
    intro k; rw [Function.iterate_add_apply, hz]
  have hymod : ∀ k : ℕ, (H a b)^[k] z = (H a b)^[k % p] z := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k p]
    generalize k / p = t
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, hyper, ih]
  obtain ⟨x, hxdef⟩ : ∃ x : ℤ → ℝ, x = fun n => ((H a b)^[(n % (p : ℤ)).toNat] z).1 := ⟨_, rfl⟩
  have hxgen : ∀ (n : ℤ) (k : ℕ), (k : ℤ) % p = n % p → x n = ((H a b)^[k] z).1 := by
    intro n k hk
    rw [hxdef]
    dsimp only
    rw [hymod k, ← hk]
    have : (((k : ℤ) % (p : ℤ))).toNat = k % p := by
      rw [← Int.natCast_mod, Int.toNat_natCast]
    simp only [this]
  have hcong1 : ∀ (n : ℤ) (k : ℕ), (k : ℤ) % p = n % p →
      ((k + 1 : ℕ) : ℤ) % p = (n + 1) % p := by
    intro n k hk; push_cast; rw [Int.add_emod, hk, ← Int.add_emod]
  have hcong2 : ∀ (n : ℤ) (k : ℕ), 1 ≤ k → (k : ℤ) % p = n % p →
      ((k - 1 : ℕ) : ℤ) % p = (n - 1) % p := by
    intro n k hk1 hk
    rw [Nat.cast_sub hk1, Nat.cast_one, Int.sub_emod, hk, ← Int.sub_emod]
  have hx : IsOrbit a b x := by
    intro n
    have hnn := Int.emod_nonneg n hp0.ne'
    have hkn : (((n % (p : ℤ)).toNat + p : ℕ) : ℤ) % p = n % p := by
      push_cast
      rw [Int.toNat_of_nonneg hnn, Int.add_emod_right, Int.emod_emod]
    have hk1 : 1 ≤ (n % (p : ℤ)).toNat + p := by omega
    rw [hxgen (n + 1) _ (hcong1 n _ hkn), hxgen n _ hkn, hxgen (n - 1) _ (hcong2 n _ hk1 hkn)]
    generalize (n % (p : ℤ)).toNat + p = k at hk1 ⊢
    have e1 : (H a b)^[k + 1] z = H a b ((H a b)^[k] z) := Function.iterate_succ_apply' _ _ _
    have e2 : (H a b)^[k] z = H a b ((H a b)^[k - 1] z) := by
      have := Function.iterate_succ_apply' (H a b) (k - 1) z
      rw [show (k - 1).succ = k by omega] at this
      exact this
    rw [e1, e2]
    rfl
  have hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n := by
    intro n; rw [hxdef]; simp only [Int.add_emod_right]
  have hsad := tree_theorem' ha hb0 hb1 hg hσ0 hσ1 h.cert hp (h.searched p hp hpN) hx hper
  have hb' : b ≠ 0 := hb0.ne'
  have hSiS : Sinv b * Sm b = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Sm, Sinv, Matrix.mul_apply, Fin.sum_univ_two, hb']
  have hSSi : Sm b * Sinv b = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Sm, Sinv, Matrix.mul_apply, Fin.sum_univ_two, hb']
  have hSiS' : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, Sinv b * (Sm b * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hSiS, Matrix.one_mul]
  have hJ : ∀ k : ℕ, J a b ((H a b)^[k] z) = Sm b * D a b x (0 + (k : ℤ)) * Sinv b := by
    intro k
    have hxk : x (k : ℤ) = ((H a b)^[k] z).1 := hxgen _ k rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, D, Sm, Sinv, Matrix.mul_apply, Fin.sum_univ_two, hb', hxk]
  have hDH : ∀ k : ℕ, DHpow a b k z = Sm b * Pi a b x 0 k * Sinv b := by
    intro k
    induction k with
    | zero =>
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Sm b * 1 * Sinv b
      rw [Matrix.mul_one, hSSi]
    | succ k ih =>
      show J a b ((H a b)^[k] z) * DHpow a b k z = _
      rw [ih, hJ, Pi_succ]
      simp only [Matrix.mul_assoc, hSiS']
  rw [hDH p]
  refine isSaddle_of_trace_det ?_ ?_ hsad
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSiS, Matrix.one_mul]
  · rw [det_mul, det_mul, mul_comm (Sm b).det, mul_assoc, ← det_mul, hSSi, det_one, mul_one]

end Henon
