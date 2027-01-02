import Common.EdgeGrid

/-! Geometric recursion in the upper length. For UP ≤ R the whole edge
fits one window. Otherwise about UP/R shears suffice for the outer half,
each with canonical area O(R). No lower radial cutoff is needed. -/
noncomputable section
namespace SixSeven.Edge
open NBody Set MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

def region (k : ℕ) (H W U P R : ℝ) (A : Space → Space → ℝ) :=
  {z ∈ spinSet (fun _ : Fin (k+1) => W) W H A | z (Fin.last k) ∈ edgeSet U P R}

lemma shell (hk : k+1 ≤ d) {H W U P R : ℝ} (hh : 0 ≤ H)
    (hw : 0 < W) (hu : 0 < U) (hp : 0 < P) (hr : 0 < R)
    (h : R ≤ U*P) (A : Space → Space → ℝ) :
    volume (region k H W U P R A) ≤ volume (region k H W (U/2) P R A) +
      ENNReal.ofReal (5 * 3^(k+1) * spinConst H d (k+1) * W^((k+1)*k) * P * U * R^k) := by
  obtain ⟨N,f,hN,hf⟩ := grid hu hp hr h
  let S (n : ℕ) := {z ∈ spinSet (fun _ : Fin (k+1) => W) W H A |
    ‖(z (Fin.last k)).1‖ ≤ U ∧
    ‖(z (Fin.last k)).2 - f n • (z (Fin.last k)).1‖ ≤ 3*R/U}
  have hs : region k H W U P R A ⊆ region k H W (U/2) P R A ∪ ⋃ n ∈ Finset.range N, S n := by
    rintro z ⟨hz,he⟩
    rcases le_or_gt ‖(z (Fin.last k)).1‖ (U/2) with h₁|h₁
    · exact Or.inl ⟨hz,h₁,he.2⟩
    obtain ⟨n,hn,hp'⟩ := hf _ he h₁
    exact Or.inr (mem_iUnion₂.mpr ⟨n,hn,hz,he.1,hp'⟩)
  refine (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  apply (measure_biUnion_finset_le _ S).trans
  apply (Finset.sum_le_sum fun n _ => slice_bound hk hh hw hu
    (show 0 < 3*R/U by positivity) (f n) A).trans
  have hc := spinConst_nonneg hh d (k+1)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hN (by positivity)).trans
  rw [show U * (3*R/U) = 3*R by field_simp, mul_pow, pow_succ R]
  exact le_of_eq (by field_simp)

lemma cover (hk : k+1 ≤ d) {H W U P R : ℝ} (hh : 0 ≤ H)
    (hw : 0 < W) (hu : 0 < U) (hp : 0 < P) (hr : 0 < R) (A : Space → Space → ℝ) :
    volume (region k H W U P R A) ≤
      ENNReal.ofReal (10 * 3^(k+1) * spinConst H d (k+1) * W^((k+1)*k) * P * U * R^k) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (U*P/R)
  rw [div_lt_iff₀ hr] at hn
  have hc := spinConst_nonneg hh d (k+1)
  induction n generalizing U with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    exact False.elim ((mul_pos hu hp).not_ge hn.le)
  | succ n ih =>
    rcases le_or_gt (U*P) R with h|h
    · have hs := slice_bound hk hh hw hu hp 0 A
      refine (measure_mono ?_).trans (hs.trans (ENNReal.ofReal_le_ofReal ?_))
      · rintro z ⟨hz,he⟩
        exact ⟨hz,he.1,by simpa using he.2.1⟩
      have h₁ : (1:ℝ) ≤ 10 * 3^(k+1) := one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ (by norm_num))
      rw [pow_succ (U*P) k]
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hu hp).le h k)
        (show 0 ≤ spinConst H d (k+1) * W^((k+1)*k) * (U*P) by positivity)
      refine le_trans ?_ ((le_mul_of_one_le_left (by positivity) h₁ :
        spinConst H d (k+1) * W^((k+1)*k) * P * U * R^k ≤ _).trans_eq ?_)
      · linarith only [h₂]
      · ring
    · have hn' : (U/2)*P < n*R := by
        rw [Nat.cast_succ] at hn
        have hn0 : n ≠ 0 := by intro e; rw [e, Nat.cast_zero] at hn; linarith
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        nlinarith [mul_le_mul_of_nonneg_right hn1 hr.le]
      apply (shell hk hh hw hu hp hr h.le A).trans
      apply (add_le_add (ih (by positivity) hn') le_rfl).trans_eq
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end SixSeven.Edge
