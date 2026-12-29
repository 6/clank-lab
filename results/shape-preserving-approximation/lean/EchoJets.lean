import Frequency

noncomputable section
open Filter Set Polynomial
namespace KLPS

lemma wave_global (k : ℕ) : Global (wave k) := global_val _

lemma jet_sub {f g : Fn} (hf : Global f) (hg : Global g) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (f-g) x = iteratedDeriv j f x - iteratedDeriv j g x :=
  iteratedDeriv_sub (hf.atN j x) (hg.atN j x)

lemma jet_add {f g : Fn} (hf : Global f) (hg : Global g) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (f+g) x = iteratedDeriv j f x + iteratedDeriv j g x :=
  iteratedDeriv_add (hf.atN j x) (hg.atN j x)

lemma jet_smul {f : Fn} (hf : Global f) (a : ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (a • f) x = a * iteratedDeriv j f x :=
  iteratedDeriv_const_mul _ (hf.atN j x)

lemma echo_vanish (q j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ s in atTop, ∀ x ∈ I, amp s * |iteratedDeriv j (val (echo s)) x| ≤ b := by
  filter_upwards [eventually_good q, bound_of_rate q (2*j+1) 6 (by norm_num) hb]
    with s h hs x hx
  rw [jet_val j _ hx]
  have hd : (echo s).natDegree < order q s := by
    have := h.ok.1; unfold order; omega
  refine (mul_le_mul_of_nonneg_left
    (global_derivative hd (by positivity) h.ok.2.1 j hx) (amp_pos s).le).trans ?_
  apply le_trans _ hs
  rw [pow_succ, ← show amp s * 3^(4*(2*s)+1) / 3 = decayRate s by
    rw [amp_growth]; ring]
  exact le_of_eq (by ring)

lemma echo_error (q j : ℕ) :
    ∀ᶠ s in atTop, ∀ x : ℝ, |x| ≤ 1/8 →
      |iteratedDeriv j (val (echo s)) x - iteratedDeriv j (wave (freq s)) x| ≤ 1 := by
  filter_upwards [eventually_good q, bound_of_rate q (2*j+1)
    (8^j * 4 * 2^(2*j)) (by positivity) zero_lt_one] with s h hs x hx
  let p := echo s - Tn (freq s)
  have hd : p.natDegree < 2*order q s := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    refine max_lt ?_ ?_
    · have := h.ok.1; unfold order; omega
    simpa [Tn,Polynomial.Chebyshev.natDegree_T] using h.small
  have he : val p = val (echo s) - wave (freq s) := by
    ext t; simp [val,p,wave]
  have hv (y : ℝ) (hy : |y| ≤ 1/8) : |val p y| ≤ decayRate s := by
    rw [he]; exact h.band hy
  have hx' : x ∈ I := abs_le.mp (hx.trans (by norm_num : (1 : ℝ)/8 ≤ 1))
  rw [← jet_sub (global_val _) (wave_global _), ← he, jet_val j _ hx']
  refine (band_derivative hd (rate_pos _).le hv j hx).trans (le_trans ?_ hs)
  push_cast
  rw [mul_pow, pow_succ]
  exact le_of_eq (by ring)

def jetCost (j : ℕ) := 1 + waveConst j * 2^j

lemma jetCost_nn (j : ℕ) : 0 ≤ jetCost j := by
  have := waveConst_pos j
  unfold jetCost
  positivity

lemma echo_bound (q j : ℕ) :
    ∀ᶠ s in atTop, ∀ x : ℝ, |x| ≤ 1/8 →
      |iteratedDeriv j (val (echo s)) x| ≤ jetCost j * (order q s : ℝ)^j := by
  filter_upwards [echo_error q j, eventually_good q] with s he h x hx
  have hx' : x ∈ I := abs_le.mp (hx.trans (by norm_num : (1 : ℝ)/8 ≤ 1))
  have hk : 1 ≤ freq s := by have := order_pos q s; have := h.big; omega
  have hu : (freq s : ℝ) ≤ 2 * (order q s : ℝ) := by exact_mod_cast h.small.le
  have hv := wave_deriv hk j hx
  have ht : |iteratedDeriv j (wave (freq s)) x| ≤
      waveConst j * (2 * (order q s : ℝ))^j := by
    rw [wave, jet_val j _ hx']
    exact hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu j)
      (waveConst_pos j).le)
  have hn := one_le_pow₀ (order_real q s) (n := j)
  rw [mul_pow] at ht
  rw [jetCost]
  linarith [he x hx, abs_sub_abs_le_abs_sub (iteratedDeriv j (val (echo s)) x)
    (iteratedDeriv j (wave (freq s)) x)]

end KLPS

#print axioms KLPS.echo_bound
