import BandDeriv
import SeedPolynomial
import PolyPrimitive
import TestWeight

/- A quadratic degree schedule. The amplitude is exponentially small in s,
   while the seed error is exponentially small in s². -/
noncomputable section
open Filter Set Polynomial
open scoped Topology
namespace KLPS

def freq (s : ℕ) := 2*s^2 + 4*s
def order (q s : ℕ) := 2*s^2 + q + 1
def amp (s : ℕ) := (1 / (2 * 3^8 : ℝ))^s
def decayRate (s : ℕ) := (1 / 2 : ℝ)^s
def Good (q s : ℕ) := 4 + q ≤ s

variable {q s : ℕ}

lemma amp_pos (s : ℕ) : 0 < amp s := by unfold amp; positivity
lemma rate_pos (s : ℕ) : 0 < decayRate s := by unfold decayRate; positivity
lemma order_pos (q s : ℕ) : 1 ≤ order q s := by unfold order; omega
lemma order_real (q s : ℕ) : 1 ≤ (order q s : ℝ) := by exact_mod_cast order_pos q s
lemma eventually_good (q : ℕ) : ∀ᶠ s in atTop, Good q s := eventually_ge_atTop _

lemma Good.size (h : Good q s) : order q s ≤ (3*s)^2 := by
  unfold Good at h
  unfold order
  nlinarith

lemma Good.gap (h : Good q s) : order q s + 2*s ≤ freq s + 1 := by
  unfold Good at h
  unfold order freq
  omega

lemma Good.big (h : Good q s) : order q s + q ≤ freq s := by
  unfold Good at h
  unfold order freq
  omega

lemma Good.small (h : Good q s) : freq s < 2*order q s := by
  unfold Good at h
  unfold order freq
  nlinarith

lemma Good.start (h : Good q s) : 3*(2*s)+1 ≤ 2*s^2 := by
  unfold Good at h
  nlinarith

lemma bound_of_rate (q j : ℕ) (C : ℝ) (hC : 0 ≤ C) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ s in atTop, C * (order q s : ℝ)^j * decayRate s ≤ b := by
  have t : Tendsto (fun s : ℕ => (C*9^j)*((s : ℝ)^(2*j)*(1/2:ℝ)^s)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (2*j)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (C*9^j)
  filter_upwards [t.eventually (gt_mem_nhds hb), eventually_good q] with s hs h
  have he : (order q s : ℝ) ≤ 9*s^2 := by
    have hu : (order q s : ℝ) ≤ (3*s:ℝ)^2 := by exact_mod_cast h.size
    linarith
  calc
    _ ≤ C * (9*(s:ℝ)^2)^j * decayRate s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) he j) hC) (rate_pos s).le
    _ = (C*9^j)*((s : ℝ)^(2*j)*(1/2:ℝ)^s) := by
      rw [mul_pow, ← pow_mul]; unfold decayRate; ring
    _ ≤ _ := hs.le

lemma amp_le (s : ℕ) : amp s ≤ decayRate s :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma seed_tiny {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h : ρ < 1)
    (q j : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ s in atTop, (order q s : ℝ)^j * (C * ρ^(s^2)) ≤ b * amp s := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hρ h
  filter_upwards [bound_of_rate q j C hC hb,
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1/2) * (1/(2*3^8))))]
    with s hs ht'
  have he : ρ^(s^2) ≤ decayRate s * amp s := by
    rw [sq, pow_mul, decayRate, amp, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ht'.le _
  calc
    _ ≤ (order q s : ℝ)^j * (C * (decayRate s * amp s)) := by gcongr
    _ = C * (order q s : ℝ)^j * decayRate s * amp s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (amp_pos _).le

def CopyOK (s : ℕ) (p : Poly) :=
  p.natDegree ≤ 2*s^2 ∧
    (∀ x ∈ I, |val p x| ≤ (3 : ℝ)^(4*(2*s)+1)) ∧
    ∀ x : ℝ, |x| ≤ 1/8 → |val p x - wave (freq s) x| ≤ 1 / 2^(2*(2*s)+1)

lemma exists_copy (s : ℕ) : ∃ p : Poly, (3*(2*s)+1 ≤ 2*s^2 → CopyOK s p) := by
  by_cases h : 3*(2*s)+1 ≤ 2*s^2
  · obtain ⟨p,hp⟩ := band_polynomial _ _ h
    exact ⟨p, fun _ => by simpa [CopyOK,freq,show 2*(2*s) = 4*s by omega] using hp⟩
  exact ⟨0,fun h' => False.elim (h h')⟩

def echo (s : ℕ) := (exists_copy s).choose
lemma Good.ok (h : Good q s) : CopyOK s (echo s) := (exists_copy s).choose_spec h.start

lemma Good.band (h : Good q s) {x : ℝ} (hx : |x| ≤ 1/8) :
    |val (echo s) x - wave (freq s) x| ≤ decayRate s := by
  refine (h.ok.2.2 x hx).trans ?_
  rw [decayRate, div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

lemma amp_growth (s : ℕ) : amp s * 3^(4*(2*s)+1) = 3 * decayRate s := by
  rw [show 4*(2*s)+1 = 8*s+1 by omega, pow_succ,pow_mul,amp,decayRate,
    ← mul_assoc, ← mul_pow]
  norm_num [mul_comm]

end KLPS
