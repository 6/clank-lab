import EchoJets

/- Two cutoffs. Only the inner one depends on the seed. Its contribution
   can be made smaller than any fixed multiple of the oscillation. -/
noncomputable section
open Set Filter
namespace KLPS

lemma eventually_le {P : ℕ → ℕ → Prop} (k : ℕ) (h : ∀ j, ∀ᶠ s in atTop, P j s) :
    ∀ᶠ s in atTop, ∀ j ≤ k, P j s := by
  simpa only [Finset.mem_Iic] using ((eventually_all_finset (Finset.Iic k)).mpr
    (fun j _ => h j))

abbrev Cut := ContDiffBump (0 : ℝ)

lemma cut_global (a : Cut) : Global (a : Fn) := a.contDiff

def price (a : Cut) (C : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
    (bounded_I (((cut_global a).jet i).continuous)).choose * C (j-i)

lemma price_nn (a : Cut) {C : ℕ → ℝ} (hC : ∀ i, 0 ≤ C i) (j : ℕ) : 0 ≤ price a C j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity)
    (bounded_I (((cut_global a).jet i).continuous)).choose_spec.1) (hC _)

lemma product_control (a : Cut) {f : Fn} (hf : Global f) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i)
    (j : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i ≤ j, ∀ x : ℝ, |x| ≤ a.rOut → |iteratedDeriv i f x| ≤ C i * d)
    {x : ℝ} (hx : x ∈ I) :
    |iteratedDeriv j ((a : Fn)*f) x| ≤ price a C j * d := by
  rw [iteratedDeriv_mul ((cut_global a).atN _ _) (hf.atN _ _), price, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  obtain ⟨hn,hb⟩ := (bounded_I (((cut_global a).jet i).continuous)).choose_spec
  rcases le_or_gt |x| a.rOut with ht|ht
  · rw [abs_mul,abs_mul,Nat.abs_cast,mul_assoc _ (C (j-i))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb x hx) (by positivity))
      (h _ (Nat.sub_le j i) _ ht) (abs_nonneg _) (mul_nonneg (by positivity) hn)
  rw [bump_flat a ht, mul_zero, zero_mul, abs_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hn) (hC _)) hd

def wide : Cut := ⟨1/16,3/32,by norm_num,by norm_num⟩
def carrier (s : ℕ) := (wide : Fn) * val (echo s)
def highCost := price wide jetCost

lemma carrier_global (s : ℕ) : Global (carrier s) := (cut_global _).mul (global_val _)
lemma highCost_nn (j : ℕ) : 0 ≤ highCost j := price_nn _ jetCost_nn _

lemma carrier_jets (q j : ℕ) :
    ∀ᶠ s in atTop, ∀ x ∈ I,
      |iteratedDeriv j (carrier s) x| ≤ highCost j * (order q s : ℝ)^j := by
  filter_upwards [eventually_le j (echo_bound q)] with s hs x hx
  refine product_control wide (global_val _) jetCost jetCost_nn j (by positivity) ?_ hx
  intro i hi y hy
  exact (hs i hi y (hy.trans (by norm_num [wide]))).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (order_real q s) hi) (jetCost_nn _))

lemma carrier_prims (q j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ x ∈ I,
      |prim j (carrier s) x| ≤ C / (order q s : ℝ)^j := by
  obtain ⟨C,hC,h⟩ := prim_wave j (cut_global wide) (bump_flat _ (by norm_num [wide]))
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_good q, eventually_ge_atTop j,
    bound_of_rate q j (2^j) (by positivity) zero_lt_one] with s hs hsj ht x hx
  have hn := order_pos q s
  have hn' : 0 < (order q s : ℝ) := by exact_mod_cast hn
  let u := (wide : Fn) * wave (freq s)
  have hu : Continuous u := wide.continuous.mul (cont_wave _)
  have hd : ∀ y ∈ I, |(carrier s - u) y| ≤ decayRate s := by
    intro y _
    change |wide y * val (echo s) y - wide y * wave (freq s) y| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg wide.nonneg]
    rcases le_or_gt wide.rOut |y| with hy | hy
    · rw [bump_zero wide hy, zero_mul]
      exact (rate_pos _).le
    exact (mul_le_of_le_one_left (abs_nonneg _) wide.le_one).trans
      (hs.band (hy.le.trans (by norm_num [wide])))
  have he := prim_bound hd j x hx
  rw [prim_sub (carrier_global _).continuous hu, Pi.sub_apply] at he
  have hb : |prim j u x| ≤ C / (order q s : ℝ)^j :=
    h _ _ hn (by have := hs.gap; unfold Good at hs; omega) _ hx
  have hv : 2^j * decayRate s ≤ 1 / (order q s : ℝ)^j := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [add_div]
  linarith [abs_sub_abs_le_abs_sub (prim j (carrier s) x) (prim j u x)]

namespace Seed
variable {g : Fn}

def inner (hg : Seed g) : Cut :=
  ⟨radius,radius+hg.δ,by norm_num [radius],lt_add_of_pos_right _ hg.pos⟩

def loss (hg : Seed g) (s : ℕ) := (hg.inner : Fn) * val (hg.poly (s^2))

lemma loss_global (hg : Seed g) (s : ℕ) : Global (hg.loss s) :=
  (cut_global _).mul (global_val _)

lemma small_poly (hg : Seed g) (q j i : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ s in atTop, ∀ x : ℝ, |x| ≤ hg.inner.rOut →
      (order q s : ℝ)^j * |iteratedDeriv i (val (hg.poly (s^2))) x| ≤ b * amp s := by
  obtain ⟨C,ρ,hC,hρ,h,hb'⟩ := hg.decay i
  filter_upwards [seed_tiny hC hρ h q j hb] with s hs x hx
  exact le_trans (mul_le_mul_of_nonneg_left (hb' _ x hx) (by positivity)) hs

lemma loss_jets (hg : Seed g) (q j : ℕ) :
    ∀ᶠ s in atTop, ∀ x ∈ I,
      |iteratedDeriv j (hg.loss s) x| ≤ amp s / (order q s : ℝ)^q := by
  let C := price hg.inner (fun _ => 1) j
  have hC : 0 ≤ C := price_nn _ (fun _ => zero_le_one) _
  let b := 1/(1+C)
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [eventually_le j (fun i => hg.small_poly q q i hb)] with s hs x hx
  have hn : 0 < (order q s : ℝ) := by exact_mod_cast order_pos q s
  have ha := amp_pos s
  refine (product_control hg.inner (global_val _) (fun _ => 1) (fun _ => zero_le_one)
    j (show 0 ≤ b*amp s / (order q s : ℝ)^q by positivity) ?_ hx).trans ?_
  · intro i hi y hy
    rw [one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hs i hi y hy
  change C * _ ≤ _
  rw [← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left ha.le (by
    rw [show b = 1/(1+C) by rfl, ← mul_div_assoc, mul_one, div_le_one (by positivity)]
    linarith)) (by positivity)

end Seed
end KLPS

#print axioms KLPS.carrier_prims
#print axioms KLPS.Seed.loss_jets
