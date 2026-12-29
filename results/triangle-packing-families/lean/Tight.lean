import Rows
import TrianglePacking.Ripple

/-! Reduction of Theorem 1 to two geometric statements. Neither statement
is asserted as an axiom. The lower implication needs only the first. -/
namespace TrianglePacking
open Filter Topology
noncomputable section

def OlerBound : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → Fits n x → 2*(n : ℝ) ≤ (x+1)*(x+2)

def UniformPacking : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 0.1 → ∃ C : ℕ, ∀ m c : ℕ, 1 ≤ c → C*c ≤ m →
    Fits (T m + c) ((m : ℝ)-1+ε)

def cost (m c : ℕ) := L (T m+c) - ((m : ℝ)-1)

def Claim : Prop :=
  ∀ c : ℕ → ℕ, (∀ m, 1 ≤ c m) →
  (Tendsto (fun m => cost m (c m)) atTop (𝓝 0) ↔
   Tendsto (fun m => (c m : ℝ) / m) atTop (𝓝 0))

theorem twice_T (m : ℕ) : 2*(T m : ℝ) = (m : ℝ)*(m+1) := by
  exact_mod_cast Nat.mul_div_cancel' ((even_iff_two_dvd).mp (Nat.even_mul_succ_self m))

theorem OlerBound.lower (ho : OlerBound) (m c : ℕ) :
    0 ≤ cost m c ∧ (c : ℝ) ≤ cost m c * (m+1/2) + (cost m c)^2/2 := by
  obtain ⟨hn, hp⟩ := least_side (T m+c)
  have h := ho _ _ hn hp
  rw [Nat.cast_add] at h
  unfold cost
  constructor
  · by_contra! hh
    have : L (T m+c)+1 < (m : ℝ) := by linarith
    have hp := mul_pos (sub_pos.mpr this) (show 0 < (m : ℝ)+L (T m+c)+2 by positivity)
    nlinarith [twice_T m, Nat.cast_nonneg (α := ℝ) c]
  · nlinarith [twice_T m]

theorem OlerBound.full (ho : OlerBound) {m : ℕ} (hm : 1 ≤ m) :
    L (T m) = (m : ℝ) - 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := (ho.lower m 0).1
  simp only [cost, add_zero, sub_nonneg] at h
  exact le_antisymm ((full_triangle m).L_le (by linarith)) h

theorem OlerBound.small (ho : OlerBound) {m c : ℕ} (h : cost m c ≤ 1) :
    (c : ℝ) / (m+1) ≤ cost m c := by
  obtain ⟨hl, hr⟩ := ho.lower m c
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem OlerBound.one (ho : OlerBound) (m : ℕ) : 1 / ((m : ℝ)+1) ≤ cost m 1 := by
  rcases le_total (cost m 1) 1 with h | h
  · simpa using ho.small h
  · exact le_trans (by rw [div_le_iff₀ (by positivity)]; simp) h

theorem OlerBound.necessary (ho : OlerBound) (c : ℕ → ℕ)
    (h : Tendsto (fun m => cost m (c m)) atTop (𝓝 0)) :
    Tendsto (fun m => (c m : ℝ) / m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε he
  obtain ⟨N,hN⟩ := h (min 1 (ε/2)) (by positivity)
  refine ⟨max 1 N, fun m hm => ?_⟩
  obtain ⟨hm,hN'⟩ := max_le_iff.mp hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha := hN m hN'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ho.lower m (c m)).1, lt_min_iff] at ha
  have hb := (div_le_iff₀ (by positivity)).mp (ho.small ha.1.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right ha.2 (show 0 < (m : ℝ)+1 by positivity)]

theorem UniformPacking.bound (hu : UniformPacking) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℕ, ∀ m c : ℕ, 1 ≤ c → C*c ≤ m → cost m c ≤ ε := by
  obtain ⟨C,h⟩ := hu (min ε 0.05) (by positivity) (by exact lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine ⟨C+1, fun m c hc hm => ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by nlinarith)
  have hl := (h m c hc (by nlinarith)).L_le (add_nonneg (sub_nonneg.mpr hm') (by positivity))
  unfold cost
  linarith [min_le_left ε (0.05 : ℝ)]

theorem UniformPacking.eventually_lt (hu : UniformPacking) (c : ℕ → ℕ)
    (hc : ∀ m, 1 ≤ c m) (h : Tendsto (fun m => (c m : ℝ) / m) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, cost m (c m) < ε := by
  rw [Metric.tendsto_atTop] at h
  intro ε he
  rw [eventually_atTop]
  obtain ⟨C,hC⟩ := hu.bound (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := h (1/((C : ℝ)+1)) (by positivity)
  refine ⟨max 1 N, fun m hm => ?_⟩
  obtain ⟨hm,hN'⟩ := max_le_iff.mp hm
  have ha := hN m hN'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)] at ha
  have hm' : (C : ℝ)*c m ≤ m := by nlinarith [Nat.cast_nonneg (α := ℝ) (c m)]
  have hb := hC m (c m) (hc m) (by exact_mod_cast hm')
  linarith

theorem UniformPacking.all_q (hu : UniformPacking) :
    ∃ p₀ : ℕ, ∀ p q : ℕ, p₀ ≤ p → 1 ≤ q → ∀ (s : ℝ) (u w e : ℕ → ℝ),
      0 ≤ s → Pattern p q s u w e → cost ((p+1)*(q+1)-2) q < s := by
  have h3 : 0 < √3 := by positivity
  have he : 0 < 2 / √3 - 1 := by
    rw [sub_pos, lt_div_iff₀ h3]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨C,hC⟩ := hu.bound _ he
  refine ⟨C+1, fun p q hp hq s u w e hs pat => lt_of_le_of_lt (hC _ q hq ?_) (pat.excess hs)⟩
  have : C*q ≤ p*q := Nat.mul_le_mul_right q (by omega)
  rw [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
  omega

end
end TrianglePacking
