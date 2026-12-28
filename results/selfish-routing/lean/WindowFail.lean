import TripleLaw
import CutProd
import Response
import LevelWeights
import Flags

/-! Bad full windows on a block of distinct sites with independent finite laws.
The global upper cutoff is part of the event. No conditional law is used. -/
namespace Traffic.V2.WindowFail
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {α v : ℝ} {n w : ℕ} {s : LevelWeights.Params} {e : ℕ → ι}

/-- All sites of a specified subset pass the same test. -/
private theorem all_le (P : ι → Law ℕ) (p : ℕ → Prop) (T : Finset ι)
    (hp : ∀ i ∈ T, (P i).chance p ≤ α) :
    (TripleLaw.prod P).chance (fun x => ∀ i ∈ T, p (x i)) ≤ α ^ T.card := by
  let f (i : ι) (z : ℕ) := if i ∈ T then Law.flag (p z) else 1
  have hf (i : ι) : (P i).avg (f i) = if i ∈ T then (P i).chance p else 1 := by
    by_cases hi : i ∈ T <;> simp [hi, f, Law.chance]
  calc
    _ ≤ (TripleLaw.prod P).avg (fun x => ∏ i, f i (x i)) := by
      apply Law.mono
      intro x _
      by_cases h : ∀ i ∈ T, p (x i)
      · rw [Law.yes h]
        exact le_of_eq (prod_eq_one fun i _ => by
          by_cases hi : i ∈ T
          · simp [f, hi, h i hi]
          · simp [f, hi]).symm
      · rw [Law.no h]
        refine prod_nonneg fun i _ => ?_
        unfold f
        split
        · exact Law.nn _
        · exact zero_le_one
    _ = ∏ i ∈ T, (P i).chance p := by
      rw [TripleLaw.factors]
      simp_rw [hf, ← prod_filter]
      simp
    _ ≤ _ := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun i _ => (P i).chance_nn _) hp

/-- Union over witness sets, including when the probability bound is zero. -/
theorem chance_many (P : ι → Law ℕ) (p : ℕ → Prop) (S : Finset ι) (k : ℕ)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ i ∈ S, (P i).chance p ≤ α) :
    (TripleLaw.prod P).chance (fun x => k ≤ Law.hits S p x) ≤
      2 ^ S.card * α ^ k := by
  let W := S.powerset.filter fun T => k ≤ T.card
  let E (T : Finset ι) (x : ι → ℕ) := ∀ i ∈ T, p (x i)
  calc
    _ ≤ (TripleLaw.prod P).chance (fun x => ∃ T ∈ W, E T x) := by
      apply Law.sub
      intro x _ hx
      exact ⟨S.filter (fun i => p (x i)),
        mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), hx⟩,
        fun _ hi => (mem_filter.mp hi).2⟩
    _ ≤ ∑ T ∈ W, (TripleLaw.prod P).chance (E T) := Law.union _ _ _
    _ ≤ ∑ _T ∈ W, α ^ k := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨ht, hk⟩ := mem_filter.mp hT
      exact (all_le P p T (fun i hi => hp i (mem_powerset.mp ht hi))).trans
        (pow_le_pow_of_le_one hα hα1 hk)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : W.card ≤ 2 ^ S.card := (card_filter_le _ _).trans_eq (card_powerset S)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hα _)

/-- The two endpoints of the half-open interval are measured in block coordinates. -/
def bad (s : LevelWeights.Params) (e : ℕ → ι) (n w : ℕ) (x : ι → ℕ) : Prop :=
  (∀ i < n, s.p (x (e i)) ≤ s.U / 2) ∧
    ∃ a, a + w ≤ n ∧ 1 / 2 < CutProd.Q (fun i => s.r (x (e i))) a (a + w)

private theorem rate {l : ℕ} (hξ : 2 * s.ξ ≤ v) (hl : v ≤ s.p l) (hu : s.p l ≤ s.U / 2) :
    min 1 (v / (2 * s.c)) ≤ s.r l := by
  rw [LevelWeights.Params.r, Response.R, Response.cap_one s.hU hu, mul_one]
  refine min_le_min le_rfl (le_max_of_le_right ?_)
  rw [← div_div]
  exact div_le_div_of_nonneg_right (by linarith) s.hc.le

/- On the capped event, more than half the sites must be low if the product fails.
Only the cardinality and product on this particular window use injectivity. -/
omit [Fintype ι] in
private theorem low_count {x : ι → ℕ} {a : ℕ}
    (he : Set.InjOn e ↑(Ico a (a + w))) (hv : 0 < v) (hξ : 2 * s.ξ ≤ v)
    (hpow : (1 - min 1 (v / (2 * s.c))) ^ (w / 2) ≤ 1 / 2)
    (hu : ∀ i ∈ Ico a (a + w), s.p (x (e i)) ≤ s.U / 2)
    (hQ : 1 / 2 < CutProd.Q (fun i => s.r (x (e i))) a (a + w)) :
    (w + 1) / 2 ≤ Law.hits ((Ico a (a + w)).image e) (fun z => s.p z < v) x := by
  let S := (Ico a (a + w)).image e
  let q := min 1 (v / (2 * s.c))
  have hq : 0 ≤ q := le_min zero_le_one (div_nonneg hv.le (by have := s.hc; positivity))
  have hq1 : q ≤ 1 := min_le_left _ _
  have hs : S.card = w := by simp [S, card_image_of_injOn he]
  by_contra! h
  have hc : w / 2 ≤ (S.filter fun j => ¬s.p (x j) < v).card := by
    have hh := card_filter_add_card_filter_not (s := S) (fun j => s.p (x j) < v)
    rw [hs] at hh
    change (S.filter fun j => s.p (x j) < v).card < (w + 1) / 2 at h
    omega
  apply hQ.not_ge
  refine le_trans ?_ ((pow_le_pow_of_le_one (sub_nonneg.mpr hq1)
    (sub_le_self 1 hq) hc).trans hpow)
  have hprod : CutProd.Q (fun i => s.r (x (e i))) a (a + w) =
      ∏ j ∈ S, (1 - s.r (x j)) := by
    unfold S CutProd.Q
    rw [prod_image he]
  rw [hprod, ← prod_const, prod_filter]
  refine prod_le_prod₀ (fun j _ => sub_nonneg.mpr (s.r_unit (x j)).2) ?_
  intro j hj
  split
  · rename_i hl
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact sub_le_sub_left (rate hξ (le_of_not_gt hl) (hu i hi)) 1
  · exact sub_le_self _ (s.r_unit _).1

/-- The union bound costs at most n windows. The exponent rounds up. -/
theorem chance_bad (P : ι → Law ℕ) (he : Set.InjOn e (Set.Iio n))
    (hv : 0 < v) (hξ : 2 * s.ξ ≤ v) (hw : 0 < w)
    (hpow : (1 - min 1 (v / (2 * s.c))) ^ (w / 2) ≤ 1 / 2)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hp : ∀ i < n, (P (e i)).chance (fun z => s.p z < v) ≤ α) :
    (TripleLaw.prod P).chance (bad s e n w) ≤ (n : ℝ) * (2 ^ w * α ^ ((w + 1) / 2)) := by
  let A := range (n + 1 - w)
  let E (a : ℕ) (x : ι → ℕ) :=
    (w + 1) / 2 ≤ Law.hits ((Ico a (a + w)).image e) (fun z => s.p z < v) x
  have inj (a : ℕ) (ha : a + w ≤ n) : Set.InjOn e ↑(Ico a (a + w)) :=
    he.mono fun _ hi => (mem_Ico.mp hi).2.trans_le ha
  calc
    _ ≤ (TripleLaw.prod P).chance (fun x => ∃ a ∈ A, E a x) := by
      apply Law.sub
      rintro x _ ⟨hu, a, ha, hQ⟩
      exact ⟨a, mem_range.mpr (by omega), low_count (inj a ha) hv hξ hpow
        (fun i hi => hu i ((mem_Ico.mp hi).2.trans_le ha)) hQ⟩
    _ ≤ ∑ a ∈ A, (TripleLaw.prod P).chance (E a) := Law.union _ _ _
    _ ≤ ∑ _a ∈ A, (2 ^ w * α ^ ((w + 1) / 2)) := by
      refine sum_le_sum fun a hA => ?_
      have ha : a + w ≤ n := by have := mem_range.mp hA; omega
      have hs : ((Ico a (a + w)).image e).card = w := by
        simp [card_image_of_injOn (inj a ha)]
      refine (chance_many P (fun z => s.p z < v) ((Ico a (a + w)).image e)
        ((w + 1) / 2) hα hα1 ?_).trans_eq (by rw [hs])
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact hp i ((mem_Ico.mp hi).2.trans_le ha)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : A.card ≤ n := by unfold A; rw [card_range]; omega
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

/-- For any positive logarithmic coefficient, this positive choice of α suffices. -/
def cutoff (β : ℝ) : ℝ := (Real.exp (-13 / β) / 2) ^ 2

theorem cutoff_pos (β : ℝ) : 0 < cutoff β := by unfold cutoff; positivity

/-- Width at least β log n suffices, so in particular its natural ceiling works. -/
theorem chance_bad_log {β : ℝ} (P : ι → Law ℕ) (he : Set.InjOn e (Set.Iio n))
    (hv : 0 < v) (hξ : 2 * s.ξ ≤ v) (hw : 0 < w)
    (hpow : (1 - min 1 (v / (2 * s.c))) ^ (w / 2) ≤ 1 / 2)
    (hβ : 0 < β) (hn : 0 < n) (hlog : β * Real.log n ≤ (w : ℝ))
    (hp : ∀ i < n, (P (e i)).chance (fun z => s.p z < v) ≤ cutoff β) :
    (TripleLaw.prod P).chance (bad s e n w) ≤ 1 / (n : ℝ) ^ 12 := by
  let d := Real.exp (-13 / β) / 2
  have hd : 0 ≤ d := by unfold d; positivity
  have hneg : -13 / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le
  have hd1 : d ≤ 1 := by
    unfold d
    linarith [Real.exp_le_one_iff.mpr hneg]
  have hn' : 0 < (n : ℝ) := by positivity
  refine (chance_bad P he hv hξ hw hpow (cutoff_pos β).le
    (pow_le_one₀ hd hd1) hp).trans ?_
  calc
    _ ≤ (n : ℝ) * (2 ^ w * d ^ w) := by
      unfold cutoff
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hd hd1 (by omega)) (by positivity)) hn'.le
    _ = (n : ℝ) * Real.exp ((w : ℝ) * (-13 / β)) := by
      rw [Real.exp_nat_mul, ← mul_pow, show 2 * d = Real.exp (-13 / β) by unfold d; ring]
    _ ≤ (n : ℝ) * Real.exp (-(↑(13 : ℕ) * Real.log n)) := by
      apply mul_le_mul_of_nonneg_left _ hn'.le
      apply Real.exp_le_exp.mpr
      refine (mul_le_mul_of_nonpos_right hlog hneg).trans_eq ?_
      norm_num
      field_simp
    _ = 1 / (n : ℝ) ^ 12 := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn']
      field_simp

open Filter

/-- For fixed positive response floor, the product hypothesis is eventually automatic. -/
theorem eventual_width {β q : ℝ} (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 0 < ⌈β * Real.log n⌉₊ ∧
      (1 - q) ^ (⌈β * Real.log n⌉₊ / 2) ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 1 - q < 1 by linarith)
  have hlim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop ((↑(2 * k + 1 : ℕ) : ℝ) / β))]
    with n hn
  have h : 2 * k + 1 ≤ ⌈β * Real.log n⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact ((div_le_iff₀' hβ).mp hn).trans (Nat.le_ceil _)
  exact ⟨by omega, (pow_le_pow_of_le_one (sub_nonneg.mpr hq1)
    (sub_le_self 1 hq.le) (by omega : k ≤ ⌈β * Real.log n⌉₊ / 2)).trans hk.le⟩

end
end Traffic.V2.WindowFail

#print axioms Traffic.V2.WindowFail.chance_many
#print axioms Traffic.V2.WindowFail.chance_bad
#print axioms Traffic.V2.WindowFail.cutoff_pos
#print axioms Traffic.V2.WindowFail.chance_bad_log
#print axioms Traffic.V2.WindowFail.eventual_width
