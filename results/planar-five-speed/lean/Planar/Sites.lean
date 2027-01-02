import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separated sites, Appendix A

* `separated_sites_unforced` proves the velocity oscillation bound in physical units.
* `separated_sites_newton` permits an additional absolute impulse of at most
  `E * a ^ (-α / 2)` per site on every compact subinterval. The only external
  integrability assumption concerns the norm of that force.
* `induction_bound` uses abstract bounds on the momentum of subsets and on
  fast passages. Its constant is uniform over all real normed spaces, all
  finite sets of at most n labels and all masses bounded below by μ > 0.

For the large-diameter case we choose a fixed gap large enough to preserve
projected speed H up to a first exit. Each discarded pair then costs at
most B * H, so the induction uses allowance E + n * B. The mass comparison
uses the projection attaining the norm of one site's velocity change.

For the power law take H = a ^ (-α / 2). The bounded primitive in `cap_deriv`
gives B = 2 * C / α directly in physical units. In `budget_of_newton` equal
and opposite forces cancel pointwise before integrating scalar bounds.
Positions and velocities are continuous on the interval. The differential
equations and force bounds are required at every interior time.
-/

set_option autoImplicit false

open Finset Set
open scoped Interval

noncomputable section
namespace Planar.Sites

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Cutting just above a minimizer of projection minus gap times rank
avoids choosing an ordering of the labels (ties are allowed). -/
theorem gap_cut (s : Finset ι) (f : ι → ℝ) (d : ℝ) (hd : 0 ≤ d)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (h : s.card * d < f j - f i) :
    ∃ c : ℝ, (∃ x ∈ s, f x ≤ c) ∧ (∃ y ∈ s, c < f y) ∧
      ∀ y ∈ s, c < f y → c + d ≤ f y := by
  classical
  let below (x : ι) := s.filter (fun y => f y ≤ f x)
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image (fun x => f x - (below x).card * d) ⟨i, hi⟩
  refine ⟨f k, ⟨k, hk, le_rfl⟩, ⟨j, hj, ?_⟩, ?_⟩
  · have hk' : ((below k).card : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_le_card (show below k ⊆ s from filter_subset _ _)
    have hz : 0 ≤ ((below i).card : ℝ) * d := by positivity
    linarith [hmin i hi, mul_le_mul_of_nonneg_right hk' hd]
  · intro y hy hky
    have hsub : below k ⊂ below y := by
      refine ⟨fun z hz => ?_, fun hyk => ?_⟩
      · obtain ⟨hz, hzk⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz, hzk.trans hky.le⟩
      · exact hky.not_ge (mem_filter.mp (hyk (show y ∈ below y from
          mem_filter.mpr ⟨hy, le_rfl⟩))).2
    have hr : ((below k).card : ℝ) + 1 ≤ (below y).card := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_lt_card hsub)
    linarith [hmin y hy, mul_le_mul_of_nonneg_right hr hd]

/-- First exit, in either direction from the reference epoch. -/
theorem first_exit {a b L : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w [[a, b]])
    (ha : w a < L) (hb : L ≤ w b) :
    ∃ t ∈ [[a, b]], w t = L ∧ ∀ u ∈ [[a, t]], w u ≤ L := by
  obtain ⟨r, hr, hrL⟩ := intermediate_value_uIcc hw (mem_uIcc_of_le ha.le hb)
  have hc : IsCompact ([[a, b]] ∩ w ⁻¹' {L}) :=
    isCompact_uIcc.of_isClosed_subset
      (hw.preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_singleton)
      inter_subset_left
  obtain ⟨t, ⟨ht, htL⟩, hmin⟩ := hc.exists_isMinOn ⟨r, hr, hrL⟩
    (show ContinuousOn (fun x : ℝ => |x - a|) _ from
      (continuous_id.sub continuous_const).abs.continuousOn)
  change w t = L at htL
  refine ⟨t, ht, htL, ?_⟩
  intro u hu
  by_contra! h
  have hus := uIcc_subset_uIcc_left (uIcc_subset_uIcc_left ht hu)
  obtain ⟨v, hv, hvL⟩ := intermediate_value_uIcc (hw.mono hus) (mem_uIcc_of_le ha.le h.le)
  have hle : |t - a| ≤ |v - a| := hmin (show v ∈ [[a, b]] ∩ w ⁻¹' {L} from ⟨hus hv, hvL⟩)
  have hv' := uIcc_subset_uIcc_left hu hv
  have hvt : v = t := by
    rcases mem_uIcc.mp hv' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ t-a), abs_of_nonneg (by linarith : 0 ≤ v-a)] at hle
      linarith
    · rw [abs_of_nonpos (by linarith : t-a ≤ 0), abs_of_nonpos (by linarith : v-a ≤ 0)] at hle
      linarith
  subst v
  have hut : u = t := eq_of_mem_uIcc_of_mem_uIcc' hu hv
  exact h.ne (hut ▸ htL.symm)

private theorem proj_le (p : V →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1) (x : V) : p x ≤ ‖x‖ := by
  calc
    p x ≤ |p x| := le_abs_self _
    _ = ‖p x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖p‖ * ‖x‖ := p.le_opNorm _
    _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hp

open scoped Classical

/-- For each subset, bound its projected change of momentum by
external impulse and the contributions across its boundary. P is a
scalar upper bound. No individual pair impulse has to exist. -/
def Budget (s : Finset ι) (I : Set ℝ) (m : ι → ℝ) (v : ι → ℝ → V)
    (P : ι → ι → ℝ → ℝ → ℝ) (E H : ℝ) : Prop :=
  ∀ r ⊆ s, ∀ l ∈ I, ∀ t ∈ I, l ≤ t → ∀ p : V →L[ℝ] ℝ, ‖p‖ ≤ 1 →
    ∑ i ∈ r, m i * (p (v i t) - p (v i l)) ≤
      ∑ i ∈ r, (E * H + ∑ j ∈ s \ r, P i j l t)

/-- No time regularity of the scalar allowances is needed in the induction.
If the ordered pair has projected relative velocity at least H through
the interval, its allowance there is at most B times H. -/
def Passage (s : Finset ι) (I : Set ℝ) (v : ι → ℝ → V)
    (P : ι → ι → ℝ → ℝ → ℝ) (B H : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ t ∈ I, ∀ u ∈ I, t ≤ u → ∀ p : V →L[ℝ] ℝ, ‖p‖ ≤ 1 →
    (∀ z ∈ [[t, u]], H ≤ p (v i z - v j z)) → P i j t u ≤ B * H

variable {s r : Finset ι} {I J : Set ℝ} {m : ι → ℝ} {v : ι → ℝ → V}
  {P : ι → ι → ℝ → ℝ → ℝ} {B E H μ D : ℝ}

/-- On a subsystem we charge each omitted pair to the external budget.
Here N may be any upper bound on the number of sites. -/
theorem Budget.restrict {N : ℕ} (hb : Budget s I m v P E H)
    (hr : r ⊆ s) (hJ : J ⊆ I) (hn : s.card ≤ N) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (cross : ∀ i ∈ r, ∀ j ∈ s, j ∉ r → ∀ t ∈ J, ∀ u ∈ J, t ≤ u → P i j t u ≤ B * H) :
    Budget r J m v P (E + N * B) H := by
  intro q hq l hl t ht hlt p hp
  apply (hb q (hq.trans hr) l (hJ hl) t (hJ ht) hlt p hp).trans
  refine Finset.sum_le_sum fun i hi => ?_
  have h2 : ∑ j ∈ s \ r, P i j l t ≤ (N : ℝ) * (B * H) := by
    apply (Finset.sum_le_card_nsmul _ _ (B * H) (fun j hj =>
      cross i (hq hi) j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2 l hl t ht hlt)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset (s := s) (t := r))).trans hn)
      (by positivity)
  rw [Finset.sum_sdiff_eq_sub hr] at h2
  rw [Finset.sum_sdiff_eq_sub (hq.trans hr), Finset.sum_sdiff_eq_sub hq]
  linarith

/-- Mass-average comparison, in dual form. If one velocity change exceeded
the bound, every projected momentum change would exceed the per-site
budget in the same direction. Internal impulses cancel in the sum. -/
theorem small_diameter (hμ : 0 < μ) (hm : ∀ i ∈ s, μ ≤ m i)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hb : Budget s I m v P E H)
    (diam : ∀ t ∈ I, ∀ i ∈ s, ∀ j ∈ s, ‖v i t - v j t‖ ≤ D * H) :
    ∀ i ∈ s, ∀ t ∈ I, ∀ u ∈ I, ‖v i t - v i u‖ ≤ (2 * D + E / μ) * H := by
  intro i hi t ht u hu
  wlog hut : u ≤ t generalizing t u
  · rw [norm_sub_rev]
    exact this u hu t ht (le_of_not_ge hut)
  by_contra! h
  obtain ⟨p, hp, hpi⟩ := exists_dual_vector'' ℝ (v i t - v i u)
  change p (v i t - v i u) = ‖v i t - v i u‖ at hpi
  have hsum := hb s (Finset.Subset.refl s) u hu t ht hut p hp
  simp only [Finset.sdiff_self, Finset.sum_empty, add_zero] at hsum
  apply hsum.not_gt
  apply Finset.sum_lt_sum_of_nonempty ⟨i, hi⟩
  intro j hj
  have h1 := (proj_le p hp _).trans (diam t ht i hi j hj)
  have h2 := (proj_le p hp _).trans (diam u hu j hj i hi)
  simp only [map_sub] at h1 h2 hpi
  have h4 : E / μ * H < p (v j t) - p (v j u) := by linarith
  have h5 := mul_lt_mul_of_pos_left h4 (hμ.trans_le (hm j hj))
  have h6 := mul_le_mul_of_nonneg_right (hm j hj) (show 0 ≤ E / μ * H by positivity)
  rw [← mul_assoc, mul_div_cancel₀ _ hμ.ne'] at h6
  linarith

omit [NormedSpace ℝ V] in
/-- If every interval up to the proposed first exit improves the bound,
there can be no exit. The sum of changes gives one continuous stopping
function, so this step requires no choice of a maximizing site. -/
theorem bootstrap {a K L : ℝ} (hI : I.OrdConnected) (ha : a ∈ I)
    (hv : ∀ i ∈ s, ContinuousOn (v i) I) (hl : s.card * K < L) (hk : 0 ≤ K)
    (improve : ∀ b ∈ I, (∀ i ∈ s, ∀ z ∈ [[a, b]], ‖v i z - v i a‖ ≤ L) →
      ∀ i ∈ s, ‖v i b - v i a‖ ≤ K) :
    ∀ i ∈ s, ∀ t ∈ I, ∀ u ∈ I, ‖v i t - v i u‖ ≤ 2 * K := by
  let w := fun z => ∑ i ∈ s, ‖v i z - v i a‖
  have hw : ContinuousOn w I :=
    continuousOn_finsetSum _ fun i hi => ((hv i hi).sub continuousOn_const).norm
  have one : ∀ i ∈ s, ∀ z, ‖v i z - v i a‖ ≤ w z :=
    fun i hi z => Finset.single_le_sum (f := fun j => ‖v j z - v j a‖)
      (fun _ _ => norm_nonneg _) hi
  have good : ∀ b ∈ I, w b < L := by
    intro b hb
    by_contra! bad
    have hw0 : w a < L := by
      simpa [w] using (lt_of_le_of_lt (by positivity : 0 ≤ (s.card : ℝ) * K) hl)
    obtain ⟨t, ht, he, hle⟩ := first_exit (hw.mono (hI.uIcc_subset ha hb)) hw0 bad
    have hit := improve t (hI.uIcc_subset ha hb ht)
      (fun i hi z hz => (one i hi z).trans (hle z hz))
    have hsum : w t ≤ s.card • K :=
      Finset.sum_le_card_nsmul _ (fun i => ‖v i t - v i a‖) K hit
    rw [nsmul_eq_mul, he] at hsum
    exact hl.not_ge hsum
  have from_a (b : ℝ) (hb : b ∈ I) := improve b hb (fun i hi z hz =>
    (one i hi z).trans (good z (hI.uIcc_subset ha hb hz)).le)
  intro i hi t ht u hu
  have h := norm_sub_le_norm_sub_add_norm_sub (v i t) (v i a) (v i u)
  rw [norm_sub_rev (v i a)] at h
  linarith [from_a t ht i hi, from_a u hu i hi]

/-- The gap loses at most twice the allowed change. -/
private theorem keep_gap {a z L : ℝ} (p : V →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1)
    {i j : ι} (hi : ‖v i z - v i a‖ ≤ L) (hj : ‖v j z - v j a‖ ≤ L)
    (gap : 2 * L + H ≤ p (v i a) - p (v j a)) :
    H ≤ p (v i z - v j z) := by
  rw [norm_sub_rev] at hi
  have h1 := (proj_le p hp _).trans hi
  have h2 := (proj_le p hp _).trans hj
  simp only [map_sub] at h1 h2 ⊢
  linarith

/-- Hypotheses of the finite induction. P i j t u bounds the impulse
on i from j between t and u, and H is the speed scale. -/
structure System (s : Finset ι) (I : Set ℝ) (m : ι → ℝ) (v : ι → ℝ → V)
    (P : ι → ι → ℝ → ℝ → ℝ) (μ B E H : ℝ) : Prop where
  interval : I.OrdConnected
  mass : ∀ i ∈ s, μ ≤ m i
  cont : ∀ i ∈ s, ContinuousOn (v i) I
  budget : Budget s I m v P E H
  passage : Passage s I v P B H

theorem System.restrict {N : ℕ} (sys : System s I m v P μ B E H)
    (hr : r ⊆ s) (hJ : J ⊆ I) (hconn : J.OrdConnected)
    (hn : s.card ≤ N) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (cross : ∀ i ∈ r, ∀ j ∈ s, j ∉ r →
      ∃ p : V →L[ℝ] ℝ, ‖p‖ ≤ 1 ∧ ∀ z ∈ J, H ≤ p (v i z - v j z)) :
    System r J m v P μ B (E + N * B) H where
  interval := hconn
  mass i hi := sys.mass i (hr hi)
  cont i hi := (sys.cont i (hr hi)).mono hJ
  budget := by
    apply sys.budget.restrict hr hJ hn hB hH
    intro i hi j hj hjr t ht u hu htu
    obtain ⟨p, hp, h⟩ := cross i hi j hj hjr
    exact sys.passage i (hr hi) j hj (by rintro rfl; contradiction) t (hJ ht) u (hJ hu) htu p hp
      (fun z hz => h z (hconn.uIcc_subset ht hu hz))
  passage i hi j hj hij t ht u hu :=
    sys.passage i (hr hi) j (hr hj) hij t (hJ ht) u (hJ hu)

/-- The large-diameter step uses just one gap, at a single epoch a.
The hypothesis on smaller systems already includes the extra allowance
for their cross impulses. -/
theorem large_diameter {a K L : ℝ} {n : ℕ}
    (sys : System s I m v P μ B E H) (hB : 0 ≤ B) (hH : 0 < H)
    (hn : s.card ≤ n + 1) (ha : a ∈ I) (hk : 0 ≤ K) (hl : s.card * K < L)
    (ih : ∀ (r : Finset ι) (J : Set ℝ), r.card ≤ n →
      System r J m v P μ B (E + ((n + 1 : ℕ) : ℝ) * B) H →
      ∀ i ∈ r, ∀ t ∈ J, ∀ u ∈ J, ‖v i t - v i u‖ ≤ K)
    {x y : ι} (hx : x ∈ s) (hy : y ∈ s)
    (big : s.card * (2 * L + H) < ‖v y a - v x a‖) :
    ∀ i ∈ s, ∀ t ∈ I, ∀ u ∈ I, ‖v i t - v i u‖ ≤ 2 * K := by
  obtain ⟨p, hp, hpv⟩ := exists_dual_vector'' ℝ (v y a - v x a)
  let f (i : ι) := p (v i a)
  have hl0 : 0 < L := lt_of_le_of_lt (by positivity) hl
  have hbig : s.card * (2 * L + H) < f y - f x := by
    change p (v y a - v x a) = ‖v y a - v x a‖ at hpv
    rw [map_sub] at hpv
    exact big.trans_eq hpv.symm
  obtain ⟨c, ⟨l, hl', hfl⟩, ⟨g, hg, hfg⟩, hgap⟩ :=
    gap_cut s f (2 * L + H) (by positivity) hx hy hbig
  apply bootstrap sys.interval ha sys.cont hl hk
  intro b hb stay i hi
  have step (r : Finset ι) (hr : r ⊂ s) (hir : i ∈ r)
      (sep : ∀ j ∈ r, ∀ k ∈ s, k ∉ r →
        ∃ q : V →L[ℝ] ℝ, ‖q‖ ≤ 1 ∧ 2 * L + H ≤ q (v j a) - q (v k a)) :
      ‖v i b - v i a‖ ≤ K := by
    have hc := Finset.card_lt_card hr
    refine ih r [[a, b]] (by omega) ?_ i hir b right_mem_uIcc a left_mem_uIcc
    apply sys.restrict hr.1 (sys.interval.uIcc_subset ha hb) ordConnected_uIcc hn hB hH.le
    intro j hj k hks hk
    obtain ⟨q, hq, hqv⟩ := sep j hj k hks hk
    exact ⟨q, hq, fun z hz =>
      keep_gap q hq (stay j (hr.1 hj) z hz) (stay k hks z hz) hqv⟩
  by_cases hfi : f i ≤ c
  · refine step (s.filter fun j => f j ≤ c) ⟨filter_subset _ _, ?_⟩
      (mem_filter.mpr ⟨hi, hfi⟩) ?_
    · exact fun h => hfg.not_ge (mem_filter.mp (h hg)).2
    · intro j hj k hks hk
      have hj' := (mem_filter.mp hj).2
      have hk' : c < f k := lt_of_not_ge (fun h => hk (mem_filter.mpr ⟨hks, h⟩))
      refine ⟨-p, by simpa using hp, ?_⟩
      change 2 * L + H ≤ -f j - -f k
      linarith [hgap k hks hk']
  · refine step (s.filter fun j => c < f j) ⟨filter_subset _ _, ?_⟩
      (mem_filter.mpr ⟨hi, lt_of_not_ge hfi⟩) ?_
    · exact fun h => hfl.not_gt (mem_filter.mp (h hl')).2
    · intro j hj k hks hk
      obtain ⟨hjs, hj'⟩ := mem_filter.mp hj
      have hk' : f k ≤ c := le_of_not_gt (fun h => hk (mem_filter.mpr ⟨hks, h⟩))
      refine ⟨p, hp, ?_⟩
      change 2 * L + H ≤ f j - f k
      linarith [hgap j hjs hj']

/-- Uniform bound in the speed scale H. The constant is chosen before
H, the interval, the masses and the motions. No upper mass bound enters. -/
theorem induction_bound.{u, w}
    (n : ℕ) (hμ : 0 < μ) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type u} {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {s : Finset ι} {I : Set ℝ} {m : ι → ℝ} {v : ι → ℝ → V}
      {P : ι → ι → ℝ → ℝ → ℝ} {H : ℝ}, s.card ≤ n → 0 < H →
      System s I m v P μ B E H →
      ∀ i ∈ s, ∀ t ∈ I, ∀ u ∈ I, ‖v i t - v i u‖ ≤ K * H := by
  induction n generalizing E with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro ι V _ _ s I m v P H hn _ _ i hi
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  | succ n ih =>
    let N := ((n+1 : ℕ) : ℝ)
    have hN : 0 ≤ N := by unfold N; positivity
    obtain ⟨K, hK, sub⟩ := ih (E := E + N * B) (by positivity)
    let L := N * K + 1
    let D := N * (2 * L + 1)
    have hL : 0 < L := by unfold L; positivity
    have hD : 0 ≤ D := by unfold D; positivity
    refine ⟨max (2 * K) (2 * D + E / μ), le_max_of_le_left (by positivity), ?_⟩
    intro ι V _ _ s I m v P H hn hH sys
    have hs : (s.card : ℝ) ≤ N := by unfold N; exact_mod_cast hn
    by_cases h : ∀ a ∈ I, ∀ i ∈ s, ∀ j ∈ s, ‖v i a - v j a‖ ≤ D * H
    · intro i hi t ht u hu
      exact (small_diameter hμ sys.mass hE hH.le sys.budget h i hi t ht u hu).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le)
    · push Not at h
      obtain ⟨a, ha, y, hy, x, hx, hbig⟩ := h
      have hL' : s.card * (K * H) < L * H := by
        rw [← mul_assoc]
        apply mul_lt_mul_of_pos_right _ hH
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs hK) (lt_add_one _)
      have hd' : s.card * (2 * (L * H) + H) < ‖v y a - v x a‖ := by
        apply lt_of_le_of_lt _ hbig
        calc
          _ ≤ N * (2 * (L * H) + H) :=
            mul_le_mul_of_nonneg_right hs (by positivity)
          _ = D * H := by unfold D; ring
      have res := large_diameter sys hB hH hn ha (by positivity) hL'
        (fun _ _ hn' => sub hn' hH) hx hy hd'
      intro i hi t ht u hu
      apply (res i hi t ht u hu).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le

section Power
open MeasureTheory

variable {a α C : ℝ}

/-- An antiderivative of α (a + |z|)^(-1-α), normalized at zero. -/
def cap (a α z : ℝ) : ℝ :=
  if 0 ≤ z then a ^ (-α) - (a + z) ^ (-α)
  else (a - z) ^ (-α) - a ^ (-α)

private theorem cap_right {z : ℝ} (hz : 0 ≤ z) :
    cap a α z = a ^ (-α) - (a + z) ^ (-α) := by simp [cap, hz]

private theorem cap_left {z : ℝ} (hz : z ≤ 0) :
    cap a α z = (a - z) ^ (-α) - a ^ (-α) := by
  rcases hz.eq_or_lt with rfl | h
  · simp [cap]
  · simp [cap, h.not_ge]

theorem cap_bound (ha : 0 < a) (hα : 0 < α) (z : ℝ) :
    |cap a α z| ≤ a ^ (-α) := by
  rcases le_total 0 z with hz | hz
  · rw [cap_right hz, abs_of_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)))]
    exact sub_le_self _ (by positivity)
  · rw [cap_left hz, abs_of_nonpos (sub_nonpos.mpr
      (Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)))]
    have : 0 ≤ (a - z) ^ (-α) := Real.rpow_nonneg (by linarith) _
    linarith

theorem cap_deriv (ha : 0 < a) (α z : ℝ) :
    HasDerivAt (cap a α) (α * (a + |z|) ^ (-1 - α)) z := by
  have hr (hz : 0 ≤ z) :
      HasDerivWithinAt (cap a α) (α * (a + |z|) ^ (-1 - α)) (Ici 0) z := by
    have h := (((hasDerivAt_id' z).const_add a).rpow_const (p := -α)
      (Or.inl (by dsimp; linarith))).const_sub (a ^ (-α))
    rw [abs_of_nonneg hz, show -1 - α = -α - 1 by ring]
    simp only [one_mul, neg_mul, neg_neg] at h
    exact h.hasDerivWithinAt.congr (fun _ hx => cap_right hx) (cap_right hz)
  have hl (hz : z ≤ 0) :
      HasDerivWithinAt (cap a α) (α * (a + |z|) ^ (-1 - α)) (Iic 0) z := by
    have h := (((hasDerivAt_id' z).const_sub a).rpow_const (p := -α)
      (Or.inl (by dsimp; linarith))).sub_const (a ^ (-α))
    rw [abs_of_nonpos hz, ← sub_eq_add_neg, show -1 - α = -α - 1 by ring]
    simp only [one_mul, neg_mul, neg_neg] at h
    exact h.hasDerivWithinAt.congr (fun _ hx => cap_left hx) (cap_left hz)
  rcases lt_trichotomy z 0 with h | rfl | h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · have h := (hl le_rfl).union (hr le_rfl)
    rwa [show Iic (0 : ℝ) ∪ Ici 0 = Set.univ from
      Set.eq_univ_of_forall fun x => le_total x 0, hasDerivWithinAt_univ] at h
  · exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

/-- Fast passage in physical units. This bounds even the integral of
the force majorant. Only the projected separation has to move monotonically.
The endpoint times need no differentiability hypotheses. -/
theorem cross_impulse {l r : ℝ} (hlr : l ≤ r)
    (ha : 0 < a) (hα : 0 < α) (hC : 0 ≤ C) (hH : 0 < H)
    {z w : ℝ → ℝ} {F : ℝ → ℝ} (hc : ContinuousOn z (Set.Icc l r))
    (hz : ∀ t ∈ Set.Ioo l r, HasDerivAt z (w t) t)
    (hw : ∀ t ∈ Set.Ioo l r, H ≤ w t)
    (hint : IntervalIntegrable F volume l r)
    (hf : ∀ t ∈ Set.Ioo l r, F t ≤ C * (a + |z t|) ^ (-1 - α)) :
    α * H * (∫ t in l..r, F t) ≤ 2 * C * a ^ (-α) := by
  let g := fun t => C * cap a α (z t)
  let g' := fun t => C * (α * (a + |z t|) ^ (-1 - α) * w t)
  have hg : ContinuousOn g (Set.Icc l r) :=
    continuousOn_const.mul ((show Continuous (cap a α) from
      continuous_iff_continuousAt.mpr fun _ => (cap_deriv ha _ _).continuousAt).comp_continuousOn hc)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo l r) : HasDerivAt g (g' t) t :=
    ((cap_deriv ha α (z t)).comp t (hz t ht)).const_mul C
  have hle (t : ℝ) (ht : t ∈ Set.Ioo l r) : α * H * F t ≤ g' t := by
    calc
      _ ≤ α * H * (C * (a + |z t|) ^ (-1 - α)) :=
        mul_le_mul_of_nonneg_left (hf t ht) (by positivity)
      _ = C * (α * (a + |z t|) ^ (-1 - α) * H) := by ring
      _ ≤ g' t := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hw t ht) (by positivity)) hC
  rw [← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hlr hg
    (fun t ht => (hd t ht).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mp
      (hint.const_mul (α * H))) hle).trans
  have hr := mul_le_mul_of_nonneg_left (abs_le.mp (cap_bound ha hα (z r))).2 hC
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp (cap_bound ha hα (z l))).1 hC
  unfold g
  linarith

/-- Integral of the scalar envelope over an ordered interval. -/
def allowance (A : ι → ι → ℝ → ℝ) (i j : ι) (l r : ℝ) : ℝ :=
  ∫ q in l..r, A i j q

/-- Local integrability on every compact subinterval of I. -/
def IntegrableBetween (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ u ∈ I, IntervalIntegrable f volume t u

variable {A : ι → ι → ℝ → ℝ} {F : ι → ι → ℝ → V} {x : ι → ℝ → V}

theorem power_passage (hI : I.OrdConnected)
    (ha : 0 < a) (hα : 0 < α) (hC : 0 ≤ C) (hH : 0 < H) (hscale : H * H = a ^ (-α))
    (hx : ∀ i ∈ s, ContinuousOn (x i) I)
    (dx : ∀ i ∈ s, ∀ t ∈ interior I, HasDerivAt (x i) (v i t) t)
    (hint : ∀ i ∈ s, ∀ j ∈ s, IntegrableBetween I (A i j))
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ t ∈ interior I,
      A i j t ≤ C * (a + ‖x i t - x j t‖) ^ (-1 - α)) :
    Passage s I v (allowance A) (2 * C / α) H := by
  intro i hi j hj hij l hl r hr hlr p hp speed
  let z (q : ℝ) := p (x i q - x j q)
  let w (q : ℝ) := p (v i q - v j q)
  have hcc : Set.Icc l r ⊆ I := hI.out hl hr
  have hoo : Set.Ioo l r ⊆ interior I :=
    interior_maximal (Set.Ioo_subset_Icc_self.trans hcc) isOpen_Ioo
  have hc : ContinuousOn z (Set.Icc l r) := p.continuous.comp_continuousOn
    (((hx i hi).sub (hx j hj)).mono hcc)
  have hd (q : ℝ) (hq : q ∈ Set.Ioo l r) : HasDerivAt z (w q) q :=
    p.hasFDerivAt.comp_hasDerivAt q
      ((dx i hi q (hoo hq)).sub (dx j hj q (hoo hq)))
  have hv (q : ℝ) (hq : q ∈ Set.Ioo l r) : H ≤ w q :=
    speed q (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hq))
  have hforce (q : ℝ) (hq : q ∈ Set.Ioo l r) :
      A i j q ≤ C * (a + |z q|) ^ (-1 - α) := by
    have hproj : |z q| ≤ ‖x i q - x j q‖ := by
      rw [← Real.norm_eq_abs]
      exact (p.le_of_opNorm_le hp _).trans (one_mul _).le
    exact (hf i hi j hj hij q (hoo hq)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add_right hproj a) (by linarith)) hC)
  apply le_of_mul_le_mul_left _ (show 0 < α * H by positivity)
  apply (cross_impulse hlr ha hα hC hH hc hd hv (hint i hi j hj l hl r hr) hforce).trans
  rw [← hscale]
  calc
    _ = (α * (2 * C / α)) * (H * H) := by rw [mul_div_cancel₀ _ hα.ne']
    _ ≤ α * H * (2 * C / α * H) := by
      apply le_of_eq
      ring

variable {G : ι → ℝ → V}

/-- Per-site allowance on the absolute external impulse. A common
bound on the sum over the sites is more than sufficient. -/
def External (s : Finset ι) (I : Set ℝ) (G : ι → ℝ → V) (E H : ℝ) : Prop :=
  ∀ i ∈ s, ∀ l ∈ I, ∀ r ∈ I, l ≤ r → (∫ t in l..r, ‖G i t‖) ≤ E * H

private theorem int_sum {l t : ℝ} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ r, IntervalIntegrable (f i) volume l t) :
    IntervalIntegrable (fun z => ∑ i ∈ r, f i z) volume l t := by
  have he : (fun z => ∑ i ∈ r, f i z) = ∑ i ∈ r, f i := by
    funext z
    rw [Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum r h

/-- Cancellation is pointwise, prior to integration. -/
private theorem boundary_sum (hr : r ⊆ s) (p : V →L[ℝ] ℝ) (hp : ‖p‖ ≤ 1)
    (f : ι → ι → V) (g : ι → V) (b : ι → ι → ℝ)
    (skew : ∀ i ∈ s, ∀ j ∈ s, f i j = -f j i)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖f i j‖ ≤ b i j) :
    ∑ i ∈ r, p (g i + ∑ j ∈ s, f i j) ≤
      ∑ i ∈ r, (‖g i‖ + ∑ j ∈ s \ r, b i j) := by
  have hc : ∑ i ∈ r, ∑ j ∈ r, p (f i j) = 0 := by
    have he : ∑ i ∈ r, ∑ j ∈ r, p (f i j) = -(∑ i ∈ r, ∑ j ∈ r, p (f i j)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [skew j (hr hj) i (hr hi), map_neg]
    linarith
  rw [← add_zero (∑ i ∈ r, (‖g i‖ + ∑ j ∈ s \ r, b i j)), ← hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [map_add, map_sum, ← Finset.sum_sdiff hr, ← add_assoc]
  refine add_le_add_left (add_le_add (proj_le p hp _) (Finset.sum_le_sum ?_)) _
  intro j hj
  obtain ⟨hjs, hjr⟩ := mem_sdiff.mp hj
  exact (proj_le p hp _).trans (hf i (hr hi) j hjs (by rintro rfl; contradiction))

/-- Newton's equations imply the subset budgets for any integrable
majorants. The forces themselves need no measurability assumption. -/
theorem budget_of_newton (hI : I.OrdConnected)
    (hv : ∀ i ∈ s, ContinuousOn (v i) I)
    (hint : ∀ i ∈ s, ∀ j ∈ s, IntegrableBetween I (A i j))
    (skew : ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ interior I, F i j t = -F j i t)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ t ∈ interior I, ‖F i j t‖ ≤ A i j t)
    (hg : ∀ i ∈ s, IntegrableBetween I (fun z => ‖G i z‖))
    (newton : ∀ i ∈ s, ∀ t ∈ interior I, HasDerivAt (fun z => m i • v i z)
      (G i t + ∑ j ∈ s, F i j t) t)
    (ext : External s I G E H) : Budget s I m v (allowance A) E H := by
  intro r hr l hl t ht hlt p hp
  have hcc : Set.Icc l t ⊆ I := hI.out hl ht
  have hoo : Set.Ioo l t ⊆ interior I :=
    interior_maximal (Set.Ioo_subset_Icc_self.trans hcc) isOpen_Ioo
  let M (z : ℝ) := ∑ i ∈ r, p (m i • v i z)
  let d (z : ℝ) := ∑ i ∈ r, p (G i z + ∑ j ∈ s, F i j z)
  let b (i : ι) (z : ℝ) := ‖G i z‖ + ∑ j ∈ s \ r, A i j z
  have hc : ContinuousOn M (Set.Icc l t) :=
    continuousOn_finsetSum _ fun i hi => p.continuous.comp_continuousOn
      (continuousOn_const.smul ((hv i (hr hi)).mono hcc))
  have hd (z : ℝ) (hz : z ∈ Set.Ioo l t) : HasDerivAt M (d z) z := by
    apply HasDerivAt.fun_sum (A := fun i q => p (m i • v i q))
    exact fun i hi => p.hasFDerivAt.comp_hasDerivAt z (newton i (hr hi) z (hoo hz))
  have hder (z : ℝ) (hz : z ∈ Set.Ioo l t) : d z ≤ ∑ i ∈ r, b i z :=
    boundary_sum hr p hp (fun i j => F i j z) (fun i => G i z) (fun i j => A i j z)
      (fun i hi j hj => skew i hi j hj z (hoo hz))
      (fun i hi j hj hij => hf i hi j hj hij z (hoo hz))
  have hpair (i : ι) (hi : i ∈ r) (j : ι) (hj : j ∈ s \ r) :=
    hint i (hr hi) j (mem_sdiff.mp hj).1 l hl t ht
  have hb (i : ι) (hi : i ∈ r) : IntervalIntegrable (b i) volume l t :=
    (hg i (hr hi) l hl t ht).add (int_sum (hpair i hi))
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hlt hc
    (fun z hz => (hd z hz).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt).mp (int_sum hb)) hder
  have he : (∑ i ∈ r, m i * (p (v i t) - p (v i l))) = M t - M l := by
    simp only [M, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  apply hle.trans
  rw [intervalIntegral.integral_finsetSum hb]
  refine Finset.sum_le_sum fun i hi => ?_
  unfold b allowance
  rw [intervalIntegral.integral_add (hg i (hr hi) l hl t ht) (int_sum (hpair i hi)),
      intervalIntegral.integral_finsetSum (hpair i hi)]
  exact add_le_add_left (ext i (hr hi) l hl t ht hlt) _

/-- Separated sites with arbitrary external forces of bounded absolute
impulse. The allowance E is in units of the speed scale a^(-α/2), as
in the scaled induction. The bound is independent of the time interval
and of a. The labels may belong to an infinite type. -/
theorem separated_sites_newton.{u, w}
    (n : ℕ) (hμ : 0 < μ) (hα : 0 < α) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type u} {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {s : Finset ι} {I : Set ℝ} {m : ι → ℝ} {x v : ι → ℝ → V}
      {F : ι → ι → ℝ → V} {G : ι → ℝ → V} {a : ℝ},
      s.card ≤ n → 0 < a → I.OrdConnected → (∀ i ∈ s, μ ≤ m i) →
      (∀ i ∈ s, ContinuousOn (x i) I) →
      (∀ i ∈ s, ContinuousOn (v i) I) →
      (∀ i ∈ s, ∀ t ∈ interior I, HasDerivAt (x i) (v i t) t) →
      (∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ interior I, F i j t = -F j i t) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ t ∈ interior I,
        ‖F i j t‖ ≤ C * (a + ‖x i t - x j t‖) ^ (-1 - α)) →
      (∀ i ∈ s, IntegrableBetween I (fun z => ‖G i z‖)) →
      (∀ i ∈ s, ∀ t ∈ interior I, HasDerivAt (fun z => m i • v i z)
        (G i t + ∑ j ∈ s, F i j t) t) →
      External s I G E (a ^ (-α / 2)) →
      ∀ i ∈ s, ∀ t ∈ I, ∀ u ∈ I, ‖v i t - v i u‖ ≤ K * a ^ (-α / 2) := by
  obtain ⟨K, hK, h⟩ := induction_bound.{u, w} n hμ (show 0 ≤ 2 * C / α by positivity) hE
  refine ⟨K, hK, ?_⟩
  intro ι V _ _ s I m x v F G a hn ha hI hm hx hv dx skew hf hg newton ext
  have hH : 0 < a ^ (-α / 2) := by positivity
  have hscale : a ^ (-α / 2) * a ^ (-α / 2) = a ^ (-α) := by
    rw [← Real.rpow_add ha, show -α / 2 + -α / 2 = -α by ring]
  let A (i j : ι) (t : ℝ) := C * (a + ‖x i t - x j t‖) ^ (-1 - α)
  have hint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : IntegrableBetween I (A i j) := by
    intro l hl r hr
    have hc : ContinuousOn (A i j) I :=
      continuousOn_const.mul ((continuousOn_const.add ((hx i hi).sub (hx j hj)).norm).rpow_const
        (fun t _ => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg ha (norm_nonneg _)))))
    exact (hc.mono (hI.uIcc_subset hl hr)).intervalIntegrable
  exact h hn hH ⟨hI, hm, hv, budget_of_newton hI hv hint skew hf hg newton ext,
    power_passage hI ha hα hC hH hscale hx dx hint (fun _ _ _ _ _ _ _ => le_rfl)⟩

/-- The unforced statement of the separated-sites lemma in Appendix A.
The diagonal force is zero by skew symmetry. No centrality, energy
identity or restriction α < 1 is needed here. -/
theorem separated_sites_unforced.{u, w}
    (n : ℕ) (hμ : 0 < μ) (hα : 0 < α) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type u} {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {s : Finset ι} {I : Set ℝ} {m : ι → ℝ} {x v : ι → ℝ → V}
      {F : ι → ι → ℝ → V} {a : ℝ}, s.card ≤ n → 0 < a → I.OrdConnected →
      (∀ i ∈ s, μ ≤ m i) →
      (∀ i ∈ s, ContinuousOn (x i) I) →
      (∀ i ∈ s, ContinuousOn (v i) I) →
      (∀ i ∈ s, ∀ t ∈ interior I, HasDerivAt (x i) (v i t) t) →
      (∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ interior I, F i j t = -F j i t) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ t ∈ interior I,
        ‖F i j t‖ ≤ C * (a + ‖x i t - x j t‖) ^ (-1 - α)) →
      (∀ i ∈ s, ∀ t ∈ interior I, HasDerivAt (fun z => m i • v i z)
        (∑ j ∈ s, F i j t) t) →
      ∀ i ∈ s, ∀ t ∈ I, ∀ u ∈ I, ‖v i t - v i u‖ ≤ K * a ^ (-α / 2) := by
  obtain ⟨K, hK, h⟩ := separated_sites_newton.{u, w} n hμ hα hC (E := 0) le_rfl
  refine ⟨K, hK, ?_⟩
  intro ι V _ _ s I m x v F a hn ha hI hm hx hv dx skew hf newton
  refine h (G := fun _ _ => 0) hn ha hI hm hx hv dx skew hf ?_ ?_ ?_
  · exact fun _ _ _ _ _ _ => intervalIntegrable_const
  · simpa only [zero_add] using newton
  · intro i hi l hl r hr _
    simp

end Power

end Planar.Sites

end
