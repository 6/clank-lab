import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The window count on one affine piece of the derivative valuation.

On integral depths where the derivative's Gauss valuation `Φ` is affine with
slope `q`, every minimizing index `k` of the primitive's coefficient lines at
an interior depth satisfies `|k - q| ≤ v_p(k)`. Indices `q ± d` with
`p^d ∣ q ± d` are separated like a tower, so at most `2 * chainCount` of them
lie in `[-M, M]`, where `chainCount` counts `1, 1 + p, 1 + p + p^(1+p), …`
up to `log_p M`. -/

namespace LocalFewnomial.Window

/-- The number of terms `a, a + p^a, …` that do not exceed `L`. -/
def chainCount (p L a : ℕ) : ℕ :=
  if h : L < a then 0 else 1 + chainCount p L (a + max (p ^ a) 1)
termination_by L + 1 - a
decreasing_by
  have : 1 ≤ max (p ^ a) 1 := le_max_right _ _
  omega

theorem chainCount_of_lt {p L a : ℕ} (h : L < a) : chainCount p L a = 0 := by
  rw [chainCount]; simp [h]

theorem chainCount_of_le {p L a : ℕ} (hp : 0 < p) (h : a ≤ L) :
    chainCount p L a = 1 + chainCount p L (a + p ^ a) := by
  rw [chainCount]; simp [not_lt.mpr h, max_eq_left (Nat.one_le_pow _ _ hp)]

/-- A set of depths in `[a, L]` whose consecutive members `d < d'` satisfy
`d + p^d ≤ d'` has at most `chainCount p L a` elements. -/
theorem card_le_chainCount (p L : ℕ) (hp : 0 < p) (a : ℕ) (S : Finset ℕ)
    (hS : ∀ d ∈ S, a ≤ d ∧ d ≤ L)
    (hgap : ∀ d ∈ S, ∀ d' ∈ S, d < d' → d + p ^ d ≤ d') :
    S.card ≤ chainCount p L a := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hpa : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp
    have hd0 := hS (S.min' hne) (S.min'_mem hne)
    have haL : a ≤ L := hd0.1.trans hd0.2
    rw [chainCount_of_le hp haL]
    have hrest : (S.erase (S.min' hne)).card ≤ chainCount p L (a + p ^ a) := by
      apply card_le_chainCount p L hp (a + p ^ a) (S.erase (S.min' hne))
      · intro d hd
        have hdS := Finset.mem_of_mem_erase hd
        have hne' := Finset.ne_of_mem_erase hd
        have hlt : S.min' hne < d := lt_of_le_of_ne (S.min'_le d hdS) (Ne.symm hne')
        have hg := hgap _ (S.min'_mem hne) d hdS hlt
        have hmono : p ^ a ≤ p ^ S.min' hne := Nat.pow_le_pow_right hp hd0.1
        exact ⟨by omega, (hS d hdS).2⟩
      · intro d hd d' hd' hlt
        exact hgap d (Finset.mem_of_mem_erase hd) d' (Finset.mem_of_mem_erase hd') hlt
    have := Finset.card_erase_add_one (S.min'_mem hne)
    omega
termination_by L + 1 - a
decreasing_by
  all_goals
    have : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp
    omega

/-- Two depths `d < d'` with `p^d ∣ x`, `p^d' ∣ y` and `|y - x| = d' - d`
are separated by at least `p^d`. -/
theorem gap_of_dvd {p : ℕ} {x y : ℤ} {d d' : ℕ} (hlt : d < d')
    (hx : (p : ℤ) ^ d ∣ x) (hy : (p : ℤ) ^ d' ∣ y)
    (hxy : y - x = (d' : ℤ) - d ∨ x - y = (d' : ℤ) - d) : d + p ^ d ≤ d' := by
  have hy' : (p : ℤ) ^ d ∣ y := (pow_dvd_pow (p : ℤ) hlt.le).trans hy
  have hpos : (0 : ℤ) < (d' : ℤ) - d := by omega
  have hdvd : (p : ℤ) ^ d ∣ (d' : ℤ) - d := by
    rcases hxy with h | h
    · rw [← h]; exact dvd_sub hy' hx
    · rw [← h]; exact dvd_sub hx hy'
  have hle := Int.le_of_dvd hpos hdvd
  have hcast : ((p ^ d : ℕ) : ℤ) = (p : ℤ) ^ d := by push_cast; rfl
  omega

/-- The integers `k ≠ 0, q` in `[-M, M]` with `|k - q| ≤ v_p(k)`. -/
def windowSet (p M : ℕ) (q : ℤ) : Finset ℤ :=
  (Finset.Icc (-(M : ℤ)) M).filter fun k => k ≠ 0 ∧ k ≠ q ∧ (k - q).natAbs ≤ padicValInt p k

private theorem pow_dvd_of_le_val {p : ℕ} {k : ℤ} {d : ℕ} (h : d ≤ padicValInt p k) :
    (p : ℤ) ^ d ∣ k :=
  (pow_dvd_pow (p : ℤ) h).trans (padicValInt_dvd k)

private theorem val_le_log {p M : ℕ} [Fact p.Prime] {k : ℤ} (hk : k ∈ Finset.Icc (-(M : ℤ)) M) :
    padicValInt p k ≤ Nat.log p M := by
  have hb := Finset.mem_Icc.mp hk
  have habs : k.natAbs ≤ M := by omega
  exact (padicValNat_le_nat_log (p := p) k.natAbs).trans (Nat.log_mono_right habs)

/-- One side of the window set embeds into a tower-separated set of depths. -/
private theorem side_card {p M : ℕ} [hp : Fact p.Prime] (q : ℤ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((windowSet p M q).filter fun k => 0 < σ * (k - q)).card ≤
      chainCount p (Nat.log p M) 1 := by
  have hp0 : 0 < p := hp.out.pos
  let A := (windowSet p M q).filter fun k => 0 < σ * (k - q)
  let f : ℤ → ℕ := fun k => (σ * (k - q)).toNat
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hinj : Set.InjOn f A := by
    intro k hk k' hk' he
    have h1 := (Finset.mem_filter.mp hk).2
    have h2 := (Finset.mem_filter.mp hk').2
    have he' : σ * (k - q) = σ * (k' - q) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) he
      simp only [f] at this
      rwa [Int.toNat_of_nonneg h1.le, Int.toNat_of_nonneg h2.le] at this
    have := congrArg (fun z => σ * z) he'
    simp only [← mul_assoc, hσsq, one_mul] at this
    linarith
  have hdepth (k : ℤ) (hk : k ∈ A) :
      (f k : ℤ) = σ * (k - q) ∧ 1 ≤ f k ∧ f k ≤ padicValInt p k ∧ f k ≤ Nat.log p M := by
    obtain ⟨hw, hpos⟩ := Finset.mem_filter.mp hk
    obtain ⟨hI, -, -, hv⟩ := Finset.mem_filter.mp hw
    have hcast : (f k : ℤ) = σ * (k - q) := Int.toNat_of_nonneg hpos.le
    have habs : f k = (k - q).natAbs := by
      have : ((k - q).natAbs : ℤ) = σ * (k - q) := by
        rcases hσ with rfl | rfl
        · rw [one_mul]; omega
        · omega
      omega
    exact ⟨hcast, by omega, habs ▸ hv, (habs ▸ hv).trans (val_le_log hI)⟩
  calc
    A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ chainCount p (Nat.log p M) 1 := by
      apply card_le_chainCount p _ hp0 1
      · intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        exact ⟨(hdepth k hk).2.1, (hdepth k hk).2.2.2⟩
      · intro d hd d' hd' hlt
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hd'
        obtain ⟨hc, -, hv, -⟩ := hdepth k hk
        obtain ⟨hc', -, hv', -⟩ := hdepth k' hk'
        apply gap_of_dvd hlt (pow_dvd_of_le_val hv) (pow_dvd_of_le_val hv')
        rcases hσ with rfl | rfl
        · left; rw [hc, hc']; ring
        · right; rw [hc, hc']; ring

/-- At most `2 * chainCount p (log_p M) 1` integers satisfy the window inequality
around `q` without being `q`. -/
theorem windowSet_card (p M : ℕ) [Fact p.Prime] (q : ℤ) :
    (windowSet p M q).card ≤ 2 * chainCount p (Nat.log p M) 1 := by
  have hsplit : windowSet p M q ⊆
      ((windowSet p M q).filter fun k => 0 < 1 * (k - q)) ∪
        ((windowSet p M q).filter fun k => 0 < -1 * (k - q)) := by
    intro k hk
    have hkq := (Finset.mem_filter.mp hk).2.2.1
    rcases lt_or_gt_of_ne hkq with h | h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, by linarith⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, by linarith⟩)
  calc
    _ ≤ _ := Finset.card_le_card hsplit
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := add_le_add (side_card q 1 (Or.inl rfl)) (side_card q (-1) (Or.inr rfl))
    _ = _ := by ring

/-- The window inequality. If `Φ` lies below every derivative line
`c k + v k + k s` at `t - 1` and `t + 1`, has slope `q` on both sides of `t`, and
the primitive's minimum at `t` lies below `Φ t`, then every primitive minimizer
`k` at `t` satisfies `|k - q| ≤ v k`. -/
theorem window (c v Φ : ℤ → ℤ) (q t k m : ℤ)
    (hL : Φ (t - 1) ≤ c k + v k + k * (t - 1)) (hR : Φ (t + 1) ≤ c k + v k + k * (t + 1))
    (haffL : Φ t - Φ (t - 1) = q) (haffR : Φ (t + 1) - Φ t = q)
    (hband : m ≤ Φ t) (hk : c k + k * t = m) : |k - q| ≤ v k := by
  rw [abs_le]
  constructor <;> nlinarith

/-- Minimizing slopes decrease weakly as the depth increases. -/
theorem minimizer_antitone (c : ℤ → ℤ) {k k' t t' : ℤ} (htt : t < t')
    (hk : c k + k * t ≤ c k' + k' * t) (hk' : c k' + k' * t' ≤ c k + k * t') : k' ≤ k := by
  by_contra h
  push Not at h
  have := mul_pos (sub_pos.mpr h) (sub_pos.mpr htt)
  nlinarith

/-- Depths with two distinct minimizing lines, all taken from a set `F`, number
at most `|F| - 1`. -/
theorem corner_card (K F T : Finset ℤ) (c : ℤ → ℤ)
    (hcorner : ∀ t ∈ T, ∃ k ∈ F, ∃ k' ∈ F, k < k' ∧
      (∀ j ∈ K, c k + k * t ≤ c j + j * t) ∧ (∀ j ∈ K, c k' + k' * t ≤ c j + j * t))
    (hFK : F ⊆ K) : T.card ≤ F.card - 1 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  choose! lo hlo hi hhi hlt hmlo hmhi using hcorner
  have hFne : F.Nonempty := ⟨hi hT.choose, hhi _ hT.choose_spec⟩
  have hanti : ∀ t ∈ T, ∀ t' ∈ T, t < t' → hi t' < hi t := by
    intro t ht t' ht' htt
    have h1 : hi t' ≤ lo t :=
      minimizer_antitone c htt (hmlo t ht _ (hFK (hhi t' ht'))) (hmhi t' ht' _ (hFK (hlo t ht)))
    exact lt_of_le_of_lt h1 (hlt t ht)
  have hinj : Set.InjOn hi T := by
    intro t ht t' ht' he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hanti t ht t' ht' h).ne' he
    · exact (hanti t' ht' t ht h).ne he
  have himg : T.image hi ⊆ F.erase (F.min' hFne) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_erase.mpr ⟨?_, hhi t ht⟩
    have := F.min'_le (lo t) (hlo t ht)
    exact (lt_of_le_of_lt this (hlt t ht)).ne'
  calc
    T.card = (T.image hi).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (F.erase (F.min' hFne)).card := Finset.card_le_card himg
    _ = F.card - 1 := Finset.card_erase_of_mem (F.min'_mem hFne)

/-- The per-piece count. Coefficient lines `c k + k t` are indexed by nonzero
`k ∈ [-M, M]`. On the integral depths `[lo, hi]`, `Φ` has constant slope `q`,
lies below every derivative line `c k + v_p(k) + k t`, and lies above the
primitive minimum. Interior depths with two distinct minimizing primitive lines
number at most `2 * chainCount p (log_p M) 1`. -/
theorem interior_corner_card (p M : ℕ) [Fact p.Prime] (K : Finset ℤ)
    (hK : ∀ k ∈ K, k ∈ Finset.Icc (-(M : ℤ)) M ∧ k ≠ 0)
    (c Φ : ℤ → ℤ) (lo hi q : ℤ)
    (hderiv : ∀ s, lo ≤ s → s ≤ hi → ∀ k ∈ K, Φ s ≤ c k + padicValInt p k + k * s)
    (haff : ∀ s, lo ≤ s → s < hi → Φ (s + 1) - Φ s = q)
    (hband : ∀ s, lo ≤ s → s ≤ hi → ∃ j ∈ K, c j + j * s ≤ Φ s)
    (T : Finset ℤ)
    (hT : ∀ t ∈ T, lo < t ∧ t < hi ∧ ∃ k ∈ K, ∃ k' ∈ K, k < k' ∧
      (∀ j ∈ K, c k + k * t ≤ c j + j * t) ∧ (∀ j ∈ K, c k' + k' * t ≤ c j + j * t)) :
    T.card ≤ 2 * chainCount p (Nat.log p M) 1 := by
  classical
  let F := K.filter fun k => (k - q).natAbs ≤ padicValInt p k
  have hwin : ∀ t, lo < t → t < hi → ∀ k ∈ K, (∀ j ∈ K, c k + k * t ≤ c j + j * t) → k ∈ F := by
    intro t hlo hhi k hk hmin
    obtain ⟨j, hj, hjΦ⟩ := hband t hlo.le hhi.le
    have hw := window c (fun k => (padicValInt p k : ℤ)) Φ q t k (c k + k * t)
      (hderiv (t - 1) (by omega) (by omega) k hk) (by
        have := hderiv (t + 1) (by omega) (by omega) k hk; simpa using this)
      (by have := haff (t - 1) (by omega) (by omega); simpa using this)
      (haff t hlo.le hhi) ((hmin j hj).trans hjΦ) rfl
    refine Finset.mem_filter.mpr ⟨hk, ?_⟩
    have : ((k - q).natAbs : ℤ) = |k - q| := Int.natCast_natAbs _
    omega
  have hcard := corner_card K F T c (by
    intro t ht
    obtain ⟨hlo, hhi, k, hk, k', hk', hlt, hmk, hmk'⟩ := hT t ht
    exact ⟨k, hwin t hlo hhi k hk hmk, k', hwin t hlo hhi k' hk' hmk', hlt, hmk, hmk'⟩)
    (Finset.filter_subset _ _)
  have hFsub : F ⊆ insert q (windowSet p M q) := by
    intro k hk
    obtain ⟨hkK, hv⟩ := Finset.mem_filter.mp hk
    by_cases hkq : k = q
    · exact hkq ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(hK k hkK).1, (hK k hkK).2, hkq, hv⟩)
  have hF := (Finset.card_le_card hFsub).trans (Finset.card_insert_le _ _)
  have hW := windowSet_card p M q
  omega

/-- Below `1 + p` the chain has one term, and below `1 + p + p^(1+p)` two. -/
theorem chainCount_one_le_one {p L : ℕ} (hp : 0 < p) (hL : L < 1 + p) :
    chainCount p L 1 ≤ 1 := by
  by_cases h1 : L < 1
  · rw [chainCount_of_lt h1]; omega
  · rw [chainCount_of_le hp (by omega), pow_one, chainCount_of_lt (by omega)]

theorem chainCount_one_le_two {p L : ℕ} (hp : 0 < p) (hL : L < 1 + p + p ^ (1 + p)) :
    chainCount p L 1 ≤ 2 := by
  by_cases h1 : L < 1
  · rw [chainCount_of_lt h1]; omega
  · rw [chainCount_of_le hp (by omega), pow_one]
    by_cases h2 : L < 1 + p
    · rw [chainCount_of_lt h2]; omega
    · rw [chainCount_of_le hp (by omega), chainCount_of_lt (by omega)]

end LocalFewnomial.Window
