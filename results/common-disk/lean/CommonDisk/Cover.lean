import Mathlib

/-!
The cases behind Table 1. If no three points of a finite set `P` are collinear and no four lie on a
circle, then what an open disk contains of `P` is what lies inside some circle through three points
of `P`, together with some of those three.
-/

namespace CommonDisk

open Finset

/-- A finite system of inequalities `0 ≤ L p x + e p` whose linear parts have no common zero but `0`
has, if it has a solution, one at which the linear parts of the tight inequalities have no common
zero but `0`. -/
lemma exists_tight {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Finset ι) (L : ι → E →ₗ[ℝ] ℝ) (e : ι → ℝ)
    (hL : ∀ d : E, d ≠ 0 → ∃ p ∈ P, L p d ≠ 0) (x₀ : E) (h₀ : ∀ p ∈ P, 0 ≤ L p x₀ + e p) :
    ∃ x : E, (∀ p ∈ P, 0 ≤ L p x + e p) ∧
      ∀ d : E, d ≠ 0 → ∃ p ∈ P, L p x + e p = 0 ∧ L p d ≠ 0 := by
  classical
  induction hn : #{p ∈ P | L p x₀ + e p ≠ 0} using Nat.strong_induction_on generalizing x₀ with
  | _ n ih =>
  by_contra hcon
  have hcon' := hcon
  push Not at hcon'
  obtain ⟨d, hd, hact⟩ := hcon' x₀ h₀
  -- after a change of sign, some linear part is negative at `d`
  obtain ⟨d, hact, q, hq, hqd⟩ : ∃ d : E, (∀ p ∈ P, L p x₀ + e p = 0 → L p d = 0) ∧
      ∃ q ∈ P, L q d < 0 := by
    obtain ⟨q, hq, hqd⟩ := hL d hd
    rcases lt_or_gt_of_ne hqd with h | h
    · exact ⟨d, hact, q, hq, h⟩
    · exact ⟨-d, fun p hp h0 => by rw [map_neg, hact p hp h0, neg_zero], q, hq, by
        rw [map_neg]; linarith⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_image {p ∈ P | L p d < 0}
    (fun p => (L p x₀ + e p) / (-L p d)) ⟨q, mem_filter.2 ⟨hq, hqd⟩⟩
  obtain ⟨hmP, hmd⟩ := mem_filter.1 hm
  obtain ⟨t, ht⟩ : ∃ t, t = (L m x₀ + e m) / (-L m d) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg (h₀ m hmP) (by linarith)
  have hval : ∀ p, L p (x₀ + t • d) + e p = L p x₀ + e p + t * L p d := fun p => by
    rw [map_add, map_smul, smul_eq_mul]; ring
  have hfeas : ∀ p ∈ P, 0 ≤ L p (x₀ + t • d) + e p := by
    intro p hp
    rw [hval]
    rcases lt_or_ge (L p d) 0 with h | h
    · have h1 : t ≤ (L p x₀ + e p) / (-L p d) := ht ▸ hmin p (mem_filter.2 ⟨hp, h⟩)
      have := (le_div_iff₀ (by linarith)).1 h1
      linarith
    · have h1 := h₀ p hp
      have h2 := mul_nonneg ht0 h
      linarith
  have hmt : L m (x₀ + t • d) + e m = 0 := by
    have h1 : t * (-L m d) = L m x₀ + e m := by
      rw [ht, div_mul_cancel₀ _ (by linarith : -L m d > 0).ne']
    rw [hval]; linarith
  refine hcon (ih _ ?_ (x₀ + t • d) hfeas rfl)
  rw [← hn]
  refine card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
  · obtain ⟨hpP, hp0⟩ := mem_filter.1 hp
    refine mem_filter.2 ⟨hpP, fun h0 => hp0 ?_⟩
    rw [hval, h0, hact p hpP h0, mul_zero, add_zero]
  · have : m ∈ ({p ∈ P | L p x₀ + e p ≠ 0} : Finset ι) :=
      mem_filter.2 ⟨hmP, fun h0 => hmd.ne (hact m hmP h0)⟩
    exact (mem_filter.1 (hsub this)).2 hmt

/-- The linear part of `|z|² + u Re z + v Im z + w` as a function of `(u, v, w)`. -/
noncomputable def row (z : ℂ) : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ where
  toFun x := z.re * x.1 + z.im * x.2.1 + x.2.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

lemma row_apply (z : ℂ) (x : ℝ × ℝ × ℝ) : row z x = z.re * x.1 + z.im * x.2.1 + x.2.2 := rfl

lemma dist_sq_eq (z c : ℂ) : dist z c ^ 2 = (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Let `P` have at least three points, no three on a line and no four on a circle. Every set that an
open disk cuts out of `P` consists of the points of `P` inside a circle through three points of `P`,
together with some of those three. -/
theorem disk_cut {P : Finset ℂ} (h3 : 3 ≤ #P)
    (hcol : ∀ a ∈ P, ∀ b ∈ P, ∀ d ∈ P, a ≠ b → a ≠ d → b ≠ d →
      (b.re - a.re) * (d.im - a.im) - (b.im - a.im) * (d.re - a.re) ≠ 0)
    (hcyc : ∀ (c : ℂ) (r : ℝ), #{z ∈ P | dist z c = r} ≤ 3) (c : ℂ) (ρ : ℝ) :
    ∃ a ∈ P, ∃ b ∈ P, ∃ d ∈ P, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      ∃ (c' : ℂ) (r : ℝ), dist a c' = r ∧ dist b c' = r ∧ dist d c' = r ∧
        ∀ z ∈ P, z ≠ a → z ≠ b → z ≠ d → (z ∈ Metric.ball c ρ ↔ dist z c' < r) := by
  classical
  let s : ℂ → ℝ := fun z => if z ∈ Metric.ball c ρ then -1 else 1
  have hs : ∀ z, s z ≠ 0 := fun z => by simp only [s]; split_ifs <;> norm_num
  let L : ℂ → ℝ × ℝ × ℝ →ₗ[ℝ] ℝ := fun z => s z • row z
  let e : ℂ → ℝ := fun z => s z * (z.re ^ 2 + z.im ^ 2)
  have hLd : ∀ z x, L z x = s z * row z x := fun z x => rfl
  -- the rows have no common zero
  have hL : ∀ x : ℝ × ℝ × ℝ, x ≠ 0 → ∃ p ∈ P, L p x ≠ 0 := by
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h3
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := card_eq_three.1 hTc
    have ha : a ∈ P := hT (by simp)
    have hb : b ∈ P := hT (by simp)
    have hd : d ∈ P := hT (by simp)
    have hD := hcol a ha b hb d hd hab had hbd
    intro x hx
    by_contra h
    push Not at h
    have key : ∀ p ∈ P, p.re * x.1 + p.im * x.2.1 + x.2.2 = 0 := fun p hp => by
      have := h p hp
      rw [hLd, row_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (hs p)
    have ea := key a ha
    have eb := key b hb
    have ed := key d hd
    have h1 : x.1 = 0 := by
      have : ((b.re - a.re) * (d.im - a.im) - (b.im - a.im) * (d.re - a.re)) * x.1 = 0 := by
        linear_combination (d.im - a.im) * (eb - ea) - (b.im - a.im) * (ed - ea)
      exact (mul_eq_zero.1 this).resolve_left hD
    have h2 : x.2.1 = 0 := by
      have : ((b.re - a.re) * (d.im - a.im) - (b.im - a.im) * (d.re - a.re)) * x.2.1 = 0 := by
        linear_combination (b.re - a.re) * (ed - ea) - (d.re - a.re) * (eb - ea)
      exact (mul_eq_zero.1 this).resolve_left hD
    have h4 : x.2.2 = 0 := by rw [h1, h2] at ea; linarith
    exact hx (Prod.ext h1 (Prod.ext h2 h4))
  -- the disk itself gives a solution
  have h₀ : ∀ p ∈ P, 0 ≤ L p (-2 * c.re, -2 * c.im, c.re ^ 2 + c.im ^ 2 - max ρ 0 ^ 2) + e p := by
    intro p _
    have hd := dist_sq_eq p c
    have : L p (-2 * c.re, -2 * c.im, c.re ^ 2 + c.im ^ 2 - max ρ 0 ^ 2) + e p
        = s p * (dist p c ^ 2 - max ρ 0 ^ 2) := by
      rw [hLd, row_apply, hd]; simp only [e]; ring
    rw [this]
    by_cases hp : p ∈ Metric.ball c ρ
    · have h1 : dist p c < ρ := hp
      have h2 : dist p c ≤ max ρ 0 := h1.le.trans (le_max_left _ _)
      have : dist p c ^ 2 ≤ max ρ 0 ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
      simp only [s, ite_eq_left hp]; linarith
    · have h1 : ρ ≤ dist p c := not_lt.1 hp
      have h2 : max ρ 0 ≤ dist p c := max_le h1 dist_nonneg
      have : max ρ 0 ^ 2 ≤ dist p c ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h2 2
      simp only [s, ite_eq_right hp]; linarith
  obtain ⟨x, hx, htight⟩ := exists_tight P L e hL _ h₀
  -- the circle given by `x`
  let c' : ℂ := ⟨-x.1 / 2, -x.2.1 / 2⟩
  let R : ℝ := c'.re ^ 2 + c'.im ^ 2 - x.2.2
  have hval : ∀ z, L z x + e z = s z * (dist z c' ^ 2 - R) := fun z => by
    rw [hLd, row_apply, dist_sq_eq]; simp only [e, R, c']; ring
  let A : Finset ℂ := {z ∈ P | L z x + e z = 0}
  have hA : ∀ z ∈ A, dist z c' = √R := fun z hz => by
    have h := (mem_filter.1 hz).2
    rw [hval] at h
    have : dist z c' ^ 2 = R := by linarith [(mul_eq_zero.1 h).resolve_left (hs z)]
    rw [← this, Real.sqrt_sq dist_nonneg]
  have hA3 : #A ≤ 3 := (card_le_card fun z hz =>
    mem_filter.2 ⟨(mem_filter.1 hz).1, hA z hz⟩).trans (hcyc c' √R)
  have hA2 : ¬ #A ≤ 2 := fun h => by
    obtain ⟨B, hAB, hBP, hB⟩ := exists_subsuperset_card_eq (filter_subset _ P : A ⊆ P) h (by omega)
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hB
    obtain ⟨z, hz, hz0, hzd⟩ := htight
      (p.im - q.im, q.re - p.re, p.re * q.im - q.re * p.im) (fun h0 => hpq (by
        have h1 : p.im - q.im = 0 := congrArg Prod.fst h0
        have h2 : q.re - p.re = 0 := congrArg (fun y => y.2.1) h0
        exact Complex.ext (by linarith) (by linarith)))
    apply hzd
    rw [hLd, row_apply]
    have : z ∈ ({p, q} : Finset ℂ) := hAB (mem_filter.2 ⟨hz, hz0⟩)
    rcases mem_insert.1 this with rfl | h
    · ring
    · rw [mem_singleton.1 h]; ring
  obtain ⟨a, b, d, hab, had, hbd, hAe⟩ := card_eq_three.1 (by omega : #A = 3)
  have ha : a ∈ A := by rw [hAe]; simp
  have hb : b ∈ A := by rw [hAe]; simp
  have hd : d ∈ A := by rw [hAe]; simp
  refine ⟨a, (mem_filter.1 ha).1, b, (mem_filter.1 hb).1, d, (mem_filter.1 hd).1, hab, had, hbd,
    c', √R, hA a ha, hA b hb, hA d hd, fun z hz hza hzb hzd => ?_⟩
  have hne : L z x + e z ≠ 0 := fun h0 => by
    have : z ∈ A := mem_filter.2 ⟨hz, h0⟩
    rw [hAe] at this
    simp [hza, hzb, hzd] at this
  have hpos : 0 < s z * (dist z c' ^ 2 - R) := by
    rw [← hval]; exact lt_of_le_of_ne (hx z hz) (Ne.symm hne)
  rw [Real.lt_sqrt dist_nonneg]
  by_cases hzc : z ∈ Metric.ball c ρ
  · simp only [s, ite_eq_left hzc] at hpos
    exact ⟨fun _ => by linarith, fun _ => hzc⟩
  · simp only [s, ite_eq_right hzc] at hpos
    exact ⟨fun h => absurd h hzc, fun h => by linarith⟩

/-- info: 'CommonDisk.disk_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms disk_cut

end CommonDisk
