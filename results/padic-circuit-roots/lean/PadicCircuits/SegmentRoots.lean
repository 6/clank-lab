import PadicCircuits.AnnulusContact
import PadicCircuits.DepthCount
import Mathlib.LinearAlgebra.Vandermonde

/-! Occupied integral depths on an annulus with a fixed affine derivative band. -/

namespace LocalFewnomial

variable {p m : ℕ} [Fact p.Prime]

/-- Positive powers use the outside centers, and negative powers the inside centers. -/
def signedDegree (j : Bool × ℕ) : ℤ :=
  if j.1 then ((j.2 + 1 : ℕ) : ℤ) else -((j.2 + 1 : ℕ) : ℤ)

private theorem signedDegree_ne_zero (j : Bool × ℕ) : signedDegree j ≠ 0 := by
  rcases j with ⟨b, k⟩
  cases b <;> simp [signedDegree] <;> omega

theorem signedDegree_injective : Function.Injective signedDegree := by
  rintro ⟨a, i⟩ ⟨b, k⟩ he
  cases a <;> cases b <;> simp [signedDegree] at he ⊢ <;> omega

/-- Multiplying the fixed inside nodes by the inverse parameter and the outside
nodes by the parameter describes both sides of a normalized circuit product. -/
noncomputable def annularIncrements (v : Bool × Fin m → ℚ_[p]) (w : ℚ_[p])
    (i : Bool × Fin m) : ℚ_[p] := v i * (if i.1 then w else w⁻¹)

theorem sideMoment_annular (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (w : ℚ_[p]) (j : Bool × ℕ) :
    sideMoment (annularIncrements v w) e j = sideMoment v e j * w ^ signedDegree j := by
  rcases j with ⟨b, k⟩
  let a := if b then w else w⁻¹
  have hs : a ^ (k + 1) = w ^ signedDegree (b, k) := by
    cases b
    · change (w⁻¹) ^ (k + 1) = w ^ (-((k + 1 : ℕ) : ℤ))
      rw [zpow_neg, zpow_natCast, inv_pow]
    · change w ^ (k + 1) = w ^ ((k + 1 : ℕ) : ℤ)
      rw [zpow_natCast]
  unfold sideMoment
  change (∑ i : Fin m, (e (b, i) : ℚ_[p]) * (v (b, i) * a) ^ (k + 1)) / _ = _
  simp only [mul_pow, ← mul_assoc, ← Finset.sum_mul, hs]
  ring

/-- The set of nonvanishing signed coefficients from degrees 1 through 2m on each side. -/
noncomputable def activeMoments (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) :
    Finset (Bool × ℕ) := by
  classical
  exact ((Finset.univ : Finset Bool) ×ˢ Finset.range (2 * m)).filter (sideMoment v e · ≠ 0)

theorem mem_active (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) (j : Bool × ℕ) :
    j ∈ activeMoments v e ↔ j.2 < 2 * m ∧ sideMoment v e j ≠ 0 := by
  classical
  simp [activeMoments]

/-- Distinct nonzero nodes carrying nonzero weight have a nonzero power sum
among the first m positive degrees. Slots of zero weight or node may repeat. -/
theorem exists_nonzero_initial_power {K : Type*} [Field K] (u a : Fin m → K)
    (hd : Set.InjOn u {i | a i * u i ≠ 0}) (hn : ∃ i, a i * u i ≠ 0) :
    ∃ k : Fin m, (∑ i, a i * u i ^ (k.val + 1)) ≠ 0 := by
  classical
  by_contra! hz
  let S := Finset.univ.filter (fun i ↦ a i * u i ≠ 0)
  let E : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let f (j : Fin S.card) := u (E.symm j)
  let weight (j : Fin S.card) := a (E.symm j) * u (E.symm j)
  have hf : Function.Injective f := by
    intro j k he
    apply E.symm.injective
    exact Subtype.ext (hd (Finset.mem_filter.mp (E.symm j).property).2
      (Finset.mem_filter.mp (E.symm k).property).2 he)
  have hsize : S.card ≤ m := by simpa using S.card_le_univ
  have hs (k : Fin S.card) : (∑ j, weight j * f j ^ k.val) = 0 := by
    let F (i : Fin m) := (a i * u i) * u i ^ k.val
    calc
      _ = ∑ i : S, F i := E.symm.sum_comp (fun i : S ↦ F i)
      _ = ∑ i ∈ S, F i := Finset.sum_coe_sort S F
      _ = ∑ i, F i := Finset.sum_filter_of_ne (fun i _ hi hz' ↦ hi (by simp [F, hz']))
      _ = ∑ i, a i * u i ^ (k.val + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [F]
        rw [pow_succ]
        ring
      _ = 0 := hz ⟨k.val, k.isLt.trans_le hsize⟩
  have hall := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hs
  obtain ⟨i, hi⟩ := hn
  let index : S := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hi0 := congrFun hall (E index)
  exact hi (by simpa [weight, index] using hi0)

/-- One nonempty side of distinct active nodes supplies the initial moment
required by the segment count. -/
theorem activeMoments_nonempty_of_side (v : Bool × Fin m → ℚ_[p])
    (e : Bool × Fin m → ℤ) (b : Bool)
    (hd : Set.InjOn (fun i ↦ v (b,i)) {i | (e (b,i) : ℚ_[p]) * v (b,i) ≠ 0})
    (hn : ∃ i, (e (b,i) : ℚ_[p]) * v (b,i) ≠ 0) : (activeMoments v e).Nonempty := by
  obtain ⟨k, hk⟩ := exists_nonzero_initial_power (fun i ↦ v (b,i))
    (fun i ↦ (e (b,i) : ℚ_[p])) hd hn
  apply Exists.intro (b,k.val)
  apply (mem_active v e _).mpr
  refine ⟨by dsimp; have := k.isLt; omega, ?_⟩
  exact div_ne_zero hk (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

/-- The valuation of a fixed signed coefficient at depth t is an affine function of t. -/
noncomputable def momentLine (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (j : Bool × ℕ) (t : ℤ) : ℤ :=
  signedDegree j * t + (sideMoment v e j).valuation

/-- The lower envelope is finite even if the annulus is unbounded. -/
noncomputable def segmentHeight (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (hne : (activeMoments v e).Nonempty) (t : ℤ) : ℤ :=
  ((activeMoments v e).image (fun j ↦ momentLine v e j t)).min' (hne.image _)

theorem height_le_line (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (hne : (activeMoments v e).Nonempty) {j : Bool × ℕ} (hj : j ∈ activeMoments v e) (t : ℤ) :
    segmentHeight v e hne t ≤ momentLine v e j t :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)

theorem height_attained (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    (hne : (activeMoments v e).Nonempty) (t : ℤ) :
    ∃ j ∈ activeMoments v e, momentLine v e j t = segmentHeight v e hne t :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

theorem norm_le_iff_val {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ ≤ ‖y‖ ↔ y.valuation ≤ x.valuation := by
  simp only [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
    zpow_le_zpow_iff_right₀ (show 1 < (p : ℝ) by exact_mod_cast (Fact.out : p.Prime).one_lt),
    neg_le_neg_iff]

private theorem val_eq_of_norm {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖x‖ = ‖y‖) :
    x.valuation = y.valuation :=
  le_antisymm ((norm_le_iff_val hy hx).mp h.ge) ((norm_le_iff_val hx hy).mp h.le)

theorem annular_valuation (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ)
    {w : ℚ_[p]} (hw : w ≠ 0) {j : Bool × ℕ} (hj : sideMoment v e j ≠ 0) :
    (sideMoment (annularIncrements v w) e j).valuation = momentLine v e j w.valuation := by
  rw [sideMoment_annular, Padic.valuation_mul hj (zpow_ne_zero _ hw), Padic.valuation_zpow]
  exact add_comm _ _

private theorem two_lines_of_root (hp : 2 < p) (v : Bool × Fin m → ℚ_[p])
    (e : Bool × Fin m → ℤ) (hne : (activeMoments v e).Nonempty) (C w : ℚ_[p]) (hw : w ≠ 0)
    (hsmall : ∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖)
    (hroot : C * (∏ i, (1 + annularIncrements v w i) ^ e i) = 1)
    (hdiff : segmentHeight v e hne w.valuation ≠ (C - 1).valuation) :
    ∃ j ∈ activeMoments v e, ∃ k ∈ activeMoments v e, j ≠ k ∧
      momentLine v e j w.valuation = segmentHeight v e hne w.valuation ∧
      momentLine v e k w.valuation = segmentHeight v e hne w.valuation := by
  obtain ⟨j, hj, hline⟩ := height_attained v e hne w.valuation
  obtain ⟨hjcut, hj0⟩ := (mem_active v e j).mp hj
  let x := annularIncrements v w
  have hscaled (k : Bool × ℕ) (hk : sideMoment v e k ≠ 0) : sideMoment x e k ≠ 0 := by
    rw [show sideMoment x e k = sideMoment v e k * w ^ signedDegree k from sideMoment_annular v e w k]
    exact mul_ne_zero hk (zpow_ne_zero _ hw)
  have hjpos := norm_pos_iff.mpr (hscaled j hj0)
  have hmax (k : Bool × ℕ) (hk : k.2 < 2 * m) : ‖sideMoment x e k‖ ≤ ‖sideMoment x e j‖ := by
    by_cases hkn : sideMoment v e k = 0
    · have hz : sideMoment x e k = 0 := by simp [x, sideMoment_annular, hkn]
      rw [hz, norm_zero]
      exact norm_nonneg _
    · apply (norm_le_iff_val (hscaled k hkn) (hscaled j hj0)).mpr
      dsimp only [x]
      rw [annular_valuation v e hw hj0, annular_valuation v e hw hkn, hline]
      exact height_le_line v e hne ((mem_active v e k).mpr ⟨hk, hkn⟩) _
  rcases constant_contact_or_repeated_maximum hp x e hsmall C hroot j hjcut hjpos hmax with he | ht
  · have hcn : C - 1 ≠ 0 := norm_pos_iff.mp (he ▸ hjpos)
    have hval := val_eq_of_norm hcn (hscaled j hj0) he
    exact (hdiff (hline.symm.trans ((annular_valuation v e hw hj0).symm.trans hval.symm))).elim
  · obtain ⟨k, hkcut, hkj, he⟩ := ht
    have hkx := norm_pos_iff.mp (show 0 < ‖sideMoment x e k‖ by rwa [he])
    have hkn : sideMoment v e k ≠ 0 := by
      intro hz
      exact hkx (by simp [x, sideMoment_annular, hz])
    have hval := val_eq_of_norm hkx (hscaled j hj0) he
    exact ⟨j, hj, k, (mem_active v e k).mpr ⟨hkcut, hkn⟩, hkj.symm, hline,
      (annular_valuation v e hw hkn).symm.trans (hval.trans ((annular_valuation v e hw hj0).trans hline))⟩

/-- Every integral depth in s has an actual circuit-product root. If the
derivative's affine valuation on this segment is between the finite moment
height and that height plus L, s has at most 2(L+1)+2 elements. -/
theorem actual_segment_depth_card (hp : 2 < p) (v : Bool × Fin m → ℚ_[p])
    (e : Bool × Fin m → ℤ) (hne : (activeMoments v e).Nonempty) (C : ℚ_[p])
    (s : Finset ℤ) (q c : ℤ) (L : ℕ)
    (hband : ∀ t ∈ s, 0 ≤ q * t + c - segmentHeight v e hne t ∧
      q * t + c - segmentHeight v e hne t ≤ (L : ℤ))
    (hroots : ∀ t ∈ s, ∃ w : ℚ_[p], w ≠ 0 ∧ w.valuation = t ∧
      (∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖) ∧
      C * (∏ i, (1 + annularIncrements v w i) ^ e i) = 1) :
    s.card ≤ 2 * (L + 1) + 2 := by
  apply occupied_segment_depth_card s (segmentHeight v e hne) q c (C - 1).valuation L hband
  · intro t _
    obtain ⟨j, hj, hline⟩ := height_attained v e hne t
    exact ⟨signedDegree j, _, signedDegree_ne_zero j, hline, fun t' _ ↦ height_le_line v e hne hj t'⟩
  · intro t ht hdiff
    obtain ⟨w, hw, rfl, hsmall, hroot⟩ := hroots t ht
    obtain ⟨j, hj, k, hk, hjk, hjline, hkline⟩ :=
      two_lines_of_root hp v e hne C w hw hsmall hroot hdiff
    by_cases he : signedDegree j = q
    · exact ⟨signedDegree k, _, fun he' ↦ hjk (signedDegree_injective (he.trans he'.symm)), hkline,
        fun t' _ ↦ height_le_line v e hne hk t'⟩
    · exact ⟨signedDegree j, _, he, hjline, fun t' _ ↦ height_le_line v e hne hj t'⟩

end LocalFewnomial
