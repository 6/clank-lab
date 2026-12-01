import PadicCircuits.MasterBound

/-! Combine affine factors with the same zero, including all cancellations of signed weights. -/

noncomputable section
open scoped Classical
namespace LocalFewnomial

variable {p k : ℕ} [Fact p.Prime]

namespace GaleFactors

variable (q d : Fin k → ℚ_[p]) (β : Fin k → ℤ)

def moving := Finset.univ.filter fun i : Fin k => d i ≠ 0

def center (i : Fin k) := -q i / d i

def weight (a : ℚ_[p]) := ∑ i ∈ (moving d).filter (fun i => center q d i = a), β i

def active := ((moving d).image (center q d)).filter fun a => weight q d β a ≠ 0

def scalar := ∏ i, (if d i = 0 then q i else d i) ^ β i

private theorem factor (u : ℚ_[p]) (i : Fin k) (hi : d i ≠ 0) :
    q i + d i * u = d i * (u - center q d i) := by
  unfold center
  field_simp
  ring

private theorem off_center (u : ℚ_[p]) (hu : ∀ i, q i + d i * u ≠ 0)
    (i : Fin k) (hi : i ∈ moving d) : u - center q d i ≠ 0 := by
  have h := hu i
  rw [factor q d u i (Finset.mem_filter.mp hi).2] at h
  exact (mul_ne_zero_iff.mp h).2

private theorem zpow_sum (x : ℚ_[p]) (hx : x ≠ 0) (s : Finset (Fin k)) :
    x ^ (∑ i ∈ s, β i) = ∏ i ∈ s, x ^ β i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hx, ih]

theorem scalar_ne_zero (u : ℚ_[p]) (hu : ∀ i, q i + d i * u ≠ 0) : scalar q d β ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply zpow_ne_zero
  split
  next hi => simpa only [hi, zero_mul, add_zero] using hu i
  next hi => exact hi

theorem prod_eq (u : ℚ_[p]) (hu : ∀ i, q i + d i * u ≠ 0) :
    ∏ i, (q i + d i * u) ^ β i = scalar q d β * ∏ a ∈ active q d β, (u - a) ^ weight q d β a := by
  let term (i : Fin k) := if d i = 0 then (1 : ℚ_[p]) else (u - center q d i) ^ β i
  have splitprod : ∏ i, (q i + d i * u) ^ β i = scalar q d β * ∏ i, term i := by
    rw [scalar, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : d i = 0
    · simp [term, h]
    · simp only [term, ite_eq_right h, factor q d u i h, mul_zpow]
  have hmov : ∏ i ∈ moving d, term i = ∏ i, term i :=
    Finset.prod_filter_of_ne fun i _ hi h0 => hi (by simp [term, h0])
  have him : ∏ a ∈ (moving d).image (center q d), (u - a) ^ weight q d β a =
      ∏ i ∈ moving d, term i := by
    apply Finset.prod_image'
    intro i hi
    rw [weight, zpow_sum β _ (off_center q d u hu i hi)]
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hj, hji⟩ := Finset.mem_filter.mp hj
    simp only [term, ite_eq_right (Finset.mem_filter.mp hj).2, hji]
  have hactive : ∏ a ∈ active q d β, (u - a) ^ weight q d β a =
      ∏ a ∈ (moving d).image (center q d), (u - a) ^ weight q d β a :=
    Finset.prod_filter_of_ne fun a _ h hz => h (by rw [hz, zpow_zero])
  rw [splitprod, hactive, him, hmov]

theorem log_sum_eq (u : ℚ_[p]) (hu : ∀ i, q i + d i * u ≠ 0) :
    ∑ i, (β i : ℚ_[p]) * d i / (q i + d i * u) =
      ∑ a ∈ active q d β, (weight q d β a : ℚ_[p]) / (u - a) := by
  let term (i : Fin k) := (β i : ℚ_[p]) * d i / (q i + d i * u)
  have hmov : ∑ i ∈ moving d, term i = ∑ i, term i :=
    Finset.sum_filter_of_ne fun i _ hi h0 => hi (by simp [term, h0])
  have him : ∑ a ∈ (moving d).image (center q d), (weight q d β a : ℚ_[p]) / (u - a) =
      ∑ i ∈ moving d, term i := by
    apply Finset.sum_image'
    intro i hi
    rw [weight, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj, hji⟩ := Finset.mem_filter.mp hj
    have hd := (Finset.mem_filter.mp hj).2
    have hzero := off_center q d u hu i hi
    simp only [term, factor q d u j hd, hji, div_eq_mul_inv, mul_inv_rev]
    field_simp
  have hactive : ∑ a ∈ active q d β, (weight q d β a : ℚ_[p]) / (u - a) =
      ∑ a ∈ (moving d).image (center q d), (weight q d β a : ℚ_[p]) / (u - a) :=
    Finset.sum_filter_of_ne fun a _ h hz => h (by simp [hz])
  exact (hactive.trans (him.trans hmov)).symm


/-- A nonzero logarithmic derivative at one admissible point certifies that some
grouped weight survives, even when some affine forms are constant or proportional. -/
theorem phase_affine_bound (hp : 2 < p) (u₀ : ℚ_[p])
    (hnz : ∀ i, q i + d i * u₀ ≠ 0)
    (hlog : ∑ i, (β i : ℚ_[p]) * d i / (q i + d i * u₀) ≠ 0)
    (S : Finset ℚ_[p]) (hphase : ∀ u ∈ S, ∀ i, PhaseOne (q i + d i * u))
    (hprod : ∀ u ∈ S, ∏ i, (q i + d i * u) ^ β i = 1) :
    S.card ≤ 256 * k * (1 + Nat.log p (2 * k)) := by
  let U := active q d β
  have hne : U ≠ ∅ := by
    intro h
    have heq := log_sum_eq q d β u₀ hnz
    change _ = ∑ a ∈ U, _ at heq
    rw [h, Finset.sum_empty] at heq
    exact hlog heq
  have hm := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  let E := U.equivFin.symm
  let A (t : Fin U.card) : ℚ_[p] := (E t).val
  let e (t : Fin U.card) := weight q d β (A t)
  have hA : Function.Injective A := Subtype.val_injective.comp E.injective
  have hmem (t) : A t ∈ active q d β := (E t).property
  have he (t) : e t ≠ 0 := (Finset.mem_filter.mp (hmem t)).2
  have hindex (t) : ∃ i ∈ moving d, center q d i = A t :=
    Finset.mem_image.mp (Finset.mem_filter.mp (hmem t)).1
  let index (t) := (hindex t).choose
  have hi (t) : index t ∈ moving d ∧ center q d (index t) = A t := (hindex t).choose_spec
  have H := phase_master_bound hp A e hm hA he (scalar q d β) (scalar_ne_zero q d β u₀ hnz)
    (fun t => d (index t)) S (by
      intro u hu t
      have hr := hphase u hu (index t)
      rwa [factor q d u _ (Finset.mem_filter.mp (hi t).1).2, (hi t).2] at hr) (by
      intro u hu
      have hpr := prod_eq q d β u (fun i => (hphase u hu i).1)
      have ht : ∏ t, (u - A t) ^ e t = ∏ a ∈ U, (u - a) ^ weight q d β a := by
        rw [Finset.prod_subtype U (fun _ => Iff.rfl)]
        exact E.prod_comp (fun a => (u - a.val) ^ weight q d β a.val)
      rw [ht, ← hpr, hprod u hu])
  have hcard : U.card ≤ k := by
    calc
      U.card ≤ ((moving d).image (center q d)).card := Finset.card_filter_le _ _
      _ ≤ (moving d).card := Finset.card_image_le
      _ ≤ k := by simpa using Finset.card_le_univ (moving d)
  exact H.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcard)
    (Nat.add_le_add_left (Nat.log_mono_right (Nat.mul_le_mul_left 2 hcard)) 1))

end GaleFactors
end LocalFewnomial
