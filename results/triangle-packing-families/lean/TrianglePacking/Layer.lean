import Mathlib
import TrianglePacking.Checker
/-! Layers, the stretching lemma, and the packing that a layer gives. -/
namespace TrianglePacking

/-- `n` points at mutual distances at least 1 fit in an equilateral triangle of side `S`
with corners `(0,0)`, `(S,0)`, `(S/2, S√3/2)`. -/
def Fits (n : ℕ) (S : ℝ) : Prop :=
  ∃ P : Finset (ℝ × ℝ), P.card = n ∧
    (∀ a ∈ P, 0 ≤ a.2 ∧ a.2 ≤ √3 * a.1 ∧ a.2 ≤ √3 * (S - a.1)) ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 1 ≤ (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

/-- triangular numbers -/
def T (j : ℕ) : ℕ := j * (j + 1) / 2

structure Layer (V : ℤ) (M R : ℕ) (F c : ℤ) (P : Finset Pt) : Prop where
  V_pos : 0 < V
  F_nonneg : 0 ≤ F
  F_le : F ≤ V
  R_pos : 1 ≤ R
  R_le : R + 2 ≤ M
  wall : ∀ a ∈ P, 0 ≤ a.2 ∧ 0 ≤ a.1 ∧ a.1 + 2 * a.2 ≤ ((M : ℤ) - 1) * (2 * V) + 2 * F
  below : ∀ a ∈ P, a.2 < R * V + F
  sep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → 4 * (V * V) ≤ d2 a b
  lat : ∀ a ∈ P, ∀ r : ℤ, (r = R ∨ r = R + 1) → ∀ i : ℤ, 0 ≤ i → i ≤ M - 1 - r →
    4 * (V * V) ≤ d2 a (2 * V * i, r * V + F)
  flat : ∀ i r : ℤ, 0 ≤ i → i ≤ 7 → 0 ≤ r → r < R → (c + 2 * V * i, r * V) ∈ P
  gap : ∀ a ∈ P, c - 2 * V < a.1 → a.1 < c + 8 * (2 * V) →
    ∃ i r : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ 0 ≤ r ∧ r < R ∧ a = (c + 2 * V * i, r * V)

theorem d2_comm (a b : Pt) : d2 a b = d2 b a := by unfold d2; ring

theorem d2_shift (a b : Pt) (t : ℤ) : d2 (a.1 + t, a.2) (b.1 + t, b.2) = d2 a b := by
  unfold d2; ring

/-- points whose column numbers differ by 2 or more -/
theorem d2_of_col {V : ℤ} (hV : 0 < V) {a b : Pt} (h : 4 * V ≤ |a.1 - b.1|) :
    4 * (V * V) ≤ d2 a b := by
  have h1 : (4 * V) ^ 2 ≤ (a.1 - b.1) ^ 2 := by
    rw [← sq_abs (a.1 - b.1)]; exact pow_le_pow_left₀ (by positivity) h 2
  unfold d2
  nlinarith [sq_nonneg (a.1 - b.1 + 4 * (a.2 - b.2)), sq_nonneg V]

/-- the shift by one column -/
def sh (V : ℤ) : Pt ↪ Pt := ⟨fun a => (a.1 + 2 * V, a.2), fun a b h => by
  simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2⟩

/-- the layer with one more flat column: the part up to column `c + 4`, and the part from column
`c + 3` moved by one column -/
def grow (V c : ℤ) (P : Finset Pt) : Finset Pt :=
  P.filter (fun a => a.1 ≤ c + 4 * (2 * V)) ∪ (P.filter (fun a => c + 4 * (2 * V) ≤ a.1)).map (sh V)

theorem mem_grow {V c : ℤ} {P : Finset Pt} {a : Pt} :
    a ∈ grow V c P ↔ (a ∈ P ∧ a.1 ≤ c + 4 * (2 * V)) ∨
      ∃ b ∈ P, c + 4 * (2 * V) ≤ b.1 ∧ a = (b.1 + 2 * V, b.2) := by
  simp only [grow, sh, Finset.mem_union, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro (h | ⟨b, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, h1, h2, h3.symm⟩
  · rintro (h | ⟨b, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, ⟨h1, h2⟩, h3.symm⟩

namespace Layer
variable {V : ℤ} {M R : ℕ} {F c : ℤ} {P : Finset Pt}

theorem c_nonneg (h : Layer V M R F c P) : 0 ≤ c := by
  have h1 := h.R_pos
  have := (h.wall _ (h.flat 0 0 le_rfl (by norm_num) le_rfl (by omega))).2.1
  simpa using this

theorem c_le (h : Layer V M R F c P) : c + 7 * (2 * V) ≤ ((M : ℤ) - R) * (2 * V) + 2 * F := by
  have h1 := h.R_pos
  have := (h.wall _ (h.flat 7 (R - 1) (by norm_num) le_rfl (by omega) (by omega))).2.2
  simp only at this
  linarith

/-- a point of the grown layer, away from column `c + 4`, is in the left or in the moved right part -/
theorem sep_cross (h : Layer V M R F c P) {a b : Pt} (ha : a ∈ P) (ha' : a.1 ≤ c + 4 * (2 * V))
    (hb : b ∈ P) (hb' : c + 4 * (2 * V) ≤ b.1) : 4 * (V * V) ≤ d2 a (b.1 + 2 * V, b.2) := by
  have hV := h.V_pos
  by_cases h1 : a.1 ≤ c + 3 * (2 * V)
  · apply d2_of_col hV
    rw [abs_sub_comm]
    exact le_trans (by simp only; linarith) (le_abs_self _)
  · obtain ⟨i, r, hi, hi', hr, hr', e⟩ := h.gap a ha (by linarith) (by linarith)
    have h4 : i = 4 := by
      rw [e] at h1 ha'; simp only at h1 ha'
      have : 3 < i := by by_contra hh; push Not at hh; apply h1; nlinarith
      have : i ≤ 4 := by by_contra hh; push Not at hh; nlinarith
      omega
    subst h4
    have h3 := h.flat 3 r (by norm_num) (by norm_num) hr hr'
    have hne : (c + 2 * V * 3, r * V) ≠ b := by
      intro hh; rw [← hh] at hb'; simp only at hb'; linarith
    have := h.sep _ h3 _ hb hne
    rw [← d2_shift _ _ (2 * V)] at this
    rw [e]
    convert this using 2
    simp only [Prod.mk.injEq, and_true]; ring

theorem grow_layer (h : Layer V M R F c P) : Layer V (M + 1) R F c (grow V c P) := by
  have hV := h.V_pos
  have hc := h.c_nonneg
  have hc' := h.c_le
  have hR := h.R_le
  have hR1 := h.R_pos
  have hF := h.F_nonneg
  have hF' := h.F_le
  refine ⟨hV, hF, hF', hR1, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    push_cast
    rcases mem_grow.1 ha with ⟨h1, _⟩ | ⟨b, h1, h2, rfl⟩
    · obtain ⟨w1, w2, w3⟩ := h.wall a h1
      exact ⟨w1, w2, by linarith⟩
    · obtain ⟨w1, w2, w3⟩ := h.wall b h1
      exact ⟨w1, by simp only; linarith, by simp only; linarith⟩
  · intro a ha
    rcases mem_grow.1 ha with ⟨h1, _⟩ | ⟨b, h1, h2, rfl⟩
    · exact h.below a h1
    · exact h.below b h1
  · intro a ha b hb hab
    rcases mem_grow.1 ha with ⟨h1, h1'⟩ | ⟨a', h1, h1', rfl⟩ <;>
    rcases mem_grow.1 hb with ⟨h2, h2'⟩ | ⟨b', h2, h2', rfl⟩
    · exact h.sep a h1 b h2 hab
    · exact h.sep_cross h1 h1' h2 h2'
    · rw [d2_comm]; exact h.sep_cross h2 h2' h1 h1'
    · rw [d2_shift]; exact h.sep a' h1 b' h2 (by rintro rfl; exact hab rfl)
  · intro a ha r hr i hi hi'
    push_cast at hi'
    have hrM : r + 1 ≤ M := by omega
    -- a point seen from the right corner
    have right : ∀ b ∈ P, 1 ≤ i → 4 * (V * V) ≤ d2 (b.1 + 2 * V, b.2) (2 * V * i, r * V + F) := by
      intro b hb h1
      have := h.lat b hb r hr (i - 1) (by omega) (by omega)
      rw [← d2_shift _ _ (2 * V)] at this
      convert this using 2
      simp only [Prod.mk.injEq, and_true]; ring
    rcases mem_grow.1 ha with ⟨h1, h1'⟩ | ⟨b, h1, h2, rfl⟩
    · by_cases hiM : i ≤ M - 1 - r
      · exact h.lat a h1 r hr i hi hiM
      have hi2 : i = M - r := by omega
      by_cases h3 : a.1 ≤ c + 3 * (2 * V)
      · apply d2_of_col hV
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        simp only
        have : (M : ℤ) - R - 1 ≤ i := by omega
        nlinarith
      · obtain ⟨j, s, hj, hj', hs, hs', e⟩ := h.gap a h1 (by linarith) (by linarith)
        have h4 : j = 4 := by
          rw [e] at h3 h1'; simp only at h3 h1'
          have : 3 < j := by by_contra hh; push Not at hh; apply h3; nlinarith
          have : j ≤ 4 := by by_contra hh; push Not at hh; nlinarith
          omega
        subst h4
        have := right _ (h.flat 3 s (by norm_num) (by norm_num) hs hs') (by omega)
        rw [e]
        convert this using 2
        simp only [Prod.mk.injEq, and_true]; ring
    · by_cases hi1 : 1 ≤ i
      · exact right b h1 hi1
      · have : i = 0 := by omega
        subst this
        apply d2_of_col hV
        refine le_trans ?_ (le_abs_self _)
        simp only; linarith
  · intro i r hi hi' hr hr'
    apply mem_grow.2
    by_cases h4 : i ≤ 4
    · exact Or.inl ⟨h.flat i r hi hi' hr hr', by simp only; nlinarith⟩
    · refine Or.inr ⟨_, h.flat (i - 1) r (by omega) (by omega) hr hr', ?_, ?_⟩
      · have : 4 ≤ i - 1 := by omega
        simp only; nlinarith
      · simp only [Prod.mk.injEq, and_true]; ring
  · intro a ha h1 h2
    rcases mem_grow.1 ha with ⟨h3, _⟩ | ⟨b, h3, h4, rfl⟩
    · exact h.gap a h3 h1 h2
    · simp only at h1 h2
      obtain ⟨i, r, hi, hi', hr, hr', e⟩ := h.gap b h3 (by linarith) (by linarith)
      have : i < 7 := by
        rw [e] at h2; simp only at h2
        by_contra hh; push Not at hh; nlinarith
      refine ⟨i + 1, r, by omega, by omega, hr, hr', ?_⟩
      rw [e]; simp only [Prod.mk.injEq, and_true]; ring

theorem grow_card (h : Layer V M R F c P) : (grow V c P).card = P.card + R := by
  have hV := h.V_pos
  have hdisj : Disjoint (P.filter (fun a => a.1 ≤ c + 4 * (2 * V)))
      ((P.filter (fun a => c + 4 * (2 * V) ≤ a.1)).map (sh V)) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [sh, Finset.mem_filter, Finset.mem_map] at h1 h2
    obtain ⟨b, ⟨_, h3⟩, rfl⟩ := h2
    have h4 : b.1 + 2 * V ≤ c + 4 * (2 * V) := h1.2
    linarith
  rw [grow, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  have h1 := Finset.card_union_add_card_inter (P.filter (fun a => a.1 ≤ c + 4 * (2 * V)))
    (P.filter (fun a => c + 4 * (2 * V) ≤ a.1))
  have h2 : P.filter (fun a => a.1 ≤ c + 4 * (2 * V)) ∪ P.filter (fun a => c + 4 * (2 * V) ≤ a.1) = P := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h; rcases le_total a.1 (c + 4 * (2 * V)) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have h3 : P.filter (fun a => a.1 ≤ c + 4 * (2 * V)) ∩ P.filter (fun a => c + 4 * (2 * V) ≤ a.1) =
      (Finset.range R).image (fun r : ℕ => ((c + 2 * V * 4, (r : ℤ) * V) : Pt)) := by
    ext a; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, h3⟩
      obtain ⟨i, r, hi, hi', hr, hr', e⟩ := h.gap a h1 (by linarith) (by linarith)
      have h4 : i = 4 := by
        rw [e] at h2 h3; simp only at h2 h3
        have : 4 ≤ i := by by_contra hh; push Not at hh; nlinarith
        have : i ≤ 4 := by by_contra hh; push Not at hh; nlinarith
        omega
      refine ⟨r.toNat, by omega, ?_⟩
      rw [e, h4, Int.toNat_of_nonneg hr]
    · rintro ⟨r, hr, rfl⟩
      have := h.flat 4 r (by norm_num) (by norm_num) (by omega) (by omega)
      exact ⟨⟨this, by simp only; linarith⟩, this, by simp only; linarith⟩
  rw [h2, h3, Finset.card_image_of_injective, Finset.card_range] at h1
  · omega
  · intro r s hrs
    simp only [Prod.mk.injEq, true_and] at hrs
    have := mul_right_cancel₀ hV.ne' hrs
    exact_mod_cast this

theorem stretch (h : Layer V M R F c P) (t : ℕ) :
    ∃ P', Layer V (M + t) R F c P' ∧ P'.card = P.card + t * R := by
  induction t with
  | zero => exact ⟨P, h, by simp⟩
  | succ t ih =>
    obtain ⟨P', h1, h2⟩ := ih
    exact ⟨_, h1.grow_layer, by rw [h1.grow_card, h2]; ring⟩

/-- rows `R, …, M - 1` of the lifted lattice -/
def rows (V : ℤ) (M R : ℕ) (F : ℤ) : Finset Pt :=
  ((Finset.Ico R M).sigma fun r => Finset.range (M - r)).image
    fun x : (_ : ℕ) × ℕ => ((2 * V * (x.2 : ℤ), (x.1 : ℤ) * V + F) : Pt)

theorem mem_rows {a : Pt} : a ∈ rows V M R F ↔
    ∃ r i : ℕ, R ≤ r ∧ r < M ∧ i < M - r ∧ a = (2 * V * (i : ℤ), (r : ℤ) * V + F) := by
  simp only [rows, Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range, Sigma.exists]
  constructor
  · rintro ⟨r, i, ⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨r, i, h1, h2, h3, h4.symm⟩
  · rintro ⟨r, i, h1, h2, h3, h4⟩; exact ⟨r, i, ⟨⟨h1, h2⟩, h3⟩, h4.symm⟩

theorem card_rows (hV : 0 < V) : (rows V M R F).card = ∑ r ∈ Finset.Ico R M, (M - r) := by
  rw [rows, Finset.card_image_of_injective, Finset.card_sigma]
  · simp
  · rintro ⟨r, i⟩ ⟨s, j⟩ h
    simp only [Prod.mk.injEq, add_left_inj] at h
    have h1 := mul_right_cancel₀ hV.ne' h.2
    have h2 := mul_left_cancel₀ (by positivity : (2 * V) ≠ 0) h.1
    have h1' : r = s := by exact_mod_cast h1
    have h2' : i = j := by exact_mod_cast h2
    subst h1' h2'; rfl

theorem rows_sep {a b : Pt} (ha : a ∈ rows V M R F) (hb : b ∈ rows V M R F)
    (hab : a ≠ b) : 4 * (V * V) ≤ d2 a b := by
  obtain ⟨r, i, -, -, -, rfl⟩ := mem_rows.1 ha
  obtain ⟨s, j, -, -, -, rfl⟩ := mem_rows.1 hb
  have key : (1 : ℤ) ≤ ((i : ℤ) - j) ^ 2 + ((i : ℤ) - j) * ((r : ℤ) - s) + ((r : ℤ) - s) ^ 2 := by
    by_contra hh
    push Not at hh
    have h0 : ((r : ℤ) - s) = 0 := by
      have : ((r : ℤ) - s) ^ 2 < 2 := by nlinarith [sq_nonneg (2 * ((i : ℤ) - j) + ((r : ℤ) - s))]
      by_contra hne
      have h1 : 1 ≤ ((r : ℤ) - s) ^ 2 := by have := sq_pos_of_ne_zero hne; omega
      nlinarith [sq_nonneg (2 * ((i : ℤ) - j) + ((r : ℤ) - s))]
    have h1 : ((i : ℤ) - j) = 0 := by
      rw [h0] at hh
      by_contra hne
      have := sq_pos_of_ne_zero hne
      nlinarith
    apply hab
    have e1 : (r : ℤ) = s := by linarith
    have e2 : (i : ℤ) = j := by linarith
    rw [e1, e2]
  have : d2 (2 * V * (i : ℤ), (r : ℤ) * V + F) (2 * V * (j : ℤ), (s : ℤ) * V + F) =
      4 * (V * V) * (((i : ℤ) - j) ^ 2 + ((i : ℤ) - j) * ((r : ℤ) - s) + ((r : ℤ) - s) ^ 2) := by
    simp only [d2]; ring
  rw [this]
  nlinarith [mul_self_nonneg V]

theorem layer_rows_sep (h : Layer V M R F c P) {a b : Pt} (ha : a ∈ P) (hb : b ∈ rows V M R F) :
    4 * (V * V) ≤ d2 a b := by
  have hV := h.V_pos
  obtain ⟨r, i, h1, h2, h3, rfl⟩ := mem_rows.1 hb
  by_cases hr : r ≤ R + 1
  · exact h.lat a ha r (by omega) i (by omega) (by omega)
  · have h4 := h.below a ha
    have h5 : (R : ℤ) + 2 ≤ r := by omega
    have h6 : 2 * V ≤ (r : ℤ) * V + F - a.2 := by nlinarith
    simp only [d2]
    nlinarith [sq_nonneg (a.1 - 2 * V * (i : ℤ) + (a.2 - ((r : ℤ) * V + F))), mul_self_le_mul_self (by linarith) h6]

/-- the point of the plane -/
noncomputable def toPlane (V : ℤ) (a : Pt) : ℝ × ℝ :=
  (((a.1 : ℝ) + a.2) / (2 * V), a.2 * √3 / (2 * V))

theorem toPlane_dist (hV : 0 < V) (a b : Pt) :
    ((toPlane V a).1 - (toPlane V b).1) ^ 2 + ((toPlane V a).2 - (toPlane V b).2) ^ 2 =
      (d2 a b : ℝ) / (4 * (V * V)) := by
  have hV' : (V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [toPlane, d2]; push_cast; field_simp; ring_nf; rw [h3]; ring

theorem fits (h : Layer V M R F c P) :
    Fits (P.card + ∑ r ∈ Finset.Ico R M, (M - r)) ((M : ℝ) - 1 + F / V) := by
  classical
  have hV := h.V_pos
  have hF := h.F_nonneg
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have sep : ∀ a ∈ P ∪ rows V M R F, ∀ b ∈ P ∪ rows V M R F, a ≠ b → 4 * (V * V) ≤ d2 a b := by
    intro a ha b hb hab
    rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
    · exact h.sep a ha b hb hab
    · exact h.layer_rows_sep ha hb
    · rw [d2_comm]; exact h.layer_rows_sep hb ha
    · exact rows_sep ha hb hab
  have hdisj : Disjoint P (rows V M R F) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have := h.layer_rows_sep h1 h2
    simp only [d2, sub_self] at this
    nlinarith
  have sepR : ∀ a ∈ P ∪ rows V M R F, ∀ b ∈ P ∪ rows V M R F, a ≠ b →
      1 ≤ ((toPlane V a).1 - (toPlane V b).1) ^ 2 + ((toPlane V a).2 - (toPlane V b).2) ^ 2 := by
    intro a ha b hb hab
    rw [toPlane_dist hV, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast sep a ha b hb hab
  have hwall : ∀ a ∈ P ∪ rows V M R F,
      0 ≤ a.2 ∧ 0 ≤ a.1 ∧ a.1 + 2 * a.2 ≤ ((M : ℤ) - 1) * (2 * V) + 2 * F := by
    intro a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact h.wall a ha
    · obtain ⟨r, i, h1, h2, h3, rfl⟩ := mem_rows.1 ha
      have h4 : (i : ℤ) + r ≤ M - 1 := by omega
      refine ⟨by positivity, by positivity, ?_⟩
      simp only; nlinarith
  refine ⟨(P ∪ rows V M R F).image (toPlane V), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_union_of_disjoint hdisj, card_rows hV]
    intro a ha b hb hab
    by_contra hne
    have := sepR a ha b hb hne
    rw [hab] at this
    norm_num at this
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w1, w2, w3⟩ := hwall a ha
    have w1' : (0 : ℝ) ≤ a.2 := by exact_mod_cast w1
    have w2' : (0 : ℝ) ≤ a.1 := by exact_mod_cast w2
    have w3' : (a.1 : ℝ) + 2 * a.2 ≤ ((M : ℝ) - 1) * (2 * V) + 2 * F := by exact_mod_cast w3
    have s3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg _
    simp only [toPlane]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [mul_comm (a.2 : ℝ), mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ s3
      gcongr; linarith
    · rw [mul_comm (a.2 : ℝ), mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ s3
      rw [div_le_iff₀ (by positivity)]
      field_simp
      linarith
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact sepR a ha b hb (by rintro rfl; exact hxy rfl)

end Layer

theorem sum_rows (M : ℕ) : ∑ r ∈ Finset.range M, (M - r) = T M := by
  have h1 : ∑ r ∈ Finset.range M, (M - r) = ∑ r ∈ Finset.range M, (r + 1) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro r hr; have := Finset.mem_range.1 hr; omega
  have h2 := Finset.sum_range_succ' (fun i => i) M
  rw [h1, T]
  have h3 := Finset.sum_range_id_mul_two (M + 1)
  rw [h2] at h3
  simp only [add_zero, Nat.add_sub_cancel] at h3
  rw [mul_comm M]; omega

/-- The stretching lemma: a layer with gain `g` for `M` gives `T(m) + g` points for every `m ≥ M`. -/
theorem fits_of_layer {V : ℤ} {M R : ℕ} {F c : ℤ} {P : Finset Pt} (h : Layer V M R F c P) (g : ℕ)
    (hg : P.card = ∑ r ∈ Finset.range R, (M - r) + g) (m : ℕ) (hm : M ≤ m) :
    Fits (T m + g) ((m : ℝ) - 1 + F / V) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨P', h1, h2⟩ := h.stretch t
  have h3 := h1.fits
  have hR := h.R_le
  have h4 : ∑ r ∈ Finset.range R, (M + t - r) = ∑ r ∈ Finset.range R, (M - r) + t * R := by
    have : ∀ r ∈ Finset.range R, M + t - r = (M - r) + t := by
      intro r hr; have := Finset.mem_range.1 hr; omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]; simp [mul_comm]
  have h5 := Finset.sum_range_add_sum_Ico (fun r => M + t - r) (show R ≤ M + t by omega)
  rw [sum_rows] at h5
  have : P'.card + ∑ r ∈ Finset.Ico R (M + t), (M + t - r) = T (M + t) + g := by omega
  rw [this] at h3
  exact h3

end TrianglePacking
