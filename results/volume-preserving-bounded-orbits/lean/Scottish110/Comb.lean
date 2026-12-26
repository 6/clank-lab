import Scottish110.Band

/-! Commutators of half-turns: exact 3-cycles, and exact flips of two rows of rectangles. -/

set_option linter.unusedSimpArgs false

open Set

namespace Scottish110

/-- The room allowed to the plug around the strip `[0,6] × [-1/2,1/2]`. -/
def Dom : Set Pl := {w | -(1 / 100) < w.1 ∧ w.1 < 6 + 1 / 100 ∧ |w.2| < 1 / 2 + 1 / 100}

lemma Dom_open : IsOpen Dom := by
  have e : Dom = {w : Pl | -(1 / 100) < w.1} ∩ ({w | w.1 < 6 + 1 / 100} ∩
    {w | |w.2| < 1 / 2 + 1 / 100}) := rfl
  rw [e]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_) <;> exact isOpen_lt (by fun_prop) (by fun_prop)

lemma Dom_bdd : Bornology.IsBounded Dom := by
  refine (Metric.isBounded_closedBall (x := (0 : Pl)) (r := 7)).subset fun w hw => ?_
  obtain ⟨h1, h2, h3⟩ := hw
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Outcomes of the commutator of two half-turns whose regions `S₁, S₂` meet in `P`, with
`h₁ P` outside `S₂` and `h₂ P` outside `S₁`. -/
def CR (S₁ B₁ : Set Pl) (h₁ : Pl → Pl) (S₂ B₂ : Set Pl) (h₂ : Pl → Pl) (w w' : Pl) : Prop :=
  (h₁ w ∈ S₁ ∩ S₂ ∧ w' = h₁ w) ∨ (w ∈ S₁ ∩ S₂ ∧ w' = h₂ w) ∨
  (h₂ w ∈ S₁ ∩ S₂ ∧ w' = h₁ (h₂ w)) ∨
  (w' = w ∧ ((w ∈ S₁ ∧ h₁ w ∉ B₂ ∧ w ∉ B₂) ∨ (w ∉ B₁ ∧ w ∈ S₂ ∧ h₂ w ∉ B₁) ∨
    (w ∉ B₁ ∧ w ∉ B₂)))

theorem comm {U S₁ B₁ S₂ B₂ : Set Pl} {h₁ h₂ : Pl → Pl} (r₁ : Real U (HT S₁ B₁ h₁))
    (r₂ : Real U (HT S₂ B₂ h₂)) (i₁ : ∀ w, h₁ (h₁ w) = w) (i₂ : ∀ w, h₂ (h₂ w) = w)
    (s₁ : ∀ w ∈ S₁, h₁ w ∈ S₁) (s₂ : ∀ w ∈ S₂, h₂ w ∈ S₂)
    (hSB₁ : ∀ w ∈ S₁, w ∈ B₁) (hSB₂ : ∀ w ∈ S₂, w ∈ B₂) (d₁ : ∀ w ∈ S₁ ∩ S₂, h₁ w ∉ S₂) (d₂ : ∀ w ∈ S₁ ∩ S₂, h₂ w ∉ S₁) :
    Real U (CR S₁ B₁ h₁ S₂ B₂ h₂) := by
  refine (((r₁.comp r₂).comp r₁).comp r₂).mono subset_rfl (r₁.choose_spec.choose_spec.bdd) ?_
  rintro w w' ⟨w₃, ⟨w₂, ⟨w₁, a1, a2⟩, a3⟩, a4⟩
  rcases a1 with ⟨b1, rfl⟩ | ⟨b1, rfl⟩
  · rcases a2 with ⟨b2, rfl⟩ | ⟨b2, rfl⟩
    · have p : h₁ w ∈ S₁ ∩ S₂ := ⟨s₁ _ b1, b2⟩
      rcases a3 with ⟨b3, -⟩ | ⟨-, rfl⟩
      · exact absurd b3 (d₂ _ p)
      · rcases a4 with ⟨-, rfl⟩ | ⟨b4, rfl⟩
        · exact Or.inl ⟨p, i₂ _⟩
        · exact absurd (hSB₂ _ (s₂ _ b2)) b4
    · rcases a3 with ⟨-, rfl⟩ | ⟨b3, rfl⟩
      · rw [i₁] at a4
        rcases a4 with ⟨b4, rfl⟩ | ⟨b4, rfl⟩
        · exact Or.inr (Or.inl ⟨⟨b1, b4⟩, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨b1, b2, b4⟩⟩))
      · exact absurd (hSB₁ _ (s₁ _ b1)) b3
  · rcases a2 with ⟨b2, rfl⟩ | ⟨b2, rfl⟩
    · rcases a3 with ⟨b3, rfl⟩ | ⟨b3, rfl⟩
      · have p : h₂ w₁ ∈ S₁ ∩ S₂ := ⟨b3, s₂ _ b2⟩
        rcases a4 with ⟨b4, -⟩ | ⟨-, rfl⟩
        · exact absurd b4 (d₁ _ p)
        · exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
      · rcases a4 with ⟨-, rfl⟩ | ⟨b4, rfl⟩
        · exact Or.inr (Or.inr (Or.inr ⟨i₂ _, Or.inr (Or.inl ⟨b1, b2, b3⟩)⟩))
        · exact absurd (hSB₂ _ (s₂ _ b2)) b4
    · rcases a3 with ⟨b3, -⟩ | ⟨-, rfl⟩
      · exact absurd (hSB₁ _ b3) b1
      · rcases a4 with ⟨b4, -⟩ | ⟨-, rfl⟩
        · exact absurd (hSB₂ _ b4) b2
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr ⟨b1, b2⟩)⟩))

/-- A row: `|s - s₀| < 1/4` over `[p, q]`. -/
lemma row {p q s₀ : ℝ} (h0 : 0 ≤ p) (h1 : p < q) (h2 : q ≤ 6) (hs : |s₀| ≤ 1 / 4) :
    ∃ S B : Set Pl, (∀ w : Pl, p ≤ w.1 → w.1 ≤ q → (w ∈ S ↔ |w.2 - s₀| < 1 / 4) ∧
      (w ∈ B ↔ |w.2 - s₀| ≤ 1 / 4)) ∧ (∀ w ∈ B, |w.2 - s₀| ≤ 1 / 4) ∧
      (∀ w ∈ S, w ∈ B ∧ |w.2 - s₀| < 1 / 4) ∧ (∀ w ∈ S, (p + q - w.1, 2 * s₀ - w.2) ∈ S) ∧
      Real Dom (HT S B fun w => (p + q - w.1, 2 * s₀ - w.2)) := by
  obtain ⟨S, B, a1, a2, a3, a4, a5⟩ := band (c := (p + q) / 2) (l := (q - p) / 2) (d := 1 / 200)
    (g₀ := 1 / 4) (g := fun _ => 1 / 4) (m := fun _ => s₀) (by linarith) (by norm_num) (by norm_num)
    contDiff_const contDiff_const (fun _ => le_rfl) (fun _ => rfl)
  have e : (fun w : Pl => (2 * ((p + q) / 2) - w.1, s₀ - (w.2 - s₀))) =
      fun w => (p + q - w.1, 2 * s₀ - w.2) := by
    funext w; ext <;> simp only <;> ring
  simp only [e] at a5
  refine ⟨S, B, fun w b1 b2 => a1 w (by rw [abs_le]; constructor <;> linarith),
    fun w hw => (a2 w hw).2, a3, fun w hw => ?_, a5 Dom Dom_open Dom_bdd fun w hw => ?_⟩
  · have := a4 w hw
    convert this using 2 <;> ring
  · obtain ⟨b1, b2⟩ := a2 w hw
    rw [abs_lt] at b1
    rw [abs_le] at b2 hs
    refine ⟨by linarith [b1.1], by linarith [b1.2], ?_⟩
    rw [abs_lt]; constructor <;> linarith [b2.1, b2.2, hs.1, hs.2]

/-- A column: `p < x < q` over `|s| ≤ 1/2`. -/
lemma col {p q : ℝ} (h0 : 0 ≤ p) (h1 : p < q) (h2 : q ≤ 6) :
    ∃ S B : Set Pl, (∀ w : Pl, |w.2| ≤ 1 / 2 → (w ∈ S ↔ p < w.1 ∧ w.1 < q) ∧
      (w ∈ B ↔ p ≤ w.1 ∧ w.1 ≤ q)) ∧ (∀ w ∈ B, p ≤ w.1 ∧ w.1 ≤ q) ∧
      (∀ w ∈ S, w ∈ B ∧ p < w.1 ∧ w.1 < q) ∧ (∀ w ∈ S, (p + q - w.1, -w.2) ∈ S) ∧
      Real Dom (HT S B fun w => (p + q - w.1, -w.2)) := by
  obtain ⟨S, B, a1, a2, a3, a4, a5⟩ := band (c := 0) (l := 1 / 2) (d := 1 / 200)
    (g₀ := (q - p) / 2) (g := fun _ => (q - p) / 2) (m := fun _ => -((p + q) / 2)) (by norm_num)
    (by norm_num) (by linarith) contDiff_const contDiff_const (fun _ => le_rfl) (fun _ => rfl)
  set f : Pl → Pl := fun w => (w.2, -w.1) with hf
  have ab : ∀ x : ℝ, |-x - -((p + q) / 2)| < (q - p) / 2 ↔ p < x ∧ x < q := fun x => by
    rw [abs_lt]; constructor <;> rintro ⟨b1, b2⟩ <;> constructor <;> linarith
  have ab' : ∀ x : ℝ, |-x - -((p + q) / 2)| ≤ (q - p) / 2 ↔ p ≤ x ∧ x ≤ q := fun x => by
    rw [abs_le]; constructor <;> rintro ⟨b1, b2⟩ <;> constructor <;> linarith
  have hB : ∀ w, f w ∈ B → w ∈ Dom := fun w hw => by
    obtain ⟨b1, b2⟩ := a2 _ hw
    simp only [hf, sub_zero] at b1
    rw [ab'] at b2
    exact ⟨by linarith [b2.1], by linarith [b2.2], b1.trans (by norm_num)⟩
  refine ⟨f ⁻¹' S, f ⁻¹' B, fun w hw => ?_, fun w hw => (ab' _).1 (a2 _ hw).2,
    fun w hw => ⟨(a3 _ hw).1, (ab _).1 (a3 _ hw).2⟩, fun w hw => ?_, ?_⟩
  · have := a1 (f w) (by simpa [hf] using hw)
    simp only [hf, ab, ab'] at this
    exact this
  · have := a4 _ hw
    simp only [hf] at this ⊢
    change ((-w.2, -(p + q - w.1)) : Pl) ∈ S
    convert this using 2 <;> ring
  · set O : Set Pl := {w | (-w.2, w.1) ∈ Dom} with hO
    have cO : Continuous fun w : Pl => ((-w.2, w.1) : Pl) := by fun_prop
    have bO : Bornology.IsBounded O := by
      refine (Metric.isBounded_closedBall (x := (0 : Pl)) (r := 7)).subset fun w hw => ?_
      obtain ⟨b1, b2, b3⟩ := hw
      simp only at b1 b2 b3
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_le (a := w.2)]
      exact ⟨by linarith, by linarith, by linarith⟩
    have := (a5 O (Dom_open.preimage cO) bO fun w hw => hB (-w.2, w.1) (by
      simpa [hf] using hw)).rot (U' := Dom) (fun w hw => by simpa [hO] using hw) Dom_bdd
    refine this.mono subset_rfl Dom_bdd ?_
    rintro w w' (⟨b1, b2⟩ | ⟨b1, b2⟩)
    · refine Or.inl ⟨b1, ?_⟩
      simp only [Prod.mk.injEq] at b2
      exact Prod.ext (by simp only; linarith [b2.2]) (by simp only; linarith [b2.1])
    · refine Or.inr ⟨b1, ?_⟩
      simp only [Prod.mk.injEq] at b2
      exact Prod.ext (by linarith [b2.2]) b2.1

/-- Both rows of the two columns `[a, a+u]`, `[b, b+u]` are half-turned about the centre of the
row; everything else is fixed. -/
def FR (a b u : ℝ) (w w' : Pl) : Prop :=
  (((a < w.1 ∧ w.1 < a + u) ∨ (b < w.1 ∧ w.1 < b + u)) ∧
    ((-(1 / 2) < w.2 ∧ w.2 < 0 ∧ w' = (a + b + u - w.1, -(1 / 2) - w.2)) ∨
      (0 < w.2 ∧ w.2 < 1 / 2 ∧ w' = (a + b + u - w.1, 1 / 2 - w.2)))) ∨
  (w' = w ∧ ¬(|w.2| ≤ 1 / 2 ∧ ((a ≤ w.1 ∧ w.1 ≤ a + u) ∨ (b ≤ w.1 ∧ w.1 ≤ b + u))))

/-- One 3-cycle of rectangles: `P` = row `s₀` of column `a`, sent up or down and across. -/
lemma cycle {a b u s₀ : ℝ} (h0 : 0 ≤ a) (hu : 0 < u) (hab : a + u ≤ b) (h2 : b + u ≤ 6)
    (hs : s₀ = 1 / 4 ∨ s₀ = -(1 / 4)) :
    ∃ SV BV SR BR : Set Pl,
      (∀ w : Pl, |w.2| ≤ 1 / 2 → (w ∈ SV ↔ a < w.1 ∧ w.1 < a + u) ∧
        (w ∈ BV ↔ a ≤ w.1 ∧ w.1 ≤ a + u)) ∧ (∀ w ∈ BV, a ≤ w.1 ∧ w.1 ≤ a + u) ∧
      (∀ w ∈ SV, w ∈ BV ∧ a < w.1 ∧ w.1 < a + u) ∧
      (∀ w : Pl, a ≤ w.1 → w.1 ≤ b + u → (w ∈ SR ↔ |w.2 - s₀| < 1 / 4) ∧
        (w ∈ BR ↔ |w.2 - s₀| ≤ 1 / 4)) ∧ (∀ w ∈ BR, |w.2 - s₀| ≤ 1 / 4) ∧
      (∀ w ∈ SR, w ∈ BR ∧ |w.2 - s₀| < 1 / 4) ∧
      Real Dom (CR SV BV (fun w => (2 * a + u - w.1, -w.2)) SR BR
        (fun w => (a + b + u - w.1, 2 * s₀ - w.2))) ∧
      Real Dom (CR SR BR (fun w => (a + b + u - w.1, 2 * s₀ - w.2)) SV BV
        (fun w => (2 * a + u - w.1, -w.2))) := by
  obtain ⟨SV, BV, v1, v2, v3, v4, v5⟩ := col (p := a) (q := a + u) h0 (by linarith) (by linarith)
  obtain ⟨SR, BR, r1, r2, r3, r4, r5⟩ := row (p := a) (q := b + u) (s₀ := s₀) h0 (by linarith) h2
    (by rcases hs with rfl | rfl <;> norm_num [abs_le])
  have e1 : (fun w : Pl => (a + (a + u) - w.1, -w.2)) = fun w => (2 * a + u - w.1, -w.2) := by
    funext w; ext <;> simp only; ring
  have e2 : (fun w : Pl => (a + (b + u) - w.1, 2 * s₀ - w.2)) =
      fun w => (a + b + u - w.1, 2 * s₀ - w.2) := by
    funext w; ext <;> simp only; ring
  rw [e1] at v5
  rw [e2] at r5
  have v4' : ∀ w ∈ SV, (2 * a + u - w.1, -w.2) ∈ SV := fun w hw => by
    have := v4 w hw; rwa [show a + (a + u) - w.1 = 2 * a + u - w.1 by ring] at this
  have r4' : ∀ w ∈ SR, (a + b + u - w.1, 2 * s₀ - w.2) ∈ SR := fun w hw => by
    have := r4 w hw; rwa [show a + (b + u) - w.1 = a + b + u - w.1 by ring] at this
  have dV : ∀ w ∈ SV ∩ SR, ((2 * a + u - w.1, -w.2) : Pl) ∉ SR := fun w hw h => by
    have h3 := abs_lt.1 (r3 _ hw.2).2
    have h4 := abs_lt.1 (r3 _ h).2
    simp only at h4
    rcases hs with rfl | rfl <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have dR : ∀ w ∈ SV ∩ SR, ((a + b + u - w.1, 2 * s₀ - w.2) : Pl) ∉ SV := fun w hw h => by
    have h3 := (v3 _ hw.1).2
    have h4 := (v3 _ h).2
    simp only at h4
    linarith [h3.1, h3.2, h4.1, h4.2]
  have iV : ∀ w : Pl, ((2 * a + u - (2 * a + u - w.1), - -w.2) : Pl) = w := fun w => by
    ext <;> simp
  have iR : ∀ w : Pl, ((a + b + u - (a + b + u - w.1), 2 * s₀ - (2 * s₀ - w.2)) : Pl) = w :=
    fun w => by ext <;> simp
  exact ⟨SV, BV, SR, BR, v1, v2, v3, r1, r2, r3,
    comm v5 r5 iV iR v4' r4' (fun w h => (v3 w h).1) (fun w h => (r3 w h).1) dV dR,
    comm r5 v5 iR iV r4' v4' (fun w h => (r3 w h).1) (fun w h => (v3 w h).1)
      (fun w hw => dR w hw.symm) (fun w hw => dV w hw.symm)⟩

/-- The first cycle: lower `a` → lower `b` → upper `a` → lower `a`. -/
def C1 (a b u : ℝ) (w w' : Pl) : Prop :=
  (a < w.1 ∧ w.1 < a + u ∧ -(1 / 2) < w.2 ∧ w.2 < 0 ∧ w' = (a + b + u - w.1, -(1 / 2) - w.2)) ∨
  (b < w.1 ∧ w.1 < b + u ∧ -(1 / 2) < w.2 ∧ w.2 < 0 ∧ w' = (w.1 - (b - a), w.2 + 1 / 2)) ∨
  (a < w.1 ∧ w.1 < a + u ∧ 0 < w.2 ∧ w.2 < 1 / 2 ∧ w' = (2 * a + u - w.1, -w.2)) ∨
  (w' = w ∧ ¬(a ≤ w.1 ∧ w.1 ≤ a + u ∧ |w.2| ≤ 1 / 2) ∧
    ¬(b ≤ w.1 ∧ w.1 ≤ b + u ∧ -(1 / 2) ≤ w.2 ∧ w.2 ≤ 0))

/-- The second cycle: lower `a` → upper `b` → upper `a` → lower `a`. -/
def C2 (a b u : ℝ) (w w' : Pl) : Prop :=
  (a < w.1 ∧ w.1 < a + u ∧ -(1 / 2) < w.2 ∧ w.2 < 0 ∧ w' = (w.1 + (b - a), w.2 + 1 / 2)) ∨
  (b < w.1 ∧ w.1 < b + u ∧ 0 < w.2 ∧ w.2 < 1 / 2 ∧ w' = (a + b + u - w.1, 1 / 2 - w.2)) ∨
  (a < w.1 ∧ w.1 < a + u ∧ 0 < w.2 ∧ w.2 < 1 / 2 ∧ w' = (2 * a + u - w.1, -w.2)) ∨
  (w' = w ∧ ¬(a ≤ w.1 ∧ w.1 ≤ a + u ∧ |w.2| ≤ 1 / 2) ∧
    ¬(b ≤ w.1 ∧ w.1 ≤ b + u ∧ 0 ≤ w.2 ∧ w.2 ≤ 1 / 2))

section
variable {a b u : ℝ} (h0 : 0 ≤ a) (hu : 0 < u) (hab : a + u ≤ b) (h2 : b + u ≤ 6)
include h0 hu hab h2

lemma real_C1 : Real Dom (C1 a b u) := by
  obtain ⟨SV, BV, SR, BR, v1, v2, v3, r1, r2, r3, h, -⟩ :=
    cycle h0 hu hab h2 (Or.inr rfl)
  refine h.mono subset_rfl Dom_bdd ?_
  have P : ∀ w ∈ SV ∩ SR, a < w.1 ∧ w.1 < a + u ∧ -(1 / 2) < w.2 ∧ w.2 < 0 := fun w hw => by
    have h3 := abs_lt.1 (r3 _ hw.2).2
    have h4 := (v3 _ hw.1).2
    exact ⟨h4.1, h4.2, by linarith [h3.1], by linarith [h3.2]⟩
  rintro w w' (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨rfl, p⟩)
  · obtain ⟨p1, p2, p3, p4⟩ := P _ p
    simp only at p1 p2 p3 p4
    exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, rfl⟩))
  · obtain ⟨p1, p2, p3, p4⟩ := P _ p
    exact Or.inl ⟨p1, p2, p3, p4, by ext <;> simp only; ring⟩
  · obtain ⟨p1, p2, p3, p4⟩ := P _ p
    simp only at p1 p2 p3 p4
    exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith,
      by ext <;> simp only <;> ring⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩))
    · rintro ⟨q1, q2, q3⟩
      have q4 := (v1 w' q3).2.2 ⟨q1, q2⟩
      have q5 := abs_le.1 q3
      rcases p with ⟨-, p2, p3⟩ | ⟨p1, -, -⟩ | ⟨p1, -⟩
      · rcases le_total w'.2 0 with q6 | q6
        · exact p3 ((r1 w' q1 (by linarith)).2.2 (by rw [abs_le]; constructor <;> linarith))
        · exact p2 ((r1 _ (by simp only; linarith) (by simp only; linarith)).2.2
            (by simp only; rw [abs_le]; constructor <;> linarith))
      · exact p1 q4
      · exact p1 q4
    · rintro ⟨q1, q2, q3, q4⟩
      have q5 : w' ∈ BR := (r1 w' (by linarith) q2).2.2 (by rw [abs_le]; constructor <;> linarith)
      rcases p with ⟨-, -, p3⟩ | ⟨-, -, p3⟩ | ⟨-, p3⟩
      · exact p3 q5
      · exact p3 ((v1 _ (by simp only; rw [abs_le]; constructor <;> linarith)).2.2
          ⟨by simp only; linarith, by simp only; linarith⟩)
      · exact p3 q5

lemma real_C2 : Real Dom (C2 a b u) := by
  obtain ⟨SV, BV, SR, BR, v1, v2, v3, r1, r2, r3, -, h⟩ :=
    cycle h0 hu hab h2 (Or.inl rfl)
  refine h.mono subset_rfl Dom_bdd ?_
  have P : ∀ w ∈ SR ∩ SV, a < w.1 ∧ w.1 < a + u ∧ 0 < w.2 ∧ w.2 < 1 / 2 := fun w hw => by
    have h3 := abs_lt.1 (r3 _ hw.1).2
    have h4 := (v3 _ hw.2).2
    exact ⟨h4.1, h4.2, by linarith [h3.1], by linarith [h3.2]⟩
  rintro w w' (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨rfl, p⟩)
  · obtain ⟨p1, p2, p3, p4⟩ := P _ p
    simp only at p1 p2 p3 p4
    exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith,
      by ext <;> simp only; ring⟩)
  · obtain ⟨p1, p2, p3, p4⟩ := P _ p
    exact Or.inr (Or.inr (Or.inl ⟨p1, p2, p3, p4, rfl⟩))
  · obtain ⟨p1, p2, p3, p4⟩ := P _ p
    simp only at p1 p2 p3 p4
    exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith,
      by ext <;> simp only <;> ring⟩
  · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩))
    · rintro ⟨q1, q2, q3⟩
      have q4 := (v1 w' q3).2.2 ⟨q1, q2⟩
      have q5 := abs_le.1 q3
      rcases p with ⟨-, -, p3⟩ | ⟨p1, -, p3⟩ | ⟨-, p3⟩
      · exact p3 q4
      · rcases le_total 0 w'.2 with q6 | q6
        · exact p1 ((r1 w' q1 (by linarith)).2.2 (by rw [abs_le]; constructor <;> linarith))
        · exact p3 ((r1 _ (by simp only; linarith) (by simp only; linarith)).2.2
            (by simp only; rw [abs_le]; constructor <;> linarith))
      · exact p3 q4
    · rintro ⟨q1, q2, q3, q4⟩
      have q5 : w' ∈ BR := (r1 w' (by linarith) q2).2.2 (by rw [abs_le]; constructor <;> linarith)
      rcases p with ⟨-, p2, -⟩ | ⟨p1, -, -⟩ | ⟨p1, -⟩
      · exact p2 ((v1 _ (by simp only; rw [abs_le]; constructor <;> linarith)).2.2
          ⟨by simp only; linarith, by simp only; linarith⟩)
      · exact p1 q5
      · exact p1 q5

theorem real_FR : Real Dom (FR a b u) := by
  refine ((real_C1 h0 hu hab h2).comp (real_C2 h0 hu hab h2)).mono subset_rfl Dom_bdd ?_
  rintro w w' ⟨v, h1, h3⟩
  rcases h1 with ⟨p1, p2, p3, p4, rfl⟩ | ⟨p1, p2, p3, p4, rfl⟩ | ⟨p1, p2, p3, p4, rfl⟩ |
    ⟨rfl, p1, p2⟩
  · rcases h3 with ⟨q1, q2, q3, q4, rfl⟩ | ⟨q1, q2, q3, q4, rfl⟩ | ⟨q1, q2, q3, q4, rfl⟩ |
      ⟨rfl, q1, q2⟩ <;> simp only at *
    · linarith
    · linarith
    · linarith
    · exact Or.inl ⟨Or.inl ⟨p1, p2⟩, Or.inl ⟨p3, p4, rfl⟩⟩
  · rcases h3 with ⟨q1, q2, q3, q4, rfl⟩ | ⟨q1, q2, q3, q4, rfl⟩ | ⟨q1, q2, q3, q4, rfl⟩ |
      ⟨rfl, q1, q2⟩ <;> simp only at *
    · linarith
    · linarith
    · exact Or.inl ⟨Or.inr ⟨p1, p2⟩, Or.inl ⟨p3, p4, by ext <;> simp only <;> ring⟩⟩
    · exact absurd ⟨by linarith, by linarith, by rw [abs_le]; constructor <;> linarith⟩ q1
  · rcases h3 with ⟨q1, q2, q3, q4, rfl⟩ | ⟨q1, q2, q3, q4, rfl⟩ | ⟨q1, q2, q3, q4, rfl⟩ |
      ⟨rfl, q1, q2⟩ <;> simp only at *
    · exact Or.inl ⟨Or.inl ⟨p1, p2⟩, Or.inr ⟨p3, p4, by ext <;> simp only <;> ring⟩⟩
    · linarith
    · linarith
    · exact absurd ⟨by linarith, by linarith, by rw [abs_le]; constructor <;> linarith⟩ q1
  · rcases h3 with ⟨q1, q2, q3, q4, rfl⟩ | ⟨q1, q2, q3, q4, rfl⟩ | ⟨q1, q2, q3, q4, rfl⟩ |
      ⟨rfl, q1, q2⟩
    · exact absurd ⟨q1.le, q2.le, by rw [abs_le]; constructor <;> linarith⟩ p1
    · exact Or.inl ⟨Or.inr ⟨q1, q2⟩, Or.inr ⟨q3, q4, rfl⟩⟩
    · exact absurd ⟨q1.le, q2.le, by rw [abs_le]; constructor <;> linarith⟩ p1
    · refine Or.inr ⟨rfl, ?_⟩
      rintro ⟨r1, r2 | r2⟩
      · exact p1 ⟨r2.1, r2.2, r1⟩
      · have r3 := abs_le.1 r1
        rcases le_total w'.2 0 with r4 | r4
        · exact p2 ⟨r2.1, r2.2, by linarith, r4⟩
        · exact q2 ⟨r2.1, r2.2, r4, r3.2⟩

end

/-- The two halves of the strip are exchanged by translation. -/
theorem real_shift : Real Dom fun w w' =>
    (|w.2| < 1 / 2 ∧ ((0 < w.1 ∧ w.1 < 3 ∧ w' = (w.1 + 3, w.2)) ∨
      (3 < w.1 ∧ w.1 < 6 ∧ w' = (w.1 - 3, w.2)))) ∨
    (w' = w ∧ ¬(0 ≤ w.1 ∧ w.1 ≤ 6 ∧ |w.2| ≤ 1 / 2)) := by
  have F1 := real_FR (a := 0) (b := 3) (u := 3) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have F2 := real_FR (a := 0) (b := 3 / 2) (u := 3 / 2) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  have F3 := real_FR (a := 3) (b := 9 / 2) (u := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ((F1.comp F2).comp F3).mono subset_rfl Dom_bdd ?_
  rintro w w' ⟨v₂, ⟨v₁, h1, h2⟩, h3⟩
  by_cases hw : 0 ≤ w.1 ∧ w.1 ≤ 6 ∧ |w.2| ≤ 1 / 2
  · obtain ⟨c1, c2, c3⟩ := hw
    have f1 : v₁.1 = 6 - w.1 ∧ 0 < w.1 ∧ w.1 < 6 ∧ w.1 ≠ 3 ∧
        ((-(1 / 2) < w.2 ∧ w.2 < 0 ∧ v₁.2 = -(1 / 2) - w.2) ∨
          (0 < w.2 ∧ w.2 < 1 / 2 ∧ v₁.2 = 1 / 2 - w.2)) := by
      rcases h1 with ⟨p1, p2⟩ | ⟨-, p1⟩
      · have : 0 < w.1 ∧ w.1 < 6 ∧ w.1 ≠ 3 := by
          rcases p1 with p1 | p1
          · exact ⟨p1.1, by linarith [p1.2], by linarith [p1.2] |> fun h : w.1 < 3 => h.ne⟩
          · exact ⟨by linarith [p1.1], by linarith [p1.2], p1.1.ne'⟩
        rcases p2 with ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩
        · exact ⟨by simp only; ring, this.1, this.2.1, this.2.2, Or.inl ⟨a1, a2, rfl⟩⟩
        · exact ⟨by simp only; ring, this.1, this.2.1, this.2.2, Or.inr ⟨a1, a2, rfl⟩⟩
      · exfalso; apply p1
        refine ⟨c3, ?_⟩
        rcases le_total w.1 3 with h | h
        · exact Or.inl ⟨c1, by linarith⟩
        · exact Or.inr ⟨h, by linarith⟩
    obtain ⟨e1, x0, x6, x3, e2⟩ := f1
    have hv1 : |v₁.2| ≤ 1 / 2 := by
      rw [abs_le]; rcases e2 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> constructor <;> linarith
    have hw2 : |w.2| < 1 / 2 := by
      rw [abs_lt]; rcases e2 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> constructor <;> linarith
    left
    refine ⟨hw2, ?_⟩
    rcases lt_or_gt_of_ne x3 with hx | hx
    · left
      -- the image is in the right half: untouched by the second, turned by the third
      have g2 : v₂ = v₁ := by
        rcases h2 with ⟨p1, -⟩ | ⟨p1, -⟩
        · rcases p1 with p1 | p1 <;> linarith [p1.2]
        · exact p1
      subst g2
      refine ⟨x0, hx, ?_⟩
      rcases h3 with ⟨-, p2⟩ | ⟨-, p1⟩
      · rcases p2 with ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ <;> rcases e2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
        · ext <;> simp only <;> linarith
        · linarith
        · linarith
        · ext <;> simp only <;> linarith
      · exfalso; apply p1
        refine ⟨hv1, ?_⟩
        rcases le_total v₂.1 (9 / 2) with h | h
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨h, by linarith⟩
    · right
      refine ⟨hx, x6, ?_⟩
      have g2 : v₂ = (3 - v₁.1, w.2) := by
        rcases h2 with ⟨-, p2⟩ | ⟨-, p1⟩
        · rcases p2 with ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ <;>
            rcases e2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
          · ext <;> simp only <;> linarith
          · linarith
          · linarith
          · ext <;> simp only <;> linarith
        · exfalso; apply p1
          refine ⟨hv1, ?_⟩
          rcases le_total v₁.1 (3 / 2) with h | h
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨h, by linarith⟩
      subst g2
      have g3 : w' = (3 - v₁.1, w.2) := by
        rcases h3 with ⟨p1, -⟩ | ⟨p1, -⟩
        · simp only at p1; rcases p1 with p1 | p1 <;> linarith [p1.1]
        · exact p1
      rw [g3]; ext <;> simp only; linarith
  · right
    have key : ∀ {p q r : ℝ} {x y : Pl}, FR p q r x y → 0 ≤ p → p + r ≤ q → 0 < r → q + r ≤ 6 →
        ¬(0 ≤ x.1 ∧ x.1 ≤ 6 ∧ |x.2| ≤ 1 / 2) → y = x := by
      rintro p q r x y (⟨p1, p2⟩ | ⟨p1, -⟩) g1 g2 g3 g4 hx
      · exfalso; apply hx
        have : |x.2| ≤ 1 / 2 := by
          rw [abs_le]
          rcases p2 with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;> constructor <;> linarith
        rcases p1 with p1 | p1
        · exact ⟨by linarith [p1.1], by linarith [p1.2], this⟩
        · exact ⟨by linarith [p1.1], by linarith [p1.2], this⟩
      · exact p1
    have k1 := key h1 le_rfl (by norm_num) (by norm_num) (by norm_num) hw
    subst k1
    have k2 := key h2 le_rfl (by norm_num) (by norm_num) (by norm_num) hw
    subst k2
    have k3 := key h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw
    exact ⟨k3, hw⟩

end Scottish110
