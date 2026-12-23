import Segment

open Set Filter Topology MeasureTheory

namespace HofbauerBR
variable {g : Payoffs} {R Q : Fin 3 → ℝ → ℝ}

lemma forall_ne0 {p : Fin 3 → Prop} : (∀ k, k ≠ 0 → p k) ↔ p 1 ∧ p 2 :=
  ⟨fun H => ⟨H 1 (by decide), H 2 (by decide)⟩, fun H k hk => by
    fin_cases k; exacts [absurd rfl hk, H.1, H.2]⟩
lemma forall_ne1 {p : Fin 3 → Prop} : (∀ k, k ≠ 1 → p k) ↔ p 0 ∧ p 2 :=
  ⟨fun H => ⟨H 0 (by decide), H 2 (by decide)⟩, fun H k hk => by
    fin_cases k; exacts [H.1, absurd rfl hk, H.2]⟩
lemma forall_ne2 {p : Fin 3 → Prop} : (∀ k, k ≠ 2 → p k) ↔ p 0 ∧ p 1 :=
  ⟨fun H => ⟨H 0 (by decide), H 1 (by decide)⟩, fun H k hk => by
    fin_cases k; exacts [H.1, H.2, absurd rfl hk]⟩

lemma only0 {f : Fin 3 → ℝ → ℝ} {τ s : ℝ} (H : Only f 0 τ s) :
    f 0 s = f 0 τ + (s - τ) ∧ f 1 s = f 1 τ ∧ f 2 s = f 2 τ := by
  have a := H 0; have b := H 1; have c := H 2; simp at a b c; exact ⟨a, b, c⟩
lemma only1 {f : Fin 3 → ℝ → ℝ} {τ s : ℝ} (H : Only f 1 τ s) :
    f 0 s = f 0 τ ∧ f 1 s = f 1 τ + (s - τ) ∧ f 2 s = f 2 τ := by
  have a := H 0; have b := H 1; have c := H 2; simp at a b c; exact ⟨a, b, c⟩
lemma only2 {f : Fin 3 → ℝ → ℝ} {τ s : ℝ} (H : Only f 2 τ s) :
    f 0 s = f 0 τ ∧ f 1 s = f 1 τ ∧ f 2 s = f 2 τ + (s - τ) := by
  have a := H 0; have b := H 1; have c := H 2; simp at a b c; exact ⟨a, b, c⟩

/-- Ways in which pure play of `(i, j)` can be forced at a time. -/
def Begins (g : Payoffs) (R Q : Fin 3 → ℝ → ℝ) (i j : Fin 3) (τ τ' : ℝ) : Prop :=
  (∀ i', i' ≠ i → U g Q i' τ < U g Q i τ) ∨ (∀ j', j' ≠ j → V g R j' τ < V g R j τ) ∨
  ∃ δ > 0, ∀ s ∈ Icc τ (τ + δ), s ≤ τ' → Only R i τ s ∧ Only Q j τ s

lemma Play.segment' (h : Play g R Q) (i j : Fin 3) {τ τ' : ℝ} (h0 : 0 ≤ τ)
    (hb : Begins g R Q i j τ τ')
    (hu : ∀ s ∈ Ioo τ τ', Only Q j τ s → ∀ i', i' ≠ i → U g Q i' s < U g Q i s)
    (hv : ∀ s ∈ Ioo τ τ', Only R i τ s → ∀ j', j' ≠ j → V g R j' s < V g R j s) :
    ∀ s ∈ Icc τ τ', Only R i τ s ∧ Only Q j τ s := by
  rcases hb with hb | hb | hb
  · exact h.segment i j h0 (h.start_row i j h0 hb hv) hu hv
  · exact h.segment i j h0 (h.start_col i j h0 hb hu) hu hv
  · exact h.segment i j h0 hb hu hv

lemma Play.flow00 (h : Play g R Q) {τ τ' : ℝ} (h0 : 0 ≤ τ) (hb : Begins g R Q 0 0 τ τ')
    (u0 : ∀ s ∈ Ioo τ τ', U g Q 1 τ < U g Q 0 τ + g.a * (s - τ))
    (u1 : ∀ s ∈ Ioo τ τ', U g Q 2 τ < U g Q 0 τ + g.a * (s - τ))
    (v0 : ∀ s ∈ Ioo τ τ', V g R 1 τ + g.e * (s - τ) < V g R 0 τ)
    (v1 : ∀ s ∈ Ioo τ τ', V g R 2 τ + g.f * (s - τ) < V g R 0 τ)
    : ∀ s ∈ Icc τ τ',
      U g Q 0 s = U g Q 0 τ + g.a * (s - τ) ∧ U g Q 1 s = U g Q 1 τ ∧ U g Q 2 s = U g Q 2 τ ∧
      V g R 0 s = V g R 0 τ ∧ V g R 1 s = V g R 1 τ + g.e * (s - τ) ∧ V g R 2 s = V g R 2 τ + g.f * (s - τ) := by
  intro s hs
  obtain ⟨r, q⟩ := h.segment' 0 0 h0 hb
    (fun s hs o => forall_ne0.2 (by
      have a := u0 s hs; have b := u1 s hs; obtain ⟨c0, c1, c2⟩ := only0 o
      simp only [U0, U1, U2] at *; rw [c0, c1, c2]; constructor <;> linarith))
    (fun s hs o => forall_ne0.2 (by
      have a := v0 s hs; have b := v1 s hs; obtain ⟨c0, c1, c2⟩ := only0 o
      simp only [V0, V1, V2] at *; rw [c0, c1, c2]; constructor <;> linarith)) s hs
  obtain ⟨c0, c1, c2⟩ := only0 q; obtain ⟨d0, d1, d2⟩ := only0 r
  simp only [U0, U1, U2, V0, V1, V2]
  rw [c0, c1, c2, d0, d1, d2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma Play.flow01 (h : Play g R Q) {τ τ' : ℝ} (h0 : 0 ≤ τ) (hb : Begins g R Q 0 1 τ τ')
    (u0 : ∀ s ∈ Ioo τ τ', U g Q 1 τ + g.L * (s - τ) < U g Q 0 τ + g.α * (s - τ))
    (u1 : ∀ s ∈ Ioo τ τ', U g Q 2 τ < U g Q 0 τ + g.α * (s - τ))
    (v0 : ∀ s ∈ Ioo τ τ', V g R 0 τ < V g R 1 τ + g.e * (s - τ))
    (v1 : ∀ s ∈ Ioo τ τ', V g R 2 τ + g.f * (s - τ) < V g R 1 τ + g.e * (s - τ))
    : ∀ s ∈ Icc τ τ',
      U g Q 0 s = U g Q 0 τ + g.α * (s - τ) ∧ U g Q 1 s = U g Q 1 τ + g.L * (s - τ) ∧ U g Q 2 s = U g Q 2 τ ∧
      V g R 0 s = V g R 0 τ ∧ V g R 1 s = V g R 1 τ + g.e * (s - τ) ∧ V g R 2 s = V g R 2 τ + g.f * (s - τ) := by
  intro s hs
  obtain ⟨r, q⟩ := h.segment' 0 1 h0 hb
    (fun s hs o => forall_ne0.2 (by
      have a := u0 s hs; have b := u1 s hs; obtain ⟨c0, c1, c2⟩ := only1 o
      simp only [U0, U1, U2] at *; rw [c0, c1, c2]; constructor <;> linarith))
    (fun s hs o => forall_ne1.2 (by
      have a := v0 s hs; have b := v1 s hs; obtain ⟨c0, c1, c2⟩ := only0 o
      simp only [V0, V1, V2] at *; rw [c0, c1, c2]; constructor <;> linarith)) s hs
  obtain ⟨c0, c1, c2⟩ := only1 q; obtain ⟨d0, d1, d2⟩ := only0 r
  simp only [U0, U1, U2, V0, V1, V2]
  rw [c0, c1, c2, d0, d1, d2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma Play.flow11 (h : Play g R Q) {τ τ' : ℝ} (h0 : 0 ≤ τ) (hb : Begins g R Q 1 1 τ τ')
    (u0 : ∀ s ∈ Ioo τ τ', U g Q 0 τ + g.α * (s - τ) < U g Q 1 τ + g.L * (s - τ))
    (u1 : ∀ s ∈ Ioo τ τ', U g Q 2 τ < U g Q 1 τ + g.L * (s - τ))
    (v0 : ∀ s ∈ Ioo τ τ', V g R 0 τ < V g R 1 τ)
    (v1 : ∀ s ∈ Ioo τ τ', V g R 2 τ + 5 * (s - τ) < V g R 1 τ)
    : ∀ s ∈ Icc τ τ',
      U g Q 0 s = U g Q 0 τ + g.α * (s - τ) ∧ U g Q 1 s = U g Q 1 τ + g.L * (s - τ) ∧ U g Q 2 s = U g Q 2 τ ∧
      V g R 0 s = V g R 0 τ ∧ V g R 1 s = V g R 1 τ ∧ V g R 2 s = V g R 2 τ + 5 * (s - τ) := by
  intro s hs
  obtain ⟨r, q⟩ := h.segment' 1 1 h0 hb
    (fun s hs o => forall_ne1.2 (by
      have a := u0 s hs; have b := u1 s hs; obtain ⟨c0, c1, c2⟩ := only1 o
      simp only [U0, U1, U2] at *; rw [c0, c1, c2]; constructor <;> linarith))
    (fun s hs o => forall_ne1.2 (by
      have a := v0 s hs; have b := v1 s hs; obtain ⟨c0, c1, c2⟩ := only1 o
      simp only [V0, V1, V2] at *; rw [c0, c1, c2]; constructor <;> linarith)) s hs
  obtain ⟨c0, c1, c2⟩ := only1 q; obtain ⟨d0, d1, d2⟩ := only1 r
  simp only [U0, U1, U2, V0, V1, V2]
  rw [c0, c1, c2, d0, d1, d2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma Play.flow12 (h : Play g R Q) {τ τ' : ℝ} (h0 : 0 ≤ τ) (hb : Begins g R Q 1 2 τ τ')
    (u0 : ∀ s ∈ Ioo τ τ', U g Q 0 τ + g.β * (s - τ) < U g Q 1 τ)
    (u1 : ∀ s ∈ Ioo τ τ', U g Q 2 τ + 210 * (s - τ) < U g Q 1 τ)
    (v0 : ∀ s ∈ Ioo τ τ', V g R 0 τ < V g R 2 τ + 5 * (s - τ))
    (v1 : ∀ s ∈ Ioo τ τ', V g R 1 τ < V g R 2 τ + 5 * (s - τ))
    : ∀ s ∈ Icc τ τ',
      U g Q 0 s = U g Q 0 τ + g.β * (s - τ) ∧ U g Q 1 s = U g Q 1 τ ∧ U g Q 2 s = U g Q 2 τ + 210 * (s - τ) ∧
      V g R 0 s = V g R 0 τ ∧ V g R 1 s = V g R 1 τ ∧ V g R 2 s = V g R 2 τ + 5 * (s - τ) := by
  intro s hs
  obtain ⟨r, q⟩ := h.segment' 1 2 h0 hb
    (fun s hs o => forall_ne1.2 (by
      have a := u0 s hs; have b := u1 s hs; obtain ⟨c0, c1, c2⟩ := only2 o
      simp only [U0, U1, U2] at *; rw [c0, c1, c2]; constructor <;> linarith))
    (fun s hs o => forall_ne2.2 (by
      have a := v0 s hs; have b := v1 s hs; obtain ⟨c0, c1, c2⟩ := only1 o
      simp only [V0, V1, V2] at *; rw [c0, c1, c2]; constructor <;> linarith)) s hs
  obtain ⟨c0, c1, c2⟩ := only2 q; obtain ⟨d0, d1, d2⟩ := only1 r
  simp only [U0, U1, U2, V0, V1, V2]
  rw [c0, c1, c2, d0, d1, d2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma Play.flow22 (h : Play g R Q) {τ τ' : ℝ} (h0 : 0 ≤ τ) (hb : Begins g R Q 2 2 τ τ')
    (u0 : ∀ s ∈ Ioo τ τ', U g Q 0 τ + g.β * (s - τ) < U g Q 2 τ + 210 * (s - τ))
    (u1 : ∀ s ∈ Ioo τ τ', U g Q 1 τ < U g Q 2 τ + 210 * (s - τ))
    (v0 : ∀ s ∈ Ioo τ τ', V g R 0 τ + g.C * (s - τ) < V g R 2 τ)
    (v1 : ∀ s ∈ Ioo τ τ', V g R 1 τ < V g R 2 τ)
    : ∀ s ∈ Icc τ τ',
      U g Q 0 s = U g Q 0 τ + g.β * (s - τ) ∧ U g Q 1 s = U g Q 1 τ ∧ U g Q 2 s = U g Q 2 τ + 210 * (s - τ) ∧
      V g R 0 s = V g R 0 τ + g.C * (s - τ) ∧ V g R 1 s = V g R 1 τ ∧ V g R 2 s = V g R 2 τ := by
  intro s hs
  obtain ⟨r, q⟩ := h.segment' 2 2 h0 hb
    (fun s hs o => forall_ne2.2 (by
      have a := u0 s hs; have b := u1 s hs; obtain ⟨c0, c1, c2⟩ := only2 o
      simp only [U0, U1, U2] at *; rw [c0, c1, c2]; constructor <;> linarith))
    (fun s hs o => forall_ne2.2 (by
      have a := v0 s hs; have b := v1 s hs; obtain ⟨c0, c1, c2⟩ := only2 o
      simp only [V0, V1, V2] at *; rw [c0, c1, c2]; constructor <;> linarith)) s hs
  obtain ⟨c0, c1, c2⟩ := only2 q; obtain ⟨d0, d1, d2⟩ := only2 r
  simp only [U0, U1, U2, V0, V1, V2]
  rw [c0, c1, c2, d0, d1, d2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma Play.flow20 (h : Play g R Q) {τ τ' : ℝ} (h0 : 0 ≤ τ) (hb : Begins g R Q 2 0 τ τ')
    (u0 : ∀ s ∈ Ioo τ τ', U g Q 0 τ + g.a * (s - τ) < U g Q 2 τ)
    (u1 : ∀ s ∈ Ioo τ τ', U g Q 1 τ < U g Q 2 τ)
    (v0 : ∀ s ∈ Ioo τ τ', V g R 1 τ < V g R 0 τ + g.C * (s - τ))
    (v1 : ∀ s ∈ Ioo τ τ', V g R 2 τ < V g R 0 τ + g.C * (s - τ))
    : ∀ s ∈ Icc τ τ',
      U g Q 0 s = U g Q 0 τ + g.a * (s - τ) ∧ U g Q 1 s = U g Q 1 τ ∧ U g Q 2 s = U g Q 2 τ ∧
      V g R 0 s = V g R 0 τ + g.C * (s - τ) ∧ V g R 1 s = V g R 1 τ ∧ V g R 2 s = V g R 2 τ := by
  intro s hs
  obtain ⟨r, q⟩ := h.segment' 2 0 h0 hb
    (fun s hs o => forall_ne2.2 (by
      have a := u0 s hs; have b := u1 s hs; obtain ⟨c0, c1, c2⟩ := only0 o
      simp only [U0, U1, U2] at *; rw [c0, c1, c2]; constructor <;> linarith))
    (fun s hs o => forall_ne0.2 (by
      have a := v0 s hs; have b := v1 s hs; obtain ⟨c0, c1, c2⟩ := only2 o
      simp only [V0, V1, V2] at *; rw [c0, c1, c2]; constructor <;> linarith)) s hs
  obtain ⟨c0, c1, c2⟩ := only0 q; obtain ⟨d0, d1, d2⟩ := only2 r
  simp only [U0, U1, U2, V0, V1, V2]
  rw [c0, c1, c2, d0, d1, d2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma Play.flow02 (h : Play g R Q) {τ τ' : ℝ} (h0 : 0 ≤ τ) (hb : Begins g R Q 0 2 τ τ')
    (u0 : ∀ s ∈ Ioo τ τ', U g Q 1 τ < U g Q 0 τ + g.β * (s - τ))
    (u1 : ∀ s ∈ Ioo τ τ', U g Q 2 τ + 210 * (s - τ) < U g Q 0 τ + g.β * (s - τ))
    (v0 : ∀ s ∈ Ioo τ τ', V g R 0 τ < V g R 2 τ + g.f * (s - τ))
    (v1 : ∀ s ∈ Ioo τ τ', V g R 1 τ + g.e * (s - τ) < V g R 2 τ + g.f * (s - τ))
    : ∀ s ∈ Icc τ τ',
      U g Q 0 s = U g Q 0 τ + g.β * (s - τ) ∧ U g Q 1 s = U g Q 1 τ ∧ U g Q 2 s = U g Q 2 τ + 210 * (s - τ) ∧
      V g R 0 s = V g R 0 τ ∧ V g R 1 s = V g R 1 τ + g.e * (s - τ) ∧ V g R 2 s = V g R 2 τ + g.f * (s - τ) := by
  intro s hs
  obtain ⟨r, q⟩ := h.segment' 0 2 h0 hb
    (fun s hs o => forall_ne0.2 (by
      have a := u0 s hs; have b := u1 s hs; obtain ⟨c0, c1, c2⟩ := only2 o
      simp only [U0, U1, U2] at *; rw [c0, c1, c2]; constructor <;> linarith))
    (fun s hs o => forall_ne2.2 (by
      have a := v0 s hs; have b := v1 s hs; obtain ⟨c0, c1, c2⟩ := only0 o
      simp only [V0, V1, V2] at *; rw [c0, c1, c2]; constructor <;> linarith)) s hs
  obtain ⟨c0, c1, c2⟩ := only2 q; obtain ⟨d0, d1, d2⟩ := only0 r
  simp only [U0, U1, U2, V0, V1, V2]
  rw [c0, c1, c2, d0, d1, d2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end HofbauerBR
