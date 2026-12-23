import Hks.Runs

/-! Overlapping squares and rigid tilings. -/

namespace HKS.Proof
open HKS

theorem seg_period {α : Type} (x : ℤ → α) (c : ℤ) (n t : ℕ) :
    (seg x c n).HasPeriod t ↔ ∀ i : ℕ, i + t < n → x (c + i) = x (c + i + t) := by
  rw [List.hasPeriod_iff_getElem?]
  constructor
  · intro H i hi
    have := H i (by rw [seg_length]; omega)
    rw [seg_getElem? _ _ _ _ (by omega), seg_getElem? _ _ _ _ (by omega)] at this
    simpa [add_assoc] using this
  · intro H i hi
    rw [seg_length] at hi
    rw [seg_getElem? _ _ _ _ (by omega), seg_getElem? _ _ _ _ (by omega), H i (by omega)]
    simp [add_assoc]

theorem G2_squares :
    ∀ (x : ℤ → X) (K : ℕ), 0 < K →
      (∀ c n t, 0 < t → (seg x c n).HasPeriod t → n ≤ K * t) →
      ∀ (c₁ c₂ : ℤ) (t₁ t₂ : ℕ),
        (seg x c₁ (2 * t₁)).HasPeriod t₁ → (seg x c₂ (2 * t₂)).HasPeriod t₂ →
        10 * K * |c₁ - c₂| < t₂ → 10 * K * |(t₁ : ℤ) - t₂| < t₂ → t₁ = t₂ := by
  intro x K hK run c₁ c₂ t₁ t₂ h1 h2 b1 b2
  rw [seg_period] at h1 h2
  have K1 : (1 : ℤ) ≤ K := by exact_mod_cast hK
  -- one statement for both orders of the periods
  have key : ∀ (a b : ℕ) (Δ : ℕ) (m : ℤ) (M : ℕ), a + Δ = b → 0 < Δ →
      (∀ j : ℕ, j < M → x (m + j) = x (m + j + a) ∧ x (m + j) = x (m + j + b)) →
      M + Δ ≤ K * Δ := by
    intro a b Δ m M hab hΔ H
    apply run (m + a) (M + Δ) Δ hΔ
    rw [seg_period]
    intro i hi
    obtain ⟨u1, u2⟩ := H i (by omega)
    rw [show m + (a : ℤ) + i = m + i + a by ring, ← u1, u2]
    congr 1; omega
  by_contra hne
  obtain ⟨m, hm⟩ : ∃ m, m = max c₁ c₂ := ⟨_, rfl⟩
  have a0 := abs_nonneg (c₁ - c₂); have a1 := le_abs_self (c₁ - c₂)
  have a2 := neg_abs_le (c₁ - c₂)
  have d0 := abs_nonneg ((t₁ : ℤ) - t₂); have d1 := le_abs_self ((t₁ : ℤ) - t₂)
  have d2 := neg_abs_le ((t₁ : ℤ) - t₂)
  set p := |c₁ - c₂|
  set q := |(t₁ : ℤ) - t₂| with hq
  have p1 : 10 * p ≤ 10 * K * p := by nlinarith
  have q1 : 10 * q ≤ 10 * K * q := by nlinarith
  obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (t₂ : ℤ) - q - p by omega)
  have H : ∀ j : ℕ, j < M → x (m + j) = x (m + j + t₁) ∧ x (m + j) = x (m + j + t₂) := by
    intro j hj
    obtain ⟨r1, hr1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - c₁ by omega)
    obtain ⟨r2, hr2⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - c₂ by omega)
    have e1 := h1 (r1 + j) (by omega)
    have e2 := h2 (r2 + j) (by omega)
    push_cast at e1 e2
    rw [show c₁ + ((r1 : ℤ) + j) = m + j by omega] at e1
    rw [show c₂ + ((r2 : ℤ) + j) = m + j by omega] at e2
    exact ⟨e1, e2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := key t₁ t₂ (t₂ - t₁) m M (by omega) (by omega) H
    have q2 : ((t₂ - t₁ : ℕ) : ℤ) = q := by
      rw [hq, abs_of_nonpos (by omega)]; omega
    have : (M : ℤ) + ((t₂ - t₁ : ℕ) : ℤ) ≤ K * ((t₂ - t₁ : ℕ) : ℤ) := by exact_mod_cast this
    rw [q2] at this
    nlinarith
  · have := key t₂ t₁ (t₁ - t₂) m M (by omega) (by omega) fun j hj => (H j hj).symm
    have q2 : ((t₁ - t₂ : ℕ) : ℤ) = q := by
      rw [hq, abs_of_nonneg (by omega)]; omega
    have : (M : ℤ) + ((t₁ - t₂ : ℕ) : ℤ) ≤ K * ((t₁ - t₂ : ℕ) : ℤ) := by exact_mod_cast this
    rw [q2] at this
    nlinarith

theorem sum_flat (A : Y → ℤ) (w : List Y) :
    ((w.flatMap h).map A).sum = (w.map fun l => ((h l).map A).sum).sum := by
  induction w with
  | nil => simp
  | cons l w ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

theorem G3_cancel :
    ∀ (k : ℕ) (A B : Y → ℤ),
      (∀ l, ((it h k l).map A).sum = ((it h k l).map B).sum) → A = B := by
  intro k
  induction k with
  | zero => intro A B H; funext l; simpa [it] using H l
  | succ k ih =>
    intro A B H
    have := ih (fun l => ((h l).map A).sum) (fun l => ((h l).map B).sum) fun l => by
      have := H l
      rwa [iterSucc, sum_flat, sum_flat] at this
    have e1 := congrFun this .i; have e2 := congrFun this .j
    have e3 := congrFun this .a; have e4 := congrFun this .b
    simp only [h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2 e3 e4
    funext l; cases l <;> omega

theorem drift {y : ℤ → Y} {x : ℤ → X} {φ ψ : Y → W} {κ κ' : ℤ → ℤ} (I : Img φ y x κ)
    (I' : Img ψ y x κ') (δ : ℕ) (H : ∀ l, |((φ l).length : ℤ) - (ψ l).length| ≤ δ) (c : ℤ) :
    |(κ c - κ' c) - (κ 0 - κ' 0)| ≤ |c| * δ := by
  have st : ∀ c, |(κ (c + 1) - κ' (c + 1)) - (κ c - κ' c)| ≤ δ := by
    intro c
    have := H (y c)
    rw [I.step, I'.step]
    convert this using 2; ring
  induction c using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have a := st n
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ n)] at ih
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℤ) + 1)]
    rw [abs_le] at *
    constructor <;> linarith
  | pred n ih =>
    have a := st (-n - 1)
    rw [sub_add_cancel] at a
    rw [abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ n)] at ih
    rw [show -(n : ℤ) - 1 = -(n + 1) by ring, abs_neg,
      abs_of_nonneg (by omega : (0 : ℤ) ≤ (n : ℤ) + 1), ← show -(n : ℤ) - 1 = -(n + 1) by ring]
    rw [abs_le] at *
    constructor <;> linarith

/-- A doubled letter gives a square in the image. -/
theorem square {y : ℤ → Y} {x : ℤ → X} {φ : Y → W} {κ : ℤ → ℤ} (I : Img φ y x κ) (c : ℤ)
    (hy : y c = y (c + 1)) :
    (seg x (κ c) (2 * (φ (y c)).length)).HasPeriod (φ (y c)).length := by
  rw [seg_period]
  intro i hi
  have e1 := I.at c i (by omega)
  have e2 := I.at (c + 1) i (by rw [← hy]; omega)
  rw [I.step] at e2
  rw [e1, show κ c + (i : ℤ) + (φ (y c)).length = κ c + (φ (y c)).length + i by ring, e2]
  simp only [hy]

theorem G4a_rigid :
    ∀ (y : ℤ → Y) (x : ℤ → X) (K B δ : ℕ) (φ ψ : Y → W) (κ κ' : ℤ → ℤ), 0 < K →
      (∀ c n t, 0 < t → (seg x c n).HasPeriod t → n ≤ K * t) →
      (∀ l, ∃ c : ℤ, |c| ≤ B ∧ y c = l ∧ y (c + 1) = l) →
      Img φ y x κ → Img ψ y x κ' → |κ 0 - κ' 0| ≤ δ →
      (∀ l, |((φ l).length : ℤ) - (ψ l).length| ≤ δ) →
      (∀ l, 10 * K * (B + 2) * δ < (ψ l).length) →
      ∀ l, (φ l).length = (ψ l).length := by
  intro y x K B δ φ ψ κ κ' hK run dbl I I' h0 hd hb l
  obtain ⟨c, hc, y1, y2⟩ := dbl l
  have s1 := square I c (by rw [y1, y2])
  have s2 := square I' c (by rw [y1, y2])
  rw [y1] at s1 s2
  have dr := drift I I' δ hd c
  have dc : |κ c - κ' c| ≤ (B + 1) * δ := by
    have : |c| * (δ : ℤ) ≤ B * δ := mul_le_mul_of_nonneg_right hc (by positivity)
    rw [abs_le] at *
    constructor <;> linarith
  have hb' : 10 * (K : ℤ) * (B + 2) * δ < (ψ l).length := by exact_mod_cast hb l
  have K0 : (0 : ℤ) < K := by exact_mod_cast hK
  have B0 : (0 : ℤ) ≤ B := by positivity
  have δ0 : (0 : ℤ) ≤ δ := by positivity
  refine G2_squares x K hK run _ _ _ _ s1 s2 ?_ ?_
  · refine lt_of_le_of_lt ?_ hb'
    calc 10 * (K : ℤ) * |κ c - κ' c| ≤ 10 * K * ((B + 1) * δ) := by gcongr
      _ ≤ 10 * K * (B + 2) * δ := by nlinarith [mul_nonneg K0.le δ0]
  · refine lt_of_le_of_lt ?_ hb'
    calc 10 * (K : ℤ) * |((φ l).length : ℤ) - (ψ l).length| ≤ 10 * K * δ := by
          gcongr; exact hd l
      _ ≤ 10 * K * (B + 2) * δ := by
          nlinarith [mul_nonneg K0.le δ0, mul_nonneg (mul_nonneg K0.le δ0) B0]

end HKS.Proof
