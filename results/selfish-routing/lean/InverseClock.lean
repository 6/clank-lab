import Reduction

/-! Convert rank-indexed arc volumes to physical time, using the same
inverse clock on all incidences of a vertex. -/
namespace Traffic.InverseClock

open Set

private theorem exists_rank {U : ℝ → ℝ}
    (hc : ContinuousOn U (Icc 0 1)) (hm : StrictMonoOn U (Icc 0 1)) :
    ∃ R : ℝ → ℝ, ∀ t, R t ∈ Icc (0 : ℝ) 1 ∧
      U (R t) = min (max t (U 0)) (U 1) := by
  have h01 := hm.monotoneOn (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h (t : ℝ) : ∃ z ∈ Icc (0 : ℝ) 1, U z = min (max t (U 0)) (U 1) :=
    intermediate_value_Icc zero_le_one hc
      ⟨le_min (le_max_right ..) h01, min_le_right ..⟩
  exact Classical.axiomOfChoice h

private theorem clip_gap {a b : ℝ} (hab : a ≤ b) (l r : ℝ) :
    min (max b l) r - min (max a l) r ≤ b - a := by
  have hmax : max b l - max a l ≤ b - a := by
    rcases le_total l b with h | h
    · rw [max_eq_left h]
      exact sub_le_sub_left (le_max_left a l) b
    · rw [max_eq_right h, max_eq_right (hab.trans h), sub_self]
      exact sub_nonneg.mpr hab
  rcases le_total (max a l) r with h | h
  · rw [min_eq_left h]
    exact (sub_le_sub_right (min_le_left ..) _).trans hmax
  · rw [min_eq_right h, min_eq_right (h.trans (max_le_max_right l hab)), sub_self]
    exact sub_nonneg.mpr hab

private theorem of_rank {U X R : ℝ → ℝ} {c : ℝ}
    (hm : StrictMonoOn U (Icc 0 1)) (hu : 0 ≤ U 0)
    (hx : X 0 = 0) (hc : 0 ≤ c)
    (hinc : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      0 ≤ X b - X a ∧ X b - X a ≤ c * (U b - U a))
    (hr : ∀ t, R t ∈ Icc (0 : ℝ) 1 ∧ U (R t) = min (max t (U 0)) (U 1)) :
    Network.Cumulative (fun t => X (R t)) ∧
    (∀ z ∈ Icc (0 : ℝ) 1, X (R (U z)) = X z) ∧
    (∀ t, t ≤ U 0 → X (R t) = 0) ∧
    (∀ t, U 1 ≤ t → X (R t) = X 1) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → X (R b) - X (R a) ≤ c * (b - a)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have early (t : ℝ) (ht : t ≤ U 0) : X (R t) = 0 := by
    have he : R t = 0 := hm.injOn (hr t).1 h0 (by
      rw [(hr t).2, max_eq_right ht, min_eq_left (hm.monotoneOn h0 h1 zero_le_one)])
    rw [he, hx]
  have bound (a b : ℝ) (hab : a ≤ b) :
      0 ≤ X (R b) - X (R a) ∧ X (R b) - X (R a) ≤ c * (b - a) := by
    have hle : R a ≤ R b := (hm.le_iff_le (hr a).1 (hr b).1).mp (by
      rw [(hr a).2, (hr b).2]
      exact min_le_min (max_le_max_right _ hab) le_rfl)
    obtain ⟨hn, hb⟩ := hinc _ _ (hr a).1 (hr b).1 hle
    refine ⟨hn, hb.trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
    rw [(hr a).2, (hr b).2]
    exact clip_gap hab _ _
  refine ⟨⟨early 0 hu, c, hc, fun a b _ => bound a b⟩, ?_, early, ?_,
    fun a b _ hab => (bound a b hab).2⟩
  · intro z hz
    apply congrArg X
    apply hm.injOn (hr _).1 hz
    rw [(hr _).2, max_eq_left (hm.monotoneOn h0 hz hz.1),
      min_eq_left (hm.monotoneOn hz h1 hz.2)]
  · intro t ht
    apply congrArg X
    apply hm.injOn (hr _).1 h1
    rw [(hr _).2, min_eq_right (ht.trans (le_max_left ..))]

/-- A rank volume with increments controlled by a clock has a cumulative
physical-time extension with the same bound. -/
theorem exists_cumulative {U X : ℝ → ℝ} {c : ℝ}
    (hcont : ContinuousOn U (Icc 0 1)) (hm : StrictMonoOn U (Icc 0 1))
    (hu : 0 ≤ U 0) (hx : X 0 = 0) (hc : 0 ≤ c)
    (hinc : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      0 ≤ X b - X a ∧ X b - X a ≤ c * (U b - U a)) :
    ∃ A : ℝ → ℝ, Network.Cumulative A ∧
      (∀ z ∈ Icc (0 : ℝ) 1, A (U z) = X z) ∧
      (∀ t, t ≤ U 0 → A t = 0) ∧
      (∀ t, U 1 ≤ t → A t = X 1) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → A b - A a ≤ c * (b - a)) := by
  obtain ⟨R, hr⟩ := exists_rank hcont hm
  exact ⟨fun t => X (R t), of_rank hm hu hx hc hinc hr⟩

/-- Arc arrivals use their tail clocks, and exits use their head clocks.
Each clock may have its own increment bound on each incident arc. -/
theorem exists_conserves {G : Network} {U : G.V → ℝ → ℝ} {X : G.E → ℝ → ℝ}
    (hcont : ∀ v, ContinuousOn (U v) (Icc 0 1))
    (hm : ∀ v, StrictMonoOn (U v) (Icc 0 1))
    (hu : ∀ v, 0 ≤ U v 0)
    (hs : ∀ z ∈ Icc (0 : ℝ) 1, U G.src z = z / G.rate)
    (hd : ∀ z ∈ Icc (0 : ℝ) 1, U G.dst z = z)
    (hx : ∀ e, X e 0 = 0)
    (htail : ∀ e, ∃ c : ℝ, 0 ≤ c ∧
      ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        0 ≤ X e b - X e a ∧ X e b - X e a ≤ c * (U (G.tail e) b - U (G.tail e) a))
    (hhead : ∀ e, ∃ c : ℝ, 0 ≤ c ∧
      ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        0 ≤ X e b - X e a ∧ X e b - X e a ≤ c * (U (G.head e) b - U (G.head e) a))
    (hdiv : ∀ z ∈ Icc (0 : ℝ) 1, G.div (fun e => X e z) = G.flux z) :
    ∃ A B : G.Curves, G.Conserves A B ∧ ∀ e,
      (Network.Cumulative (A e) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, A e (U (G.tail e) z) = X e z) ∧
        (∀ t, t ≤ U (G.tail e) 0 → A e t = 0) ∧
        (∀ t, U (G.tail e) 1 ≤ t → A e t = X e 1)) ∧
      (Network.Cumulative (B e) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, B e (U (G.head e) z) = X e z) ∧
        (∀ t, t ≤ U (G.head e) 0 → B e t = 0) ∧
        (∀ t, U (G.head e) 1 ≤ t → B e t = X e 1)) := by
  obtain ⟨R, hr⟩ := Classical.axiomOfChoice (fun v => exists_rank (hcont v) (hm v))
  refine ⟨fun e t => X e (R (G.tail e) t), fun e t => X e (R (G.head e) t), ?_, ?_⟩
  · intro t ht v
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have src : R G.src t = min (G.rate * t) 1 := by
      have h := (hr G.src t).2
      rw [hs _ (hr G.src t).1, hs _ h0, hs _ h1, zero_div, max_eq_left ht] at h
      apply (div_left_inj' G.ratePos.ne').mp
      rw [← min_div_div_right G.ratePos.le, mul_div_cancel_left₀ _ G.ratePos.ne']
      exact h
    have dst : R G.dst t = min t 1 := by
      have h := (hr G.dst t).2
      rw [hd _ (hr G.dst t).1, hd _ h0, hd _ h1, max_eq_left ht] at h
      exact h
    -- At vertex v every contributing summand is evaluated at R v t.
    trans G.div (fun e => X e (R v t)) v
    · apply Finset.sum_congr rfl
      intro e _
      apply congrArg₂ (· - ·)
      · by_cases h : G.tail e = v <;> simp [h]
      · by_cases h : G.head e = v <;> simp [h]
    · rw [hdiv _ (hr v t).1]
      unfold Network.flux
      apply congrArg₂ (· - ·)
      · by_cases h : v = G.src <;> simp [h, src]
      · by_cases h : v = G.dst <;> simp [h, dst]
  · intro e
    obtain ⟨ca, hca, ha⟩ := htail e
    obtain ⟨cb, hcb, hb⟩ := hhead e
    obtain ⟨ac, ai, al, ar, _⟩ := of_rank (hm _) (hu _) (hx e) hca ha (hr _)
    obtain ⟨bc, bi, bl, br, _⟩ := of_rank (hm _) (hu _) (hx e) hcb hb (hr _)
    exact ⟨⟨ac, ai, al, ar⟩, ⟨bc, bi, bl, br⟩⟩

end Traffic.InverseClock

#print axioms Traffic.InverseClock.exists_cumulative
#print axioms Traffic.InverseClock.exists_conserves
