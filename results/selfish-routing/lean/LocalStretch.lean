import ExRoads

/-! Local price bounds around a position with sparse exceptions. -/
namespace Traffic.ExRoads
noncomputable section
open Finset

variable {m : ℕ} {g : Grid}

/-- Charge the possible excesses to E, and subtract a guaranteed saving on
the K consecutive positions starting at t. E may include positions outside the
stretch or in the saving block. -/
private lemma paid_stretch {X : Profile m} {r b U : ℝ} {l n t K : ℕ}
    {E : Finset (Fin m)} (hl : l ≤ t) (ht : t + K ≤ n) (hn : n ≤ m)
    (hr : 0 ≤ r) (hU : 0 ≤ U) (pay : (E.card : ℝ) * U ≤ (K : ℝ) * (r - b))
    (cheap : ∀ i : Fin m, t ≤ i.val → i.val < t + K → X i ≤ b)
    (upper : ∀ i : Fin m, l ≤ i.val → i.val < n → X i ≤ r ∨ i ∈ E ∧ X i ≤ U) :
    stamp X n - stamp X l ≤ stamp (flat m r) n - stamp (flat m r) l := by
  let f : Fin K → Fin m := fun z => ⟨t + z.val, by omega⟩
  have inj : Function.Injective f := by
    intro z w h
    have he : t + z.val = t + w.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel he)
  let B := univ.image f
  have hc : B.card = K := by rw [show B = univ.image f from rfl, card_image_of_injective _ inj]; simp
  have budget : (0 : ℝ) ≤ ∑ i : Fin m,
      ((if i ∈ B then r - b else 0) - (if i ∈ E then U else 0)) := by
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
    simpa [nsmul_eq_mul, hc, mul_sub] using sub_nonneg.mpr pay
  unfold stamp
  rw [← sub_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sub_nonneg.mp
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine budget.trans (sum_le_sum ?_)
  intro i _
  have he : 0 ≤ if i ∈ E then U else 0 := by split <;> first | exact hU | exact le_rfl
  by_cases hi : i ∈ B
  · obtain ⟨z, _, hz⟩ := mem_image.mp hi
    have hv : t + z.val = i.val := congrArg Fin.val hz
    have hx := cheap i (by omega) (by omega)
    simp only [ite_eq_left hi, ite_eq_left (show i.val < n by omega), ite_eq_right (show ¬ i.val < l by omega),
      flat, sub_zero]
    linarith only [he, hx]
  rw [ite_eq_right hi]
  by_cases hil : i.val < l
  · simp only [ite_eq_left hil, ite_eq_left (show i.val < n by omega), sub_self]
    exact sub_nonpos.mpr he
  by_cases hin : i.val < n
  · simp only [ite_eq_right hil, ite_eq_left hin, flat, sub_zero]
    rcases upper i (by omega) hin with hx | ⟨hiE, hx⟩
    · linarith only [he, hx]
    · rw [ite_eq_left hiE]
      linarith only [hr, hx]
  simp only [ite_eq_right hil, ite_eq_right hin, sub_self]
  exact sub_nonpos.mpr he

variable {Φ : Prices g.m} {c : Cuts g.m} {X : Profile g.m} {a b d u U : ℝ}
    {j : Fin g.m} {K J : ℕ} {E : Finset (Fin g.m)}

section
variable (h : Tests g Φ) (H : Shape g c X a d u U)
    (ha : a ∈ g.S) (hub : u ≤ b) (hba : b ≤ a)
    (hmid : c.mid = j.val - 2*K) (hstop : c.stop = min g.m (j.val + 1 + K))
    (hfit : 2*K ≤ j.val)
    (hfirst : ∀ i : Fin g.m, c.mid ≤ i.val → i.val < j.val - K → X i ≤ b)
    (hsecond : ∀ i : Fin g.m, j.val - K ≤ i.val → i.val < j.val + 1 → i ∉ E → X i ≤ b)
    (hrec : ∀ i : Fin g.m, j.val + 1 ≤ i.val → i.val < c.stop → X i = u)
    (hcard : E.card ≤ J + 1) (hpay : ((J : ℝ) + 1) * U ≤ (K : ℝ) * (a - b))

include h H ha hub hba hmid hstop hfit hfirst hsecond hrec hcard hpay

/-- The same stretch tests work for any envelope with the ordered walk's
pointwise comparison property. -/
theorem localBounds_of_upper {W : Profile g.m}
    (upper : ∀ p, g.has p → ∀ i, p i ≤ d →
      (∀ k ≤ i.val, stamp p i.val - stamp p k ≤ ((i.val : ℝ)-k)/(g.m : ℝ)) →
      Φ.price p i ≤ W i) :
    LocalBounds c Φ X W a := by
  have hU := zero_le_one.trans H.top
  have ha0 := g.pos.le.trans (g.least a ha)
  have ha1 := H.ad.trans H.d1.le
  have pay : (E.card : ℝ) * U ≤ (K : ℝ) * (a - b) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (E.card : ℝ) ≤ J + 1) hU).trans hpay
  have pre (i : Fin g.m) (hi : i.val < c.mid) : a ≤ X i ∧ X i ≤ 1 := by
    by_cases hstart : i.val < c.start
    · rw [H.initial i hstart]
      exact ⟨ha1, le_rfl⟩
    rw [H.buffer i ((c.mem_I i).mpr ⟨by omega, hi⟩)]
    exact ⟨le_rfl, ha1⟩
  -- The only exceptions to a after the buffer starts are in the second block.
  have bounds (i : Fin g.m) (hi : c.start ≤ i.val) :
      X i ≤ a ∨ i ∈ E ∧ X i ≤ U ∧ j.val - K ≤ i.val ∧ i.val < j.val + 1 := by
    by_cases hm : i.val < c.mid
    · exact Or.inl (H.buffer i ((c.mem_I i).mpr ⟨hi, hm⟩)).le
    by_cases ht : c.stop ≤ i.val
    · rw [H.last i ((c.mem_T i).mpr ht)]
      exact Or.inl (H.su.trans H.ua)
    by_cases hf : i.val < j.val - K
    · exact Or.inl ((hfirst i (by omega) hf).trans hba)
    by_cases hr : j.val + 1 ≤ i.val
    · rw [hrec i hr (by omega)]
      exact Or.inl H.ua
    by_cases he : i ∈ E
    · exact Or.inr ⟨he, (H.region i ((c.mem_R i).mpr ⟨by omega, by omega⟩)).2, by omega, by omega⟩
    exact Or.inl ((hsecond i (by omega) (by omega) he).trans hba)
  have upper' (i : Fin g.m) (hi : X i ≤ d)
      (past : ∀ k ≤ i.val, stamp X i.val - stamp X k ≤
        stamp (flat g.m 1) i.val - stamp (flat g.m 1) k) : Φ.price X i ≤ W i := by
    apply upper X H.has i hi
    intro k hk
    have ht : stamp (flat g.m 1) i.val - stamp (flat g.m 1) k ≤
        stamp (Ordered.turn g i 1) i.val - stamp (Ordered.turn g i 1) k := by
      apply Ordered.stretch_le hk i.isLt.le
      intro z _ hz
      simp [flat, Ordered.turn, show z < i from hz]
    rw [Ordered.turn_prefix i 1 _ le_rfl, Ordered.turn_prefix i 1 _ hk, ← sub_div] at ht
    exact (past k hk).trans ht
  constructor
  · intro i hi
    obtain ⟨hstart, him⟩ := (c.mem_I i).mp hi
    constructor
    · refine Ordered.single_tie h (p := flat g.m a) (fun _ => ha) H.has i
        (H.buffer i hi).symm ?_ ?_
      · intro k hk
        exact Ordered.stretch_le hk i.isLt.le fun z _ hz => (pre z (hz.trans him)).1
      intro k hik hk
      by_cases hshort : k ≤ j.val - K
      · apply Ordered.stretch_le hik hk
        intro z hz hzk
        exact (bounds z (hstart.trans hz)).resolve_right (by omega)
      refine paid_stretch him.le (by omega) hk ha0 hU pay ?_ ?_
      · intro z hz hzk
        exact hfirst z hz (by omega)
      intro z hz _
      rcases bounds z (hstart.trans hz) with hx | ⟨he, hx, _⟩
      · exact Or.inl hx
      exact Or.inr ⟨he, hx⟩
    · apply upper' i ((H.buffer i hi).le.trans H.ad)
      intro k hk
      exact Ordered.stretch_le hk i.isLt.le fun z _ hz => (pre z (hz.trans him)).2
  · intro i hi
    have hti := (c.mem_T i).mp hi
    constructor
    · suffices hlo : Φ.price (flat g.m g.s) i ≤ Φ.price X i by
        rw [h.2.1] at hlo
        exact hlo
      refine Ordered.single_tie h (fun _ => g.botMem) H.has i (H.last i hi).symm ?_ ?_
      · intro k hk
        exact Ordered.stretch_le hk i.isLt.le fun z _ _ => g.least _ (H.has z)
      intro k hik hk
      exact Ordered.stretch_le hik hk fun z hz _ =>
        (H.last z ((c.mem_T z).mpr (hti.trans hz))).le
    apply upper' i ((H.last i hi).le.trans H.sd)
    intro k hk
    -- A nonempty tail implies that the recovery block fits in full.
    have hfull : j.val + 1 + K ≤ i.val := by omega
    have past (z : Fin g.m) : X z ≤ 1 ∨ z ∈ E ∧ X z ≤ U ∧ z.val < j.val + 1 := by
      by_cases hstart : z.val < c.start
      · exact Or.inl (H.initial z hstart).le
      rcases bounds z (by omega) with hx | ⟨he, hx, _, hz⟩
      · exact Or.inl (hx.trans ha1)
      exact Or.inr ⟨he, hx, hz⟩
    by_cases hshort : j.val + 1 ≤ k
    · apply Ordered.stretch_le hk i.isLt.le
      intro z hz _
      exact (past z).resolve_right (by omega)
    have pay' := pay.trans (mul_le_mul_of_nonneg_left (sub_le_sub ha1 hub) (Nat.cast_nonneg K))
    refine paid_stretch (show k ≤ j.val + 1 by omega) hfull i.isLt.le zero_le_one hU pay' ?_ ?_
    · intro z hz hzk
      exact (hrec z hz (by omega)).le
    intro z _ _
    rcases past z with hx | ⟨he, hx, _⟩
    · exact Or.inl hx
    exact Or.inr ⟨he, hx⟩

/-- With the existential envelope, retain both its total budget and the
comparisons on X. -/
theorem exists_localStretch (hs : g.s ≤ 1/2) :
    ∃ W, Envelope g Φ W d (2 + 1/(1-d)) ∧ LocalBounds c Φ X W a := by
  obtain ⟨W, hn, ht, upper⟩ := Ordered.upper_envelope h hs H.sd H.d1
  exact ⟨W, Envelope.of_stretches hn ht upper,
    localBounds_of_upper h H ha hub hba hmid hstop hfit hfirst hsecond hrec hcard hpay upper⟩

/-- The named envelope for use in ordered_price_bound. Its pointwise
comparison is the one used in Ordered.upper_envelope. The bound on g.s is
only needed to control the total, not for the local comparisons. -/
theorem localStretch : LocalBounds c Φ X (Ordered.envelope g Φ d) a := by
  apply localBounds_of_upper h H ha hub hba hmid hstop hfit hfirst hsecond hrec hcard hpay
  intro p hp i hi past
  exact (Ordered.price_le_turn h hp i past).trans (Ordered.turn_le_envelope h H.d1 i (hp i) hi)

end
end
end Traffic.ExRoads

#print axioms Traffic.ExRoads.localBounds_of_upper
#print axioms Traffic.ExRoads.exists_localStretch
#print axioms Traffic.ExRoads.localStretch
