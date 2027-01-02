import Flight.Entry
import Common.Initial

/-! # Selecting visits on the same ending orbit

Every restart either stops or has a genuine ordinary incoming leg. Only
completion of such legs requires the isolation and excursion estimates. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T L a v : ℝ} {z : FullPhase (Fin n)} {q u : ℝ → Config (Fin n)}

lemma leave_on_path (hv : 0 < v) (hz : z ∈ Ending m M T) (hex : z ∉ BoundedEnding hm M T)
    (hL : ¬ Reaches m z L) (h₀ : (q 0,u 0) = z) (hr : Regular m q u (Ico 0 L))
    (ha : a ∈ Ico 0 L) : ∃ b ∈ Ioo a L, ¬ Ordinary hm v (q b) (u b) := by
  have har : Reaches m z a := ⟨q,u,h₀,hr.mono fun _ h => ⟨h.1,h.2.trans_lt ha.2⟩⟩
  obtain ⟨b,x,y,hb,hi,hs,hn⟩ := must_leave_ordinary hm hv hz hex ha.1 har
  have hbL : b < L := lt_of_not_ge fun h =>
    hL ⟨x,y,hi,hs.mono (Icc_subset_Icc le_rfl h)⟩
  have hreg : Regular m q u (Icc 0 b) := hr.mono fun _ h => ⟨h.1,h.2.trans_lt hbL⟩
  have ht := right_mem_Icc.mpr (ha.1.trans hb.1.le)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((hreg.on_path hm h₀ ht).symm.trans (hs.on_path hm hi ht))
  exact ⟨b,⟨hb.1,hbL⟩,by rwa [h₁,h₂]⟩

/-- This local condition asks only about actual incoming legs, at the last
outer crossing and first deep contact. It makes no assumption about how
many such legs there are, or whether the procedure terminates. -/
def completes (v C D L : ℝ) (q u : ℝ → Config (Fin n)) : Prop :=
  ∀ (l t : ℝ) (d : Triple n), 0 ≤ l → t < L → Incoming hm v q u d l t →
    duration D v < t-l →
    ∃ r ∈ Ioo t L, VisitBounds hm v C q u ⟨l,r,d⟩

theorem select_steps (hα : α = 1) (hM : 0 < M) (hT : 0 ≤ T)
    {A B D : ℝ} (hp : Parameters hm A B D) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in atTop, ∀ (C : ℝ), K ≤ C →
      ∀ z ∈ Ending m M T, z ∉ BoundedEnding hm M T →
      ∀ (L : ℝ) (q u : ℝ → Config (Fin n)), L ≤ T → ¬ Reaches m z L →
        (q 0,u 0) = z → Regular m q u (Ico 0 L) →
        completes hm v C D L q u → nextPiece hm v C L q u := by
  obtain ⟨K,hK,hk⟩ := incoming_duration hm hα hp
  obtain ⟨R,_,hR⟩ := uniform_bounds hα hm hM hT
  have hlt : -2 + eps n < -SixSeven.a n := by unfold eps SixSeven.a; split <;> norm_num
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,restart_size hm hM,eventually_power hlt 1,eventually_ge_atTop R,
    eventually_ge_atTop 1] with v hk hs hh hvR hv C hC z hz hex L q u hLT hL h₀ hr hc a ha hstart
  have hv' := zero_lt_one.trans_le hv
  have hvs : 0 < s n v := Real.rpow_pos_of_pos hv' _
  have hh' : h n v < 2*s n v := by unfold h s; unfold s at hvs; linarith only [hh,hvs]
  have hq : Separated (1/M) (q 0) := by
    have h := hz.1.2
    rw [← h₀] at h
    exact h
  have hsize := hs q hq a hstart
  obtain ⟨b,hb,ho⟩ := leave_on_path hm hv' hz hex hL h₀ hr ha
  have hreg : Regular m q u (Icc a b) :=
    hr.mono fun _ h => ⟨ha.1.trans h.1,h.2.trans_lt hb.2⟩
  obtain ⟨t,ht,hord,hstop⟩ := first_contact hm hb.1.le hreg (fun d => hh'.trans_le (hsize d)) ho
  have htL := ht.2.trans_lt hb.2
  rcases hstop with he | ⟨hat,he,d,hd,hf⟩
  · exact Or.inl ⟨t,⟨ht.1,htL⟩,he,hord⟩
  obtain ⟨l,hl,hi⟩ := incoming_exists hm hat (hreg.mono (Icc_subset_Icc le_rfl ht.2))
    (hord hat) he hh' d (hsize d) hd hf
  have hl₀ := ha.1.trans hl.1
  have hen (x) (hx : x ∈ Icc l t) : totalEnergy m (q x) (u x) ≤ B*v^2 := by
    have hxt := hx.2.trans_lt htL
    have h₁ := hR x q u ⟨hl₀.trans hx.1,hxt.le.trans hLT⟩
      (by rw [h₀]; exact hz.1) (hr.mono fun _ h => ⟨h.1,h.2.trans_lt hxt⟩)
    exact (le_abs_self _).trans (h₁.energy.trans (hvR.trans
      ((show v ≤ v^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) hp.energy))))
  obtain ⟨hdur,hpay⟩ := hk (hreg.mono (Icc_subset_Icc hl.1 ht.2)) hi hen
  obtain ⟨r,hr',hvisit⟩ := hc l t d hl₀ htL hi hdur
  refine Or.inr ⟨⟨l,r,d⟩,hl.1,hr'.2,
    (fun x hx => hord hat x ⟨hx.1,hx.2.trans hl.2.le⟩),hvisit,hpay.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC hv'.le)
    (sub_le_sub hr'.1.le le_rfl) (sub_nonneg.mpr hl.2.le)
    (mul_nonneg (hK.le.trans hC) hv'.le)

end SixSeven.Flight
