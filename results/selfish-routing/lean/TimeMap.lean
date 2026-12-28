import RateBound

namespace Traffic.Forever
noncomputable section
open Set
variable {G : Network}

structure Curve (U X A : ℝ → ℝ) (c : ℝ) : Prop where
  cum : Network.Cumulative A
  early : ∀ t, t ≤ U 0 → A t = 0
  rank : ∀ z, 0 ≤ z → A (U z) = X z
  cap : ∀ s t, s ≤ t → 0 ≤ A t - A s ∧ A t - A s ≤ c * (t-s)

private theorem invert {U X : ℝ → ℝ} {c : ℝ} (hu : 0 ≤ U 0)
    (hm : MonotoneOn U (Ici 0)) (hx : X 0 = 0) (hc : 0 ≤ c)
    (hi : ∀ a b, 0 ≤ a → a ≤ b → 0 ≤ X b - X a ∧ X b - X a ≤ c * (U b - U a))
    (hs : ∀ t, U 0 ≤ t → ∃ z, 0 ≤ z ∧ U z = t) :
    ∃ A, Curve U X A c := by
  choose R hr using fun t => hs (max t (U 0)) (le_max_right ..)
  have bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : U a ≤ U b) :
      0 ≤ X b - X a ∧ X b - X a ≤ c * (U b - U a) := by
    rcases le_total a b with h' | h'
    · exact hi a b ha h'
    have he := le_antisymm h (hm hb ha h')
    have k := hi b a hb h'
    rw [he, sub_self, mul_zero] at k ⊢
    constructor <;> linarith only [k.1, k.2]
  have rank (z) (hz : 0 ≤ z) : X (R (U z)) = X z := by
    have eq := (hr (U z)).2
    rw [max_eq_left (hm (mem_Ici.mpr (le_refl (0 : ℝ))) hz hz)] at eq
    have k := bound z _ hz (hr _).1 eq.ge
    rw [eq, sub_self, mul_zero] at k
    exact sub_eq_zero.mp (le_antisymm k.2 k.1)
  have early (t) (ht : t ≤ U 0) : X (R t) = 0 := by
    have eq := (hr t).2
    rw [max_eq_right ht] at eq
    have k := bound 0 _ le_rfl (hr _).1 eq.ge
    rw [eq, sub_self, mul_zero, hx, sub_zero] at k
    exact le_antisymm k.2 k.1
  have cap (s t : ℝ) (hst : s ≤ t) :
      0 ≤ X (R t) - X (R s) ∧ X (R t) - X (R s) ≤ c * (t-s) := by
    have h : U (R s) ≤ U (R t) := by
      rw [(hr s).2, (hr t).2]; exact max_le_max hst le_rfl
    have k := bound _ _ (hr s).1 (hr t).1 h
    refine ⟨k.1, k.2.trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
    rw [(hr t).2, (hr s).2]
    rcases le_total (U 0) t with h' | h'
    · rw [max_eq_left h']; exact sub_le_sub_left (le_max_left ..) _
    rw [max_eq_right h', max_eq_right (hst.trans h'), sub_self]
    exact sub_nonneg.mpr hst
  exact ⟨fun t => X (R t), ⟨early 0 hu, c, hc, fun s t _ => cap s t⟩, early, rank, cap⟩

def batch (G : Network) : ℝ := G.rate + ∑ i, G.cap i

structure Physical (p : ℝ → Point G) (A B : G.Curves) : Prop where
  inArc : ∀ e, Curve (fun z => (p z).L (G.tail e)) (fun z => (p z).X e) (A e) (batch G)
  outArc : ∀ e, Curve (fun z => (p z).L (G.head e)) (fun z => (p z).X e) (B e) (G.cap e)

namespace World
variable {p : ℝ → Point G} (h : World p)
include h

theorem inverse (v : G.V) (t : ℝ) (ht : (p 0).L v ≤ t) :
    ∃ z, 0 ≤ z ∧ (p z).L v = t := by
  have hn := mul_nonneg ((h.nn le_rfl v).trans ht) G.ratePos.le
  have hb := h.late hn v
  rw [mul_div_cancel_right₀ _ G.ratePos.ne'] at hb
  have hc : ContinuousOn (fun z => (p z).L v) (Icc 0 (t * G.rate)) :=
    (h.all.cont v).mono Icc_subset_Ici_self
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hn hc (show t ∈ Icc ((p 0).L v) ((p (t * G.rate)).L v) from ⟨ht, hb⟩)
  exact ⟨z, hz.1, he⟩

theorem physical : ∃ A B, Physical p A B := by
  have hm (v : G.V) : MonotoneOn (fun z => (p z).L v) (Ici (0 : ℝ)) :=
    fun _ ha _ _ hab => (h.mono ha hab).mono v
  have hc : 0 ≤ batch G := add_nonneg G.ratePos.le
    (Finset.sum_nonneg fun i _ => (G.capPos i).le)
  choose A ha using fun e => invert (h.nn le_rfl _) (hm (G.tail e)) (h.init.zero e) hc
    (fun _ _ hr hs => ⟨((h.mono hr hs).bound e).nn, h.tail hr hs e⟩) (h.inverse _)
  choose B hb using fun e => invert (h.nn le_rfl _) (hm (G.head e)) (h.init.zero e)
    (G.capPos e).le (fun _ _ hr hs => ⟨((h.mono hr hs).bound e).nn, h.head hr hs e⟩)
    (h.inverse _)
  exact ⟨A, B, ha, hb⟩

end World

end
end Traffic.Forever

#print axioms Traffic.Forever.World.inverse
#print axioms Traffic.Forever.World.physical
