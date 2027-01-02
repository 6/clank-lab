import Flight.Tight
import Flight.Selection

/-! # Exclusion of endings at positive triple radius

Only the triple label is fixed on the tail. The closest pair may switch
arbitrarily often. No compactness at the missing endpoint is assumed. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {D Q R H M T a L : ℝ} {q u : ℝ → Config (Fin n)} {z : FullPhase (Fin n)}

lemma binding_swap (x y : Config (Fin n)) (i j : Fin n) :
    binding hm x y i j = binding hm x y j i := by
  simp only [binding,massesAt,PairMass.energy,PairMass.μ,PairMass.total,newton]
  rw [norm_sub_rev (y j),norm_sub_rev (x j),mul_comm (m i) (m j),add_comm (m i) (m j)]

lemma fixed_tail (hα : α = 1) (hD : 0 < D) (d : Triple n)
    (hr : Regular m q u (Ico a L))
    (ho : ∀ s ∈ Ico a L, ∃ w, d.Same w ∧ OffPair w (q s) D)
    (hv : ∀ s ∈ Ico a L, d.OuterBound hm (u s) R)
    (he : ∀ s ∈ Ico a L, |totalEnergy m (q s) (u s)| ≤ H) :
    ∃ B : ℝ, ∀ t ∈ Ico a L, FixedBounds hm B D (q t) (u t) := by
  have hf : ∀ᶠ B : ℝ in atTop, ∀ i j, m i*m j/(D/2) ≤ B :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hb : ∀ᶠ B : ℝ in atTop, ∀ w : Triple n,
      H + (∑ i, m i)*R^2/2 + tightCap w hm D H (L-a) (u a)^2/(2*(w.my hm).μ) ≤ B :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨B,hf,hb⟩ := (hf.and hb).exists
  refine ⟨B,fun t ht => ?_⟩
  obtain ⟨w,hw,hwt⟩ := ho t ht
  refine ⟨fun i j hij => ?_,hwt.spread⟩
  rcases lt_or_ge ‖q t j-q t i‖ (D/2) with hs|hs
  · have hx : ‖w.x (q t)‖ < D/2 ∧ binding hm (q t) (u t) i j = w.e hm (q t) (u t) := by
      rcases hwt.short hij (hs.trans (half_lt_self hD)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hs,rfl⟩
      rw [norm_sub_rev] at hs
      exact ⟨hs,binding_swap hm _ _ _ _⟩
    rw [hx.2]
    have hi : Icc a t ⊆ Ico a L := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
    have hp := tight_bound w hm hα hD ht.1 ht.2.le (hr.mono hi)
      (fun s hs => (ho s (hi hs)).imp fun _ h => h.2)
      (fun s hs => same_outer hm hw (hv s (hi hs))) (fun s hs => he s (hi hs)) hx.1
    have hl := (binding_bounds w hm hα hD hwt (same_outer hm hw (hv t ht)) (he t ht)).1
    have hk := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2)
      (mul_pos two_pos (w.my hm).μ_pos).le
    linarith only [hk,hl,hb w]
  have hu := (massesAt hm i j).μ_pos
  have hl := (div_le_div_of_nonneg_left (mul_pos (hm i) (hm j)).le (half_pos hD) hs).trans (hf i j)
  change -B ≤ (massesAt hm i j).μ/2 * ‖u t j-u t i‖^2 + m i*m j*newton (q t j-q t i)
  rw [newton,hα,Real.rpow_neg_one,mul_neg,← div_eq_mul_inv]
  exact (neg_le_neg hl).trans (le_add_of_nonneg_left (by positivity))

theorem small_on_tail (hα : α = 1) (hQ : 0 < Q) (d : Triple n)
    (hz : z ∈ Ending m M T) (hex : z ∉ BoundedEnding hm M T)
    (hL : ¬ Reaches m z L) (h₀ : (q 0,u 0) = z) (hr : Regular m q u (Ico 0 L))
    (ha : a ∈ Ico 0 L) (hv : ∀ s ∈ Ico a L, d.OuterBound hm (u s) R)
    (hq : ∀ s ∈ Ico a L, d.Qge hm (q s) Q)
    (hx : ∀ s ∈ Ico a L, ∀ i, ¬d.Outside i → ‖q s i-d.cm hm (q s)‖ ≤ Q/2)
    {σ : ℝ} (hσ : 0 < σ) : ∃ t ∈ Ico a L, d.S hm (q t) < σ := by
  by_contra! h
  obtain ⟨D,hD,hd⟩ := offpair_exists hm hσ hQ
  have he : ∀ s ∈ Ico a L, |totalEnergy m (q s) (u s)| ≤ |totalEnergy m (q 0) (u 0)| := by
    intro s hs
    have hreg : Regular m q u (Icc 0 s) := hr.mono fun _ h => ⟨h.1,h.2.trans_lt hs.2⟩
    rw [hreg.conserve_energy (right_mem_Icc.mpr (ha.1.trans hs.1))]
  obtain ⟨B,hB⟩ := fixed_tail hm hα hD d (hr.mono (Ico_subset_Ico_left ha.1))
    (fun s hs => hd d _ (h s hs) (hq s hs) (hx s hs)) hv he
  have har : Reaches m z a := ⟨q,u,h₀,hr.mono fun _ h => ⟨h.1,h.2.trans_lt ha.2⟩⟩
  obtain ⟨b,x,y,hb,hi,hs,hn⟩ := must_exit hm hz hex ha.1 har B hD
  have hbL : b < L := lt_of_not_ge fun h =>
    hL ⟨x,y,hi,hs.mono (Icc_subset_Icc le_rfl h)⟩
  have hreg : Regular m q u (Icc 0 b) := hr.mono fun _ h => ⟨h.1,h.2.trans_lt hbL⟩
  have ht := right_mem_Icc.mpr (ha.1.trans hb.1.le)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((hreg.on_path hm h₀ ht).symm.trans (hs.on_path hm hi ht))
  apply hn
  rw [← h₁,← h₂]
  exact hB b ⟨hb.1.le,hbL⟩

end SixSeven.Flight
