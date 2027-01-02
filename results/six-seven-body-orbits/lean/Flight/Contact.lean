import Flight.Restart
import Flight.Jacobi
import Common.Relabel

/-! # First contact with either threshold

If the energy already overshoots at restart, the first piece may have
zero length. Otherwise both weak inequalities extend to the first hit.
At a tie the energy test takes priority. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

lemma first_threshold {ι : Type*} [Finite ι] {a b : ℝ} (hab : a ≤ b)
    (f : ι → ℝ → ℝ) (hc : ∀ i, ContinuousOn (f i) (Icc a b))
    (he : ∃ i, f i b ≤ 0) :
    ∃ t ∈ Icc a b, (∃ i, f i t ≤ 0) ∧ (∀ x ∈ Ico a t, ∀ i, 0 < f i x) ∧
      (a < t → ∀ x ∈ Icc a t, ∀ i, 0 ≤ f i x) := by
  let K := ⋃ i, {x | x ∈ Icc a b ∧ f i x ≤ 0}
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.isClosed_le (hc i) continuousOn_const
  have hs : K ⊆ Icc a b := iUnion_subset fun _ _ hx => hx.1
  obtain ⟨i,hi⟩ := he
  obtain ⟨t,ht,hle⟩ := (isCompact_Icc.of_isClosed_subset hK hs).exists_isLeast
    ⟨b,mem_iUnion.mpr ⟨i,right_mem_Icc.mpr hab,hi⟩⟩
  have ht' := hs ht
  obtain ⟨j,hj⟩ := mem_iUnion.mp ht
  have hpos : ∀ x ∈ Ico a t, ∀ k, 0 < f k x := by
    intro x hx k
    exact lt_of_not_ge fun hn => hx.2.not_ge (hle (mem_iUnion.mpr
      ⟨k,⟨hx.1,hx.2.le.trans ht'.2⟩,hn⟩))
  refine ⟨t,ht',⟨j,hj.2⟩,hpos,fun hat x hx k => ?_⟩
  have hcl : IsClosed {y | y ∈ Icc a b ∧ 0 ≤ f k y} :=
    isClosed_Icc.isClosed_le continuousOn_const (hc k)
  rw [← closure_Ico hat.ne] at hx
  exact (closure_minimal (fun y (hy : y ∈ Ico a t) =>
    show y ∈ {w | w ∈ Icc a b ∧ 0 ≤ f k w} from
      ⟨⟨hy.1,hy.2.le.trans ht'.2⟩,(hpos y hy k).le⟩) hcl hx).2

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {a b v : ℝ}

lemma binding_continuous {I : Set ℝ} (hr : Regular m q u I) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun t => binding hm (q t) (u t) i j) I := by
  have hq (k : Fin n) : ContinuousOn (fun t => q t k) I :=
    fun t ht => ((continuous_apply k).continuousAt.comp
      (hr.position t ht).continuousAt).continuousWithinAt
  have hu (k : Fin n) : ContinuousOn (fun t => u t k) I :=
    fun t ht => ((continuous_apply k).continuousAt.comp
      (hr.velocity t ht).continuousAt).continuousWithinAt
  unfold binding PairMass.energy newton
  have h := ((hq j).sub (hq i)).norm.rpow_const (p := -α) fun t ht =>
    Or.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hr.free t ht).ne hij.symm)))
  exact (continuousOn_const.mul (((hu j).sub (hu i)).norm.pow 2)).add
    (continuousOn_const.mul h.neg)

lemma S_continuous {I : Set ℝ} (hr : Regular m q u I) (d : Triple n) :
    ContinuousOn (fun t => d.S hm (q t)) I :=
  fun _ ht => (S_deriv d hm hr ht).continuousAt.continuousWithinAt

theorem first_contact (hab : a ≤ b) (hr : Regular m q u (Icc a b))
    (ha : ∀ d : Triple n, h n v < d.S hm (q a))
    (hb : ¬ Ordinary hm v (q b) (u b)) :
    ∃ t ∈ Icc a b, (a < t → regularPiece hm v q u a t) ∧
      (energyStop hm v q u t ∨ (a < t ∧ ¬energyStop hm v q u t ∧
        ∃ d : Triple n, d.S hm (q t) = h n v ∧ ∀ x ∈ Ico a t, h n v < d.S hm (q x))) := by
  let f : {p : Fin n × Fin n // p.1 ≠ p.2} ⊕ Triple n → ℝ → ℝ :=
    Sum.elim (fun p t => binding hm (q t) (u t) p.val.1 p.val.2 + v^2)
      (fun d t => d.S hm (q t) - h n v)
  have hc : ∀ i, ContinuousOn (f i) (Icc a b) := by
    rintro (p | d)
    · exact (binding_continuous hm hr p.property).add continuousOn_const
    exact (S_continuous hm hr d).sub continuousOn_const
  have weak (x : ℝ) (hx : ∀ i, 0 ≤ f i x) : Ordinary hm v (q x) (u x) :=
    ⟨fun i j hij => neg_le_iff_add_nonneg.mpr (hx (.inl ⟨(i,j),hij⟩)),
      fun d => sub_nonneg.mp (hx (.inr d))⟩
  have he : ∃ i, f i b ≤ 0 := by
    by_contra! hn
    exact hb (weak b (fun i => (hn i).le))
  obtain ⟨t,ht,⟨i,hi⟩,hpos,hle⟩ := first_threshold hab f hc he
  refine ⟨t,ht,(fun hlt x hx => weak x (hle hlt x hx)),?_⟩
  by_cases hE : energyStop hm v q u t
  · exact Or.inl hE
  rcases i with p | d
  · exact (hE ⟨p.val.1,p.val.2,p.property,le_neg_iff_add_nonpos_right.mpr hi⟩).elim
  have hs : d.S hm (q t) ≤ h n v := sub_nonpos.mp hi
  have hat : a < t := ht.1.lt_of_ne fun h => (ha d).not_ge (h.symm ▸ hs)
  exact Or.inr ⟨hat,hE,d,hs.antisymm (sub_nonneg.mp (hle hat t
      (right_mem_Icc.mpr ht.1) (.inr d))),fun x hx => sub_pos.mp (hpos x hx (.inr d))⟩

end SixSeven.Flight
