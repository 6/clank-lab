import Tau.ReductionB
import Tau.EnvelopeSample

namespace TauNewton
namespace Envelope

private def horizontal (ε : ℚ) (p : Point) : ℚ := ε * (p.1 : ℚ)

private def vertical (p : Point) : ℚ := p.2

private def chartSignature {ι : Type*} (d : ι → Point) (ε t : ℚ) : ι → Bool :=
  fun i => decide (0 < line (horizontal ε (d i)) (vertical (d i)) t)

private def chartWitness {ι : Type*} (d : ι → Point) (M : Finset Point)
    (ε : ℚ) (p : (ι → Bool) × Point) (t : ℚ) : Prop :=
  chartSignature d ε t = p.1 ∧ Best M (horizontal ε) vertical t p.2 ∧
    Set.InjOn (fun r => line (horizontal ε r) (vertical r) t) (M : Set Point)

open Classical in
private noncomputable def chartPairs {ι : Type*} [Fintype ι] (d : ι → Point)
    (M : Finset Point) (ε : ℚ) : Finset ((ι → Bool) × Point) :=
  (Finset.univ.product M).filter fun p => ∃ t, chartWitness d M ε p t

/-- Sort one chosen parameter for every distinct signature and winner pair. -/
private theorem chart_card {ι : Type*} [Fintype ι] (d : ι → Point) (M : Finset Point) (ε : ℚ) :
    (chartPairs d M ε).card ≤ 4 * M.card + 2 * Fintype.card ι + 2 := by
  classical
  let P := chartPairs d M ε
  have hw (p : P) : ∃ t, chartWitness d M ε p.val t := (Finset.mem_filter.mp p.property).2
  choose pick hpick using hw
  have hinj : Function.Injective pick := by
    intro p q he
    obtain ⟨hp, hminp, hsep⟩ := hpick p
    obtain ⟨hq, hminq, _⟩ := hpick q
    rw [← he] at hq hminq
    exact Subtype.ext (Prod.ext (hp.symm.trans hq) (Best.unique hsep hminp hminq))
  let times := Finset.univ.image pick
  have hcard : times.card = P.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  have hselect (t : times) : ∃ p : P, pick p = t.val := by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp t.property
    exact ⟨p, hp⟩
  choose select hselect using hselect
  cases hP : P.card with
  | zero => exact Nat.zero_le _
  | succ n =>
    let timesInOrder := times.orderIsoOfFin (hcard.trans hP)
    let t : Fin (n + 1) → ℚ := fun i => (timesInOrder i).val
    let x : Fin (n + 1) → P := fun i => select (timesInOrder i)
    have ht : StrictMono t := timesInOrder.strictMono
    have hxt (i : Fin (n + 1)) : pick (x i) = t i := hselect (timesInOrder i)
    have hx (i : Fin (n + 1)) : chartWitness d M ε (x i).val (t i) := by
      rw [← hxt]
      exact hpick (x i)
    apply card_sample M (horizontal ε) vertical
      (fun j => horizontal ε (d j)) (fun j => vertical (d j)) t ht (fun i => (x i).val.2)
    · exact fun i => (hx i).2.1
    · exact fun i => (hx i).2.2
    · intro i j h
      apply ht.injective
      have hbits := congrArg Prod.fst h
      change chartSignature d ε (t i) = chartSignature d ε (t j) at hbits
      have hpoints := congrArg (fun p : (ι → Bool) × Point => p.2) h
      change (x i).val.2 = (x j).val.2 at hpoints
      have hpair : x i = x j := Subtype.ext (Prod.ext
        (((hx i).1.symm.trans hbits).trans (hx j).1) hpoints)
      exact (hxt i).symm.trans ((congrArg pick hpair).trans (hxt j))

private theorem chartWeight {ε ρ : ℚ} (w : Point) (hρ : ρ ≠ 0) (hε : (w.1 : ℚ) = ρ * ε)
    (p : Point) :
    ρ * line (horizontal ε p) (vertical p) ((w.2 : ℚ) / ρ) = (wt w p : ℚ) := by
  simp only [line, horizontal, vertical, wt, Int.cast_add, Int.cast_mul, hε]
  field_simp

private theorem in_chart {ι : Type*} [Fintype ι] {d : ι → Point} {M : Finset Point}
    {ε ρ : ℚ} {w : Point} (hρ : 0 < ρ) (hε : (w.1 : ℚ) = ρ * ε)
    {p : (ι → Bool) × Point} (hmem : p.2 ∈ M) (hsep : Separates M w)
    (hs : signature d w = p.1) (hwin : Wins M w p.2) :
    p ∈ chartPairs d M ε := by
  classical
  let t := (w.2 : ℚ) / ρ
  have hwt (q : Point) :
      ρ * line (horizontal ε q) (vertical q) t = (wt w q : ℚ) :=
    chartWeight w hρ.ne' hε q
  have hpos (q : Point) : 0 < line (horizontal ε q) (vertical q) t ↔ 0 < wt w q := by
    rw [← mul_pos_iff_of_pos_left hρ, hwt]
    exact_mod_cast Iff.rfl
  have hle (q r : Point) (h : wt w q ≤ wt w r) :
      line (horizontal ε q) (vertical q) t ≤ line (horizontal ε r) (vertical r) t := by
    apply le_of_mul_le_mul_left _ hρ
    rw [hwt, hwt]
    exact_mod_cast h
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩,
    t, ?_, ⟨hmem, (hpos _).mpr hwin.1, fun r hr h => hle _ _ (hwin.2 r hr ((hpos _).mp h))⟩, ?_⟩
  · rw [← hs]
    funext i
    exact decide_eq_decide.mpr (hpos (d i))
  · intro q hq r hr he
    apply hsep hq hr
    have h := congrArg (ρ * ·) he
    change ρ * line (horizontal ε q) (vertical q) t =
      ρ * line (horizontal ε r) (vertical r) t at h
    rw [hwt, hwt] at h
    exact_mod_cast h

theorem envelope_bound : EnvelopeBound := by
  classical
  intro ι _ d _ M
  have hsub : envelopePairs d M ⊆ chartPairs d M 1 ∪ chartPairs d M (-1) := by
    intro p hp
    obtain ⟨hmem, w, _, hx, hsep, hs, hwin⟩ := Finset.mem_filter.mp hp
    have hmem := (Finset.mem_product.mp hmem).2
    by_cases hpos : 0 < w.1
    · have hρ : 0 < (w.1 : ℚ) := by exact_mod_cast hpos
      exact Finset.mem_union_left _ (in_chart hρ (by simp) hmem hsep hs hwin)
    · have h : w.1 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hx
      have hn : (w.1 : ℚ) < 0 := by exact_mod_cast h
      exact Finset.mem_union_right _ (in_chart (neg_pos.mpr hn) (by simp) hmem hsep hs hwin)
  have h1 := chart_card d M 1
  have h2 := chart_card d M (-1)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

end Envelope

theorem claimB {K : Type*} [Field K] : ClaimB (K := K) :=
  mainB_of_envelope Envelope.envelope_bound

end TauNewton
