import Flight.GapMesh

/-! # Uniform bound for both orderings of the two transverse errors -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Relative
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096
variable [Setting] {k : ℕ}
local notation "d" => Setting.d

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i j l : ι}
    {B W U V P Q D t s R S : ℝ}


def slabPair (m : ι → ℝ) (i j l : ι) (B W U V R S D : ℝ) :=
  let P := err W R U
  let Q := err W S V
  {z ∈ cell m i j l B (2*W) U V P Q D | 0<U ∧ U ≤ 4*W ∧ 0<V ∧ V ≤ 4*W ∧
    0<P ∧ 0<Q ∧ P ≤ 2*W ∧ Q ≤ 2*W ∧ U*P ≤ R ∧ V*Q ≤ S ∧ max P Q ≤ D}

omit [DecidableEq ι] in
lemma swap_cell {z : FullPhase ι} (h : z ∈ cell m i j l B W U V P Q D) :
    z ∈ cell m i l j B W V U Q P D := by
  obtain ⟨hf,hx,hy,t,s,ht,hs,he,he',hlo,hhi⟩ := h
  refine ⟨hf,hy,hx,s,t,hs,ht,he',he,?_⟩
  rw [max_comm Q P,abs_sub_comm t s,min_comm V U]
  exact ⟨hlo,hhi⟩

lemma slab_price (hm : ∀ u, 0 < m u) (hc : Fintype.card ι = k+3) (hk : k+2 ≤ d)
    (hb : 0 < B) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U V R S D : ℝ, 8 ≤ W →
      volume (slabPair m i j l B W U V R S D) ≤ ENNReal.ofReal
        (C*(2*W)^(k*(k+1)+2)*(R*S)^(k+1)) := by
  obtain ⟨C,hC,h⟩ := cell_price hm hc hk hb hij hil hjl
  obtain ⟨A,hA,h'⟩ := cell_price hm hc hk hb hil hij hjl.symm
  refine ⟨max C A,le_max_of_le_left hC,fun W U V R S D hw => ?_⟩
  rcases (slabPair m i j l B W U V R S D).eq_empty_or_nonempty with h₀|⟨z,hz⟩
  · simp [h₀]
  obtain ⟨_,hu,hu',hv,hv',hp,hq,hp',hq',hr,hs,hd⟩ := hz
  have hw' : 0 < 2*W := by linarith
  have hr' := (mul_pos hu hp).trans_le hr
  have hs' := (mul_pos hv hq).trans_le hs
  rcases le_total (err W R U) (err W S V) with hpq|hqp
  · refine (measure_mono (fun _ hz => hz.1 : slabPair m i j l B W U V R S D ⊆ _)).trans
      ((h _ _ _ _ _ _ _ _ hw' hu hv hp hpq hq' (by linarith) hr hs
        ((le_max_right _ _).trans hd)).trans ?_)
    gcongr
    exact le_max_left _ _
  · have h₁ := h' _ _ _ _ _ _ _ _ hw' hv hu hq hqp hp' (by linarith) hs hr
      ((le_max_left _ _).trans hd)
    rw [mul_comm S R] at h₁
    refine (measure_mono (fun _ hz => swap_cell hz.1)).trans (h₁.trans ?_)
    gcongr
    exact le_max_right _ _

end SixSeven.Flight.Twin
