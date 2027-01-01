import NBody.Costs

/-!
# Forward existence for almost every state in both time directions

Initial collisions are proper linear subspaces. Velocity negation
preserves the full position-velocity volume.

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

set_option synthInstance.maxSize 1024

variable [Setting]

variable {ι : Type} [Fintype ι] {M : ι → ℝ}

lemma initial_distinct (i j : ι) (hij : i ≠ j) :
    ∀ᵐ z : FullPhase ι, z.1 i ≠ z.1 j := by
  classical
  let L : Submodule ℝ (FullPhase ι) :=
    { carrier := {z | z.1 i = z.1 j}
      add_mem' := fun {x y} hx hy =>
        show x.1 i + y.1 i = x.1 j + y.1 j from congrArg₂ (· + ·) hx hy
      zero_mem' := rfl
      smul_mem' := fun c {x} hx =>
        show c • x.1 i = c • x.1 j from congrArg (c • ·) hx }
  have hn : L ≠ ⊤ := by
    obtain ⟨x,hx⟩ := exists_ne (0 : Space)
    let z : FullPhase ι := (fun a => if a = i then x else 0,0)
    intro he
    have hh : z ∈ L := by rw [he]; trivial
    change z.1 i = z.1 j at hh
    exact hx (by simpa [z,hij.symm] using hh)
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume L hn

lemma initial_injective : ∀ᵐ z : FullPhase ι, Function.Injective z.1 := by
  have hh : ∀ᵐ z : FullPhase ι, ∀ i j, i ≠ j → z.1 i ≠ z.1 j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (initial_distinct i j hij).mono fun _ hz _ => hz
  filter_upwards [hh] with z hz
  exact fun i j he => Classical.byContradiction fun hn => hz i j hn he

lemma forward_ae (hm : ∀ i, 0 < M i) (hN : 3 ≤ Fintype.card ι)
    (he : top (Fintype.card ι - 3) < 0) :
    ∀ᵐ z : FullPhase ι, Forward M z := by
  have hh : ∀ᵐ z : FullPhase ι, z ∉ Failure M := by
    rw [ae_iff]
    simp only [not_not,ofPred_mem_eq]
    classical
    exact failure_null hm hN he
  filter_upwards [hh,initial_injective] with z hz hi
  exact of_not_not fun hn => hz ⟨hi,hn⟩

lemma both_ae (hm : ∀ i, 0 < M i) (hN : 3 ≤ Fintype.card ι)
    (he : top (Fintype.card ι - 3) < 0) :
    ∀ᵐ z : FullPhase ι, Forward M z ∧ Forward M (z.1,-z.2) := by
  have hh : MeasurePreserving (Prod.map (id : Config ι → Config ι) (Neg.neg : Config ι → Config ι))
      volume volume := (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hf := forward_ae hm hN he
  exact hf.and (hh.quasiMeasurePreserving.ae hf)

section
variable {q u x y : ℝ → Config ι}

lemma Regular.reverse (h : Regular M q u (Ici 0)) :
    Regular M (fun t => q (-t)) (fun t => -u (-t)) (Iic 0) := by
  constructor
  · intro t ht
    have he := (h.position (-t) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))).scomp t (hasDerivAt_id' t).neg
    simp only [neg_smul,one_smul] at he
    exact he
  · intro t ht
    have he := ((h.velocity (-t) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))).scomp t (hasDerivAt_id' t).neg).neg
    simp only [neg_smul,one_smul,neg_neg] at he
    exact he
  · exact fun t ht => h.free (-t) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))

lemma Regular.join_zero (h : Regular M q u (Iic 0)) (h' : Regular M x y (Ici 0))
    (he : (q 0,u 0) = (x 0,y 0)) :
    Regular M (splice 0 q x) (splice 0 u y) univ := by
  obtain ⟨hq,hu⟩ := Prod.mk.inj he
  have hr {f g : ℝ → Config ι} (hh : f 0 = g 0) {s : ℝ} (hs : 0 ≤ s) :
      splice 0 f g s = g s := by
    rcases hs.eq_or_lt with he|ht
    · subst s
      exact (ite_eq_left le_rfl).trans hh
    · exact ite_eq_right ht.not_ge
  constructor
  · intro s _
    apply splice_deriv hq
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.position s ht
    · intro ht
      rw [hr hu ht]
      exact h'.position s ht
  · intro s _
    apply splice_deriv hu
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.velocity s ht
    · intro ht
      rw [hr hq ht]
      exact h'.velocity s ht
  · intro s _
    rcases le_total s 0 with ht|ht
    · rw [splice,ite_eq_left ht]
      exact h.free s ht
    · rw [hr hq ht]
      exact h'.free s ht

theorem two_sided (hm : ∀ i, 0 < M i) (hN : 3 ≤ Fintype.card ι)
    (he : top (Fintype.card ι - 3) < 0) :
    ∀ᵐ z : FullPhase ι, ∃ q u : ℝ → Config ι, (q 0,u 0) = z ∧ Regular M q u univ := by
  filter_upwards [both_ae hm hN he] with z hz
  obtain ⟨⟨x,y,hxy,hr⟩,q,u,hqu,hl⟩ := hz
  obtain ⟨hq,hu⟩ := Prod.mk.inj hqu
  have he : (q (-0),-u (-0)) = z := by simp [hq,hu]
  refine ⟨_,_,?_,hl.reverse.join_zero hr (he.trans hxy.symm)⟩
  simpa only [splice,ite_true,le_refl] using he

end

end NBody
