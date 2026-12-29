import Scottish115.Period

/-! Gluing a change of time on disjoint closed tubes. No differentiability is
needed once the charts are given. The parameter space indexes all disk slices,
including the choice of component. -/

open Topology Set Function
noncomputable section
namespace Scottish115

/-- Two presentations of the same compact quotient induce a homeomorphism. -/
private theorem descend {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] {f g : A → X}
    (hf : Continuous f) (hg : Continuous g) (sf : Surjective f) (sg : Surjective g)
    (identifications : ∀ a b, g a = g b ↔ f a = f b) :
    ∃ B : X ≃ₜ X, ∀ a, B (f a) = g a := by
  let B := g ∘ surjInv sf
  have h (a : A) : B (f a) = g a := (identifications _ _).mpr (surjInv_eq sf (f a))
  have hi : Injective B := by
    intro x y he
    obtain ⟨a, rfl⟩ := sf x
    obtain ⟨b, rfl⟩ := sf y
    rw [h, h] at he
    exact (identifications _ _).mp he
  have hs : Surjective B := by
    intro y
    obtain ⟨a, rfl⟩ := sg y
    exact ⟨_, h a⟩
  have hc : Continuous B := (hf.isClosedMap.isQuotientMap hf sf).continuous_iff.mpr
    (show Continuous (B ∘ f) by rw [show B ∘ f = g from funext h]; exact hg)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective B ⟨hi, hs⟩) hc, h⟩

variable {X Z : Type*} [MetricSpace X] [TopologicalSpace Z]

/-- The exterior includes the tube boundaries, where the weight vanishes. -/
structure Tubes (T : X ≃ₜ X) (P : ℝ) (Z : Type*) [TopologicalSpace Z] where
  ψ : ℝ → Z → X
  chart : Continuous (fun v : ℝ × Z => ψ v.1 v.2)
  weight : Z → ℝ
  cont : Continuous weight
  bounds : ∀ z, weight z ∈ Icc 0 1
  outside : Set X
  closed : IsClosed outside
  cover : ∀ x, x ∈ outside ∨ ∃ s z, x = ψ s z
  boundary : ∀ s z, ψ s z ∈ outside → weight z = 0
  eq_iff : ∀ s t z w, ψ s z = ψ t w ↔ z = w ∧ Modulo P s t
  translate : ∀ s z, T (ψ s z) = ψ (s+1) z

namespace Tubes
variable {T : X ≃ₜ X} {P : ℝ} (A : Tubes T P Z)

theorem eq_time {s t : ℝ} (h : Modulo P s t) (z : Z) : A.ψ s z = A.ψ t z :=
  (A.eq_iff _ _ _ _).mpr ⟨rfl, h⟩

theorem shift (s : ℝ) (z : Z) (b : Bool) :
    move T b (A.ψ s z) = A.ψ (s + sign b) z := by
  cases b
  · change T.symm _ = A.ψ (s + -1) z
    rw [Homeomorph.symm_apply_eq, A.translate, show s + -1 + 1 = s by ring]
  · exact A.translate s z

theorem time_cont (z : Z) : Continuous (fun s => A.ψ s z) :=
  A.chart.comp (continuous_id.prodMk continuous_const)

theorem cover_window (hP : 0 < P) (x : X) :
    x ∈ A.outside ∨ ∃ s z, Window P s ∧ x = A.ψ s z := by
  rcases A.cover x with he | ⟨s, z, rfl⟩
  · exact Or.inl he
  obtain ⟨t, ht, hm⟩ := window_rep hP s
  exact Or.inr ⟨t, z, ht, A.eq_time hm z⟩

variable [CompactSpace X] [CompactSpace Z]

/-- A monotone, degree-one change of the time coordinate descends through both
the circular seam and the intersection with the exterior. -/
theorem reparam (hP : 0 < P) (w : ℝ → Z → ℝ)
    (hc : Continuous (fun v : ℝ × Z => w v.1 v.2))
    (hm : ∀ z, StrictMono (fun s => w s z))
    (endpoints : ∀ z, w (P/2) z = w (-(P/2)) z + P)
    (fixed : ∀ s z, A.weight z = 0 → w s z = s) :
    ∃ B : X ≃ₜ X, (∀ x ∈ A.outside, B x = x) ∧
      ∀ s z, Window P s → B (A.ψ s z) = A.ψ (w s z) z := by
  let I := Icc (-(P/2)) (P/2)
  let : CompactSpace A.outside := isCompact_iff_compactSpace.mp A.closed.isCompact
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : (I × Z) ⊕ A.outside → X :=
    Sum.elim (fun p => A.ψ p.1.val p.2) Subtype.val
  let g : (I × Z) ⊕ A.outside → X :=
    Sum.elim (fun p => A.ψ (w p.1.val p.2) p.2) Subtype.val
  have hp : Continuous (fun p : I × Z => (p.1.val, p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hf : Continuous f := continuous_sum_dom.mpr ⟨A.chart.comp hp, continuous_subtype_val⟩
  have hg : Continuous g := continuous_sum_dom.mpr
    ⟨A.chart.comp ((hc.comp hp).prodMk continuous_snd), continuous_subtype_val⟩
  have sf : Surjective f := by
    intro x
    rcases A.cover_window hP x with hx | ⟨s, z, hs, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inl (⟨s, hs⟩, z), rfl⟩
  have sg : Surjective g := by
    intro x
    rcases A.cover x with hx | ⟨s, z, rfl⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
    obtain ⟨t, ht, he⟩ := modulo_rep hP s (w (-(P/2)) z)
    rw [← endpoints z] at ht
    have hw : Continuous (fun u => w u z) := hc.comp (continuous_id.prodMk continuous_const)
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (show -(P/2) ≤ P/2 by linarith)
      hw.continuousOn ht
    exact ⟨Sum.inl (⟨u, hu⟩, z), (A.eq_time he z).symm⟩
  have edge (s : ℝ) (z : Z) (x : A.outside) :
      A.ψ (w s z) z = x.val ↔ A.ψ s z = x.val := by
    constructor <;> intro he
    · rw [fixed s z (A.boundary _ _ (he.symm ▸ x.property))] at he
      exact he
    · rw [fixed s z (A.boundary _ _ (he.symm ▸ x.property))]
      exact he
  have hid (a b) : g a = g b ↔ f a = f b := by
    rcases a with ⟨⟨s, hs⟩, z⟩ | x <;> rcases b with ⟨⟨t, ht⟩, y⟩ | v
    · change A.ψ (w s z) z = A.ψ (w t y) y ↔ A.ψ s z = A.ψ t y
      rw [A.eq_iff, A.eq_iff]
      by_cases hzy : z = y
      · subst y
        exact and_congr_right (fun _ => reparam_iff hP (hm z) (endpoints z) hs ht)
      · simp [hzy]
    · exact edge s z v
    · exact eq_comm.trans ((edge t y x).trans eq_comm)
    · exact Iff.rfl
  obtain ⟨B, hB⟩ := descend hf hg sf sg hid
  exact ⟨B, fun x hx => hB (Sum.inr ⟨x,hx⟩), fun s z hs => hB (Sum.inl (⟨s,hs⟩,z))⟩

end Tubes
end Scottish115
