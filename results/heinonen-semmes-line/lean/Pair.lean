import Frame
import Nets

namespace LineCase

universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] {F : Finset X} {P : ℕ}
  {K : ℝ} {f : X → ℝ}

theorem pairs (D : Frame X f F P K) (μ : MeasureTheory.Measure X) (δ B e : ℝ)
    (hk : 4 ≤ K) (he : 0 < e) (hs : e ≤ 1/16)
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (sub : ∀ i, D.S i ⊆ F)
    (netted : ∀ i < D.N, ∀ x ∈ F, ∃ c ∈ D.S i, dist x c < e*D.s i)
    (build : ∀ i, ∀ c ∈ D.S i, ∀ z ∈ D.S i, D.s i/2 ≤ dist c z → dist c z < 3*D.s i →
      dist (f c) (f z) < 3*e*D.s i →
      ∃ E : Event μ f (D.U i c) c (D.s i) δ K B,
        ∀ x y, dist x c < e*D.s i → dist y z < e*D.s i → |E.p x - E.p y| = 1) :
    ∃ E : Fin ((P+1)*(P+1)) → Label D μ δ B, Separates D μ δ B e E := by
  classical
  have hcolor (i : ℕ) := color (D.S i) ((2*K+2)*D.s i) P
    (fun x hx => D.packing x (sub i hx) i)
  let g (i : ℕ) : X → Fin (P+1) := Classical.choose (hcolor i)
  have hg (i : ℕ) := Classical.choose_spec (hcolor i)
  let good (i : ℕ) (c : X) (b : Fin (P+1)) (z : X) : Prop :=
    z ∈ D.S i ∧ g i z = b ∧ D.s i/2 ≤ dist c z ∧ dist c z < 3*D.s i ∧
      dist (f c) (f z) < 3*e*D.s i
  let pick (i : ℕ) (c : X) (b : Fin (P+1)) (hc : c ∈ D.S i) (h : ∃ z, good i c b z) :=
    let hz := Classical.choose_spec h
    build i c hc _ hz.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2
  let label (q : Fin (P+1) × Fin (P+1)) : Label D μ δ B :=
    fun i c =>
      if h : c ∈ D.S i ∧ g i c = q.1 ∧ ∃ z, good i c q.2 z then
        Classical.choose (pick i c q.2 h.1 h.2.2)
      else
        Event.zero μ f (D.U i c) c (D.s i) δ K B
  let index : Fin (P+1) × Fin (P+1) ≃ Fin ((P+1)*(P+1)) := finProdFinEquiv
  refine ⟨fun a => label (index.symm a), ?_⟩
  intro x hx y hy i hi hlow hupp hf
  obtain ⟨c, hc, hxc⟩ := netted i hi x hx
  obtain ⟨z, hz, hyz⟩ := netted i hi y hy
  have hscale := D.pos i
  have hes : e*D.s i ≤ D.s i/16 := by
    calc
      e*D.s i ≤ (1/16 : ℝ)*D.s i := mul_le_mul_of_nonneg_right hs hscale.le
      _ = D.s i/16 := by ring
  have hczlow : D.s i/2 ≤ dist c z := by
    have ht₁ := dist_triangle x c y
    have ht₂ := dist_triangle c z y
    rw [dist_comm z y] at ht₂
    linarith
  have hczupp : dist c z < 3*D.s i := by
    have ht₁ := dist_triangle c x z
    have ht₂ := dist_triangle x y z
    rw [dist_comm c x] at ht₁
    linarith
  have hfcz : dist (f c) (f z) < 3*e*D.s i := by
    have ht₁ := dist_triangle (f c) (f x) (f z)
    have ht₂ := dist_triangle (f x) (f y) (f z)
    have hl₁ := lip c x
    have hl₂ := lip y z
    rw [dist_comm c x] at hl₁
    linarith
  have hUx : D.U i c x := D.central i c hc x (by linarith)
  have hUy : D.U i c y := D.central i c hc y (by
    have ht := dist_triangle y x c
    rw [dist_comm y x] at ht
    linarith)
  refine ⟨index (g i c, g i z), c, hc, hUx, hUy, ?_, ?_⟩
  · have h : c ∈ D.S i ∧ g i c = g i c ∧ ∃ w, good i c (g i z) w :=
      ⟨hc, rfl, z, hz, rfl, hczlow, hczupp, hfcz⟩
    have hw : good i c (g i z) (Classical.choose h.2.2) := Classical.choose_spec h.2.2
    have hzw : z = Classical.choose h.2.2 := by
      apply hg i z hz _ hw.1 _ hw.2.1.symm
      have ht := dist_triangle z c (Classical.choose h.2.2)
      rw [dist_comm z c] at ht
      have huw := hw.2.2.2.1
      have hr : 6*D.s i ≤ (2*K+2)*D.s i :=
        mul_le_mul_of_nonneg_right (by linarith) hscale.le
      linarith
    have hyw : dist y (Classical.choose h.2.2) < e*D.s i := hzw ▸ hyz
    simp only [Equiv.symm_apply_apply, label, dite_eq_left h]
    exact Classical.choose_spec (pick i c (g i z) hc h.2.2) x y hxc hyw
  · intro w hw hwc hUwx _
    have hd : dist c w ≤ (2*K+2)*D.s i := by
      have ht := dist_triangle c x w
      rw [dist_comm c x] at ht
      have hrw := D.rad i w hw x hUwx
      have hr : (1+K)*D.s i ≤ (2*K+2)*D.s i :=
        mul_le_mul_of_nonneg_right (by linarith) hscale.le
      linarith
    have hne : ¬ (w ∈ D.S i ∧ g i w = g i c ∧ ∃ z', good i w (g i z) z') :=
      fun h => hwc (hg i c hc w hw hd h.2.1.symm).symm
    simp only [Equiv.symm_apply_apply, label, dite_eq_right hne, Event.zero]

end LineCase
