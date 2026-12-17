import Tree
import Frame
import Signs
import Annuli

/- Assemble one coordinate and verify its charges. -/
open Finset MeasureTheory Metric
open scoped Classical
namespace LineCase
noncomputable section
universe u
variable {X : Type u} [MetricSpace X] [MeasurableSpace X]
variable {μ : Measure X} {F : Finset X} {P : ℕ} {K δ B : ℝ} {f : X → ℝ}
variable {D : Frame X f F P K}

structure Defaults (D : Frame X f F P K) (μ : Measure X) (B : ℝ) where
  p : ℕ → X → X → ℝ
  bounded : ∀ i c x, |p i c x| ≤ 1
  left : ∀ i c x, f x ≤ f c - D.s i → p i c x = 0
  right : ∀ i c x, f c + D.s i ≤ f x → p i c x = 1
  fee : ∀ i c x y, D.s i * |p i c x - p i c y| ≤
    B * μ.real (ball c (D.s i) ∩ f ⁻¹' Set.uIcc (f x) (f y))

structure Signed (E : Label D μ δ B) where
  σ : ℕ → X → ℝ
  w : ℕ → X → ℝ
  sign : ∀ i c, |σ i c| = 1
  balance : ∀ i, ∀ c ∈ D.S i, w i c = σ i c * (D.s i * (E i c).J) +
    ∑ z ∈ D.S (i+1), if D.par i z = c then w (i+1) z else 0
  bound : ∀ i, ∀ c ∈ D.S i, ∀ b : ℝ, 0 ≤ b →
    (∀ j, i ≤ j → ∀ y ∈ D.S j, |D.s j * (E j y).J| ≤ b) → |w i c| ≤ b

def signLabel (E : Label D μ δ B) : Signed E :=
  let h := balanced D.S D.par (fun i c => D.s i * (E i c).J) D.N D.parent D.ends
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.2.1,h.choose_spec.choose_spec.2.2⟩

namespace Signed
variable {E : Label D μ δ B} (a : Signed E) (p : Defaults D μ B)

def tree : Tree X where
  levels := D.N
  nodes := D.S
  par := D.par
  parent := D.parent
  region := D.U
  nested := D.nested
  active := fun i c x => a.σ i c * (D.s i * (E i c).p x)
  fallback := fun i c x => a.w i c * p.p i c x

theorem sized (i : ℕ) : (a.tree p).Sized i (D.s i) := by
  intro c hc x
  constructor
  · change |a.σ i c * (D.s i * (E i c).p x)| ≤ _
    rw [abs_mul, a.sign, one_mul, abs_mul, abs_of_pos (D.pos i)]
    exact mul_le_of_le_one_right (D.pos i).le ((E i c).bounded x)
  · change |a.w i c * p.p i c x| ≤ _
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (p.bounded i c x)).trans
    apply a.bound i c hc _ (D.pos i).le
    intro j hj y _
    rw [abs_mul, abs_of_pos (D.pos j)]
    exact (mul_le_of_le_one_right (D.pos j).le (E j y).jump).trans (D.anti hj)

theorem packed (hk : 4 ≤ K) {x : X} (hx : x ∈ F) (i : ℕ) :
    ((a.tree p).seen i x x).card ≤ P := by
  apply le_trans _ (D.packing x hx i)
  apply card_le_card
  intro c hc
  obtain ⟨hn,hu⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨hn,?_⟩
  cases i with
  | zero =>
    apply (D.top _ hx _ hn).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (D.pos _).le
  | succ i =>
    have h1 := D.rad i _ (D.parent i c hn) x hu.1
    have h2 := D.shift i c hn
    have he := D.scale i 1
    rw [pow_one] at he
    rw [he]
    linarith [dist_triangle_right x c (D.par i c)]

theorem coherent (lip : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    (a.tree p).Coherent D.s := by
  intro i c hc x y hd hx hy
  have h := D.boundary i c hc x y hd hx hy
  have hr := D.pos i
  have far (z : X) (hz : z ∈ D.S (i+1)) (he : D.par i z = c) :
      |f z - f c| ≤ D.s i := by
    rw [← Real.dist_eq, ← he]
    exact (lip _ _).trans (D.shift i _ hz)
  have hh := D.anti (show i ≤ i+1 by omega)
  rw [Real.dist_eq] at h
  unfold Tree.correction
  change a.σ i c * (D.s i * (E i c).p x) - a.w i c * p.p i c x +
    (∑ z ∈ D.S (i+1), if D.par i z = c then a.w (i+1) z * p.p (i+1) z x else 0) = 0
  rcases le_abs.mp h with hl | hl
  · have hj := (E i c).right x (by linarith)
    rw [hj, p.right i c x (by linarith), mul_one, a.balance i c hc]
    have he : (∑ z ∈ D.S (i+1), if D.par i z = c then a.w (i+1) z * p.p (i+1) z x else 0) =
        ∑ z ∈ D.S (i+1), if D.par i z = c then a.w (i+1) z else 0 := by
      refine sum_congr rfl fun z hz => ?_
      split
      · rename_i he
        rw [p.right _ _ _ (by linarith [(abs_le.mp (far z hz he)).2]), mul_one]
      · rfl
    rw [he]
    ring
  · rw [(E i c).left x (by linarith), p.left i c x (by linarith), mul_zero, mul_zero, mul_zero,
      sub_zero, zero_add]
    refine sum_eq_zero fun z hz => ?_
    split
    · rename_i he
      rw [p.left _ _ _ (by linarith [(abs_le.mp (far z hz he)).1]), mul_zero]
    · rfl


theorem weight (i : ℕ) (c : X) (hc : c ∈ D.S i) : |a.w i c| ≤ D.s i := by
  apply a.bound i c hc _ (D.pos i).le
  intro j hj y _
  rw [abs_mul, abs_of_pos (D.pos j)]
  exact (mul_le_of_le_one_right (D.pos j).le (E j y).jump).trans (D.anti hj)

theorem fallback_eq (i : ℕ) (c x y : X) (hd : dist (f x) (f y) < 2*D.s i)
    (h : 3*D.s i ≤ dist (f x) (f c)) : p.p i c x = p.p i c y := by
  rw [Real.dist_eq] at hd h
  have hr := D.pos i
  rcases le_abs.mp h with he|he
  · rw [p.right _ _ _ (by linarith), p.right _ _ _ (by linarith [(abs_lt.mp hd).2])]
  · rw [p.left _ _ _ (by linarith), p.left _ _ _ (by linarith [(abs_lt.mp hd).1])]

variable [BorelSpace X]
theorem remote (hk : 4 ≤ K) (hd : δ ≤ 1) (lip : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {x y : X} (hx : x ∈ F) (i : ℕ) (hxy : dist x y < 2*D.s i)
    (c : X) (hc : c ∈ (a.tree p).seen i x y) :
    Remote μ f x y (δ*D.s i) ((3*K+4)*D.s i) B ((a.tree p).fee δ D.s x y i c) := by
  have zero : Remote μ f x y (δ*D.s i) ((3*K+4)*D.s i) B 0 :=
    ⟨∅,MeasurableSet.empty,Set.empty_subset _, by simp, by simp⟩
  obtain ⟨hn,reach⟩ := mem_filter.mp hc
  unfold Tree.fee
  split
  · rename_i hu
    split
    · rename_i h
      obtain ⟨A,hm,hsub,ha,hfee⟩ := (E i c).localFee x y hu.1 hu.2 h
      refine ⟨A,hm,hsub,ha,?_⟩
      change |a.σ i c * (D.s i * (E i c).p x) - a.σ i c * (D.s i * (E i c).p y)| ≤ _
      rw [← mul_sub, ← mul_sub, abs_mul, a.sign, one_mul]
      exact hfee
    · exact zero
  · rename_i hu
    have hr := D.pos i
    have hclose := (lip x y).trans_lt hxy
    change Remote _ _ _ _ _ _ _
      (a.w i c * p.p i c x - a.w i c * p.p i c y)
    by_cases he : p.p i c x = p.p i c y
    · rw [he, sub_self]
      exact zero
    have hfar : 4*D.s i ≤ dist x c := by
      by_contra! h
      have h1 := D.central i c hn x h
      have h2 : ¬D.U i c y := fun h' => hu ⟨h1,h'⟩
      have h3 := D.boundary i c hn x y hxy h1 h2
      exact he (fallback_eq p i c x y hclose (by linarith))
    have hnear : dist x c ≤ (2*K+2)*D.s i := by
      cases i with
      | zero =>
        exact (D.top x hx c hn).trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
      | succ j =>
        have h1 := D.rad j _ (D.parent j c hn) x reach.1
        have h2 := D.shift j c hn
        rw [D.scale j 1, pow_one]
        linarith [dist_triangle_right x c (D.par j c)]
    have cont : Continuous f := by
      refine Metric.continuous_iff.mpr fun z _ h => ⟨_,h,fun w hw => ?_⟩
      exact (lip w z).trans_lt hw
    refine ⟨ball c (D.s i) ∩ f ⁻¹' Set.uIcc (f x) (f y),
      isOpen_ball.measurableSet.inter (cont.measurable isClosed_Icc.measurableSet), Set.inter_subset_right,?_,?_⟩
    · intro z hz
      have hz' := mem_ball.mp hz.1
      constructor
      · linarith [mul_le_of_le_one_left hr.le hd, dist_triangle x z c]
      · linarith [mul_le_mul_of_nonneg_right hk hr.le, dist_triangle_right x z c]
    · rw [← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_right (a.weight i c hn) (abs_nonneg _)).trans
        (p.fee i c x y)

theorem paid (hk : 4 ≤ K) (hd : δ ≤ 1) (hd' : 0 < δ) (hb : 0 ≤ B)
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y) {W : ℝ} (hw : 0 < W)
    (mass : ∀ x y, μ (f ⁻¹' Set.uIcc (f x) (f y)) ≤ ENNReal.ofReal (W * dist (f x) (f y)))
    {J : ℕ} (hj : 3*K+4 < δ*2^J) {x y : X} (hx : x ∈ F)
    (k : ℕ) (hu : dist x y < 2*D.s k) :
    (a.tree p).Paid D.s δ x y k ((P * (J+1:ℝ) * B * W) * dist (f x) (f y)) := by
  have hm := mass x y
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (mul_nonneg hw.le dist_nonneg)] at hr
  unfold Tree.Paid
  apply le_trans (annuli μ x _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)
    (fun i => (a.tree p).seen i x y) (k+1) P J
    (fun i => (card_le_card ((a.tree p).seen_self i x y)).trans (a.packed p hk hx i))
    D.s D.scale D.pos δ _ B hd' (by linarith : 0 < 3*K+4) hb hj _ ?_)
  · rw [mul_assoc _ W]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  · intro i hi c hc
    exact a.remote p hk hd lip hx i (hu.trans_le
      (mul_le_mul_of_nonneg_left (D.anti (Nat.le_of_lt_succ hi)) (by norm_num))) c hc

end Signed
end
end LineCase
