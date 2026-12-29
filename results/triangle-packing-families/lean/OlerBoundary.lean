import OlerIntervals

/-! Bound the signed area by the x-coordinate slices of the triangle
and the perimeter by variation in the three barycentric coordinates. -/
namespace TrianglePacking.Oler
noncomputable section
open scoped Classical

def InTri (S : ℝ) (a : Pt) := 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.1+a.2 ≤ S

theorem axisX : Axis Prod.fst := by intro a b c d; unfold area; ring
theorem axisY : Axis Prod.snd := by intro a b c d; unfold area; ring
theorem axisXY : Axis (fun a => a.1+a.2) := by intro a b c d; unfold area; ring

theorem hex (x y : ℝ) : 4*(x^2+x*y+y^2) ≤ (|x|+|y|+|x+y|)^2 := by
  have ha : |x| ≤ |y|+|x+y| := by
    simpa [add_comm] using abs_sub (x+y) y
  have hb : |y| ≤ |x|+|x+y| := by
    simpa [add_comm] using abs_sub (y+x) x
  have hc := abs_add_le x y
  nlinarith only [sq_abs x,sq_abs y,sq_abs (x+y),
    mul_le_mul_of_nonneg_right ha (abs_nonneg x),
    mul_le_mul_of_nonneg_right hb (abs_nonneg y),
    mul_le_mul_of_nonneg_right hc (abs_nonneg (x+y))]

theorem len_bound (a b : Pt) : 2*len a b ≤
    |b.1-a.1|+|b.2-a.2|+|(b.1+b.2)-(a.1+a.2)| := by
  rw [show b.1+b.2-(a.1+a.2) = (b.1-a.1)+(b.2-a.2) by ring]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,len_sq]
  norm_num [sq]
  exact hex _ _

theorem flux_bound {S : ℝ} {a b : Pt} (ha : InTri S a) (hb : InTri S b) :
    flux a b ≤ max ((S-b.1)^2-(S-a.1)^2) 0 := by
  unfold flux
  unfold InTri at ha hb
  rcases le_total a.1 b.1 with h | h
  · exact le_max_of_le_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith))
  · apply le_max_of_le_left
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2*S-a.1-b.1-(a.2+b.2) by linarith)]

variable {I : Type} [Fintype I] {p : I → Pt} {S : ℝ}

def total (p : I → Pt) (u : Pt → ℝ) := ∑ a, ∑ b, flag (Rim p a b)*|u (p b)-u (p a)|

theorem total_bound (hg : Generic p) (hS : 0 ≤ S) {u : Pt → ℝ} (hu : Axis u)
    (hh : ∀ i, 0 ≤ u (p i) ∧ u (p i) ≤ S) : total p u ≤ 2*S := by
  have h1 := projection hg hu hS hh (fun _ _ h => h)
  have h2 := projection hg (hu.rev S) (v := fun a => S-u a) hS
    (fun i => ⟨by linarith [hh i],by linarith [hh i]⟩) (fun _ _ h => h)
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  unfold total variation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← mul_add]
  congr 1
  rcases le_total (u (p a)) (u (p b)) with h | h
  · rw [abs_of_nonneg (by linarith),max_eq_left (by linarith),max_eq_right (by linarith),add_zero]
  · rw [abs_of_nonpos (by linarith),max_eq_right (by linarith),max_eq_left (by linarith)]
    ring

theorem boundary_bound (hg : Generic p) (hS : 0 ≤ S) (h : ∀ i, InTri S (p i)) :
    (∑ a, ∑ b, cost p a b) ≤ S^2+3*S := by
  have hx := total_bound hg hS axisX (fun i => ⟨(h i).1,by linarith [(h i).2]⟩)
  have hy := total_bound hg hS axisY (fun i => ⟨(h i).2.1,by linarith [(h i).1,(h i).2.2]⟩)
  have hz := total_bound hg hS axisXY (fun i => ⟨add_nonneg (h i).1 (h i).2.1,(h i).2.2⟩)
  have hs (i : I) : 0 ≤ S-(p i).1 := by linarith [(h i).2]
  have hf := projection hg (axisX.rev S) (v := fun a => (S-a.1)^2) (sq_nonneg S)
    (fun i => ⟨sq_nonneg _,pow_le_pow_left₀ (hs i) (by linarith [(h i).1]) _⟩)
    (fun i j hij => pow_le_pow_left₀ (hs i) hij _)
  have hh (a b : I) : 2*cost p a b ≤
      2*(flag (Rim p a b)*max ((S-(p b).1)^2-(S-(p a).1)^2) 0) +
      flag (Rim p a b)*|(p b).1-(p a).1| + flag (Rim p a b)*|(p b).2-(p a).2| +
      flag (Rim p a b)*|((p b).1+(p b).2)-((p a).1+(p a).2)| := by
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left (len_bound (p a) (p b)) (flag_nonneg (Rim p a b)),
      mul_le_mul_of_nonneg_left (flux_bound (h a) (h b)) (flag_nonneg (Rim p a b))]
  have hall := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hh i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hall
  unfold total at hx hy hz
  unfold variation at hf
  linarith

theorem generic_bound (hg : Generic p) (hS : 0 ≤ S) (h : ∀ i, InTri S (p i))
    (hs : Spaced p) : 2*(Fintype.card I : ℝ) ≤ (S+1)*(S+2) := by
  linarith [point_count hg hs,boundary_bound hg hS h]

end
end TrianglePacking.Oler
