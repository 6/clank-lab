import Clearance

/-! Supporting calculus for the clearance function on a half period. -/
namespace TrianglePacking.Slit
open Set Filter Topology

private theorem arc_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    v x = √(1-(1/2-x)^2)-H := by
  rw [v,d_zero _ (by rw [abs_of_nonneg hx.1]; exact hx.2),abs_of_nonneg hx.1]

theorem v_right : HasDerivWithinAt v (1/√3) (Ici 0) 0 := by
  have hf : HasDerivAt (fun x : ℝ => 1-(1/2-x)^2) 1 0 := by
    convert ((((hasDerivAt_id' (0 : ℝ)).const_sub (1/2)).pow 2).const_sub 1) using 1
    norm_num
  have he : 2*√(1-(1/2-(0 : ℝ))^2) = √3 := by
    rw [show 1-(1/2-(0 : ℝ))^2 = 3/4 by norm_num,Real.sqrt_div (by norm_num)]
    norm_num
    ring
  have hd := ((hf.sqrt (by norm_num)).sub_const H).hasDerivWithinAt (s := Ici 0)
  rw [he] at hd
  refine hd.congr_of_eventuallyEq ?_ (arc_eq (by constructor <;> norm_num))
  filter_upwards [Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1/2)] with x hx
  exact arc_eq hx

private theorem avg_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (x y : ℝ) :
    (a*x+b*y)^2 ≤ a*x^2+b*y^2 := by
  calc
    _ ≤ (a*x+b*y)^2 + a*b*(x-y)^2 := le_add_of_nonneg_right (by positivity)
    _ = (a+b)*(a*x^2+b*y^2) := by ring
    _ = _ := by rw [hab,one_mul]

theorem v_concave : ConcaveOn ℝ (Icc (0 : ℝ) (1/2)) v := by
  have hc : Convex ℝ (Icc (0 : ℝ) (1/2)) := convex_Icc _ _
  have circle (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
      (v x+H)^2 + (1/2-x)^2 = 1 := by
    simpa only [d_zero x (by rw [abs_of_nonneg hx.1]; exact hx.2),abs_of_nonneg hx.1]
      using clearance_sq x
  refine ⟨hc,?_⟩
  intro x hx y hy a b ha hb hab
  have hz := hc hx hy ha hb hab
  simp only [smul_eq_mul] at hz ⊢
  have h1 := avg_sq ha hb hab (v x+H) (v y+H)
  have h2 := avg_sq ha hb hab (1/2-x) (1/2-y)
  rw [show a*(1/2-x)+b*(1/2-y) = 1/2-(a*x+b*y) by linarith] at h2
  rw [show a*(v x+H)+b*(v y+H) = a*v x+b*v y+H by linarith [congrArg (· * H) hab]] at h1
  have hsq : (a*v x+b*v y+H)^2 ≤ (v (a*x+b*y)+H)^2 := by
    linarith only [h1,h2,circle _ hz,congrArg (a * ·) (circle x hx),
      congrArg (b * ·) (circle y hy),hab]
  nlinarith [(v_bounds (a*x+b*y)).1,height_lb]

end TrianglePacking.Slit
