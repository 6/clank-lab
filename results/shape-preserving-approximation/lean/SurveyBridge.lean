import SurveyShape

/- Orient the geometric equivalences of SurveyShape as in Lemmas 4–6. -/
open Set
namespace KLPS

theorem shape_one_iff {f : Fn} (hf : ContDiffOn ℝ 1 f I) :
    Shape 1 f ↔ MonotoneOn f I :=
  (monotoneOn_iff_shape1 hf).symm

theorem shape_two_iff {f : Fn} (hf : ContDiffOn ℝ 2 f I) :
    Shape 2 f ↔ ConvexOn ℝ I f :=
  (convexOn_iff_shape2 hf).symm

theorem shape_three_iff {f : Fn} (hf : ContDiffOn ℝ 3 f I) :
    Shape 3 f ↔ ConvexOn ℝ (Ioo (-1 : ℝ) 1) (deriv f) :=
  (convexOn_deriv_iff_shape3 hf).symm

end KLPS
