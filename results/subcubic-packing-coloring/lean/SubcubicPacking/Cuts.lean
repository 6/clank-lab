-- Eliminating the auxiliary sums from the linear system.
import Mathlib.Tactic.Linarith

namespace SubcubicPacking.Rows
set_option autoImplicit false

/-- The inequalities between the counts and the auxiliary sums. -/
structure Sys (e t l x z r m q A B C d Qx Qt Ql M mx mt ml bx bt Y W Dc D a b j k : Int) : Prop where
  h1 : mx+mt+ml ≤ m
  h2 : 2*x-mx ≤ Qx
  h3 : t-mt ≤ Qt
  h4 : 2*l-ml ≤ Ql
  h5 : t+l ≤ M
  h6 : Qx+Qt+Ql+2*A+B ≤ 2*e
  h7 : M+Qx+Qt ≤ e+(bx+bt)+a+b
  h8 : 2*B+M+2*(Qx+Qt)+Ql+2*A ≤ 3*e+2*j+k+a+b
  h9 : B+Qx+Qt ≤ e+a+j+b
  h10 : 2*j+k ≤ bx+bt
  h11 : Y ≤ t
  h12 : W ≤ l
  h13 : 2*a+2*j+Y+W ≤ 2*x+2*r
  h14 : bx+Y+W ≤ 2*x+2*r
  h15 : bx+2*a+b ≤ 2*x
  h16 : a+b+2*j+D ≤ x
  h17 : b+k+2*j+D ≤ x
  h18 : bt+b ≤ Y
  h19 : k ≤ W
  h20 : 2*D ≤ Y
  h21 : 3*C ≤ z
  h22 : 3*C ≤ A+2*m+Dc
  h23 : Dc ≤ D
  h24 : 3*z ≤ 2*m+t+A+2*B+3*C
  h25 : t+l ≤ e
  pe : 0 ≤ e
  pt : 0 ≤ t
  pl : 0 ≤ l
  px : 0 ≤ x
  pz : 0 ≤ z
  pr : 0 ≤ r
  pm : 0 ≤ m
  pq : 0 ≤ q
  pA : 0 ≤ A
  pB : 0 ≤ B
  pC : 0 ≤ C
  pmx : 0 ≤ mx
  pmt : 0 ≤ mt
  pml : 0 ≤ ml
  pbx : 0 ≤ bx
  pbt : 0 ≤ bt
  pD : 0 ≤ D
  pa : 0 ≤ a
  pb : 0 ≤ b
  pj : 0 ≤ j
  pk : 0 ≤ k

variable {e t l x z r m q A B C d Qx Qt Ql M mx mt ml bx bt Y W Dc D a b j k : Int}
  (s : Sys e t l x z r m q A B C d Qx Qt Ql M mx mt ml bx bt Y W Dc D a b j k)
include s
theorem Sys.k1 : 22*t+29*l+23*x+27*z ≤ 29*e+6*r+56*m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k2 : 11*t+10*l+8*x ≤ 10*e+2*r+7*m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k3 : 2*t+2*l+3*x+3*z ≤ 3*e+6*m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k4 : 37*t+36*l+26*x+28*z ≤ 38*e+18*r+65*m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k5 : 9*t+9*l+7*x+A+6*B+15*C ≤ 9*e+2*r+16*m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k6 : 6*t+6*l+5*x+4*A+4*B ≤ 6*e+r+4*m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k7 : 6*C ≤ t+4*m+2*A := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k8 : 9*t+6*l+2*x+2*A+2*B ≤ 6*e+6*r+5*m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k9 : 3*t+2*l+3*x+2*A+2*B ≤ 3*e+2*m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k10 : t+x+B+3*C ≤ e+3*m+A := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k11 : 2*t+l+3*C ≤ e+x+2*r+3*m+A := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k12 : t+x+B ≤ e+m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k13 : 15*t+12*l+8*x+4*A+6*B+6*C ≤ 12*e+6*r+13*m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k14 : 3*C ≤ x+2*m+A := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith
theorem Sys.k15 : t+2*l+2*x+2*A+B ≤ 2*e+m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21⟩ := s
  linarith

end SubcubicPacking.Rows
