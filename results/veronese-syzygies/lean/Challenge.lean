import Bounds

/-! The integer lemmas of Appendix G. The geometric theorem has a written proof. -/

example (d : Int) (h : 6 ≤ d) :
    2*d+1+min (d-4) ((d+5)/2) = min (3*d-3) ((5*d+7)/2) ∧
    (min (3*d-3) ((5*d+7)/2) = 3*d-3 ↔ d ≤ 13) :=
  Veronese.endpoint d h

example (d v : Int) (h : 1 ≤ v ∧ v ≤ d-4) :
    d-3 ≤ v*(d-2-v) ∧ d-2 ≤ v*(d-1-v) :=
  Veronese.concavity d v h

example (u r i : Int) (h : 6 ≤ u ∧ r ≤ 3*u-5 ∧ 2 ≤ i) :
    r+i < (i+1)*(u+i+1) :=
  Veronese.diagonal u r i h

example (u s a : Int) (h : 6 ≤ u ∧ s ≤ 2*u-6) :
    s < 3*(u-3) ∧
    (a ≤ 4 → s+a+3 < 2*(u+2)) ∧
    (a ≤ 6 → (u ≤ 7 → 2*s+a+1 < 3*(u+2)) ∧
       (8 ≤ u → s < 4*(u-5) ∧ s+a+4 < 3*(u+2))) ∧
    (7 ≤ a → 2*s+a+1 < ((a+1)/2)*(u+2)) :=
  Veronese.line u s a h

example (d b g t p z : Int)
    (h : 6 ≤ d ∧ d-1 ≤ b ∧ g ≤ d-4 ∧ t ≤ p+1 ∧ 1 ≤ z ∧ p ≤ 3*z) :
    (z = 1 → g+t+2 < b+p+1) ∧
    (2 ≤ z → g+t+2*z < z*(b+2)) :=
  Veronese.bott d b g t p z h

example (d b g t v w : Int)
    (h : 1 ≤ v ∧ v ≤ d-4 ∧ w ≤ v ∧ t ≤ 1 ∧ g ≤ d-4) :
    (d ≤ b → g+t < v*(b-t-w)) ∧
    (d-1 ≤ b → g < v*(b-t-w)) :=
  Veronese.kostant d b g t v w h

example (d c g m : Int) (h : c ≤ d-4 ∧ g ≤ c-3 ∧ d+3 ≤ m) :
    c+1 < d-1 ∧ g+3 < m+2 :=
  Veronese.margins d c g m h

example (d k p z : Int)
    (h : 6 ≤ d ∧ 2 ≤ z ∧ 1 ≤ p ∧ p+k ≤ 3*z) :
    d+5+k < z*(d+4) :=
  Veronese.manyCrossings d k p z h

example (d c j p : Int)
    (h : 2*c ≤ d+5 ∧ 0 ≤ j ∧ 1 ≤ p) :
    (p = 1 → 2*c-j < d+4+p+1) ∧
    (2 ≤ j ∨ (1 ≤ j ∧ 2 ≤ p) ∨ 3 ≤ p → 2*c-j < d+2+p+1) :=
  Veronese.lastTail d c j p h

example (d x y : Int) (h : x ≤ d ∧ y ≤ d) :
    d+4 ≤ y+2*(2*d+2-x-y) :=
  Veronese.thirdPart d x y h

example (d c g : Int) (h : 2*c ≤ d+5 ∧ g ≤ c) :
    (g < c → 2*g ≤ d+3) ∧
    (d+3 < 2*g → g = c ∧ 2*g ≤ d+5) :=
  Veronese.filtration d c g h

example (d c i : Int) (h : c ≤ d-4 ∧ i ≤ 2) :
    2*d+2+c+i-2*(d+3) ≤ c-2 ∧ c+1 < d-1 :=
  Veronese.tailCutoff d c i h

example (u r l m c g : Int)
    (h : 6 ≤ u ∧ u+1 ≤ l ∧ c ≤ u-5) :
    (r ≤ 2*u-1 ∧ l+m ≤ r → m ≤ u-2 ∧ r ≤ 3*u-5) ∧
    (r = 2*u+c ∧ l+m+g = r ∧ c+1 ≤ g → m ≤ u-2 ∧ r ≤ 3*u-5) :=
  Veronese.shortRange u r l m c g h

example (d c k i p : Int)
    (h : 6 ≤ d ∧ c ≤ d-4 ∧ c+4 ≤ k ∧ 0 ≤ i ∧ p = 2*d+1+c) :
    p-k-2*i+1 ≤ 2*d-2 ∧ d-1 ≤ d+d*i-1 ∧
    p-k-2*i+1 ≤ 2*(d+d*i-1) ∧
    p-k-2*i ≤ 2*d-2 ∧ d-1 ≤ d+d*i ∧
    p-k-2*i ≤ 2*(d+d*i) :=
  Veronese.lengthReduction d c k i p h

example (u l m a i : Int)
    (h : u+1 ≤ l ∧ m ≤ u-2 ∧ a ≤ 2 ∧ i ≤ a+1) :
    u-1 ≤ l-i+1 ∧ m < l-i+1 ∧ m+a+1 < u+2 :=
  Veronese.lineLow u l m a i h

example (d c g j b s : Int)
    (h : 6 ≤ d ∧ c ≤ d-4 ∧ 0 ≤ j ∧ j ≤ g ∧ g ≤ c ∧ b ≤ d-1 ∧ s = 2*d+2+c-g) :
    s ≤ 3*d-2 ∧ 1 ≤ s-2*j ∧ (s-2*j)+3*j ≤ 3*d-2 ∧
    d < s-b ∧ 4 ≤ s-2*b ∧ (b ≤ d-2 → 6 ≤ s-2*b) :=
  Veronese.markedParams d c g j b s h

example (d j k v : Int)
    (h : 6 ≤ d ∧ 1 ≤ j ∧ j ≤ d-4 ∧ k+3*j ≤ 3*d-2 ∧ 1 ≤ v ∧ v ≤ 2) :
    (d-2)*(d-1)/2+3*j+1+v ≤ (d+1)*(d+2)/2-1-k+v ∧
    (j-2+v)*(j-1+v)/2 < (d-2)*(d-1)/2+3*j+1+v :=
  Veronese.planeDuality d j k v h

example (d j k a : Int)
    (h : 6 ≤ d ∧ 1 ≤ j ∧ j ≤ d-4 ∧ k+3*j ≤ 3*d-2 ∧ a = d-j) :
    (j = 1 → (d+1)*(d+2)/2-4-k-(d-2)*(d-1)/2 = 3*d-4-k ∧ 1 ≤ 3*d-4-k) ∧
    (2 ≤ j → j*(j-1)/2+j*a+a*a = (d-2)*(d-1)/2+j-2+(a+1)*(a+2)/2 ∧
      (d-2)*(d-1)/2+j ≤ (d+1)*(d+2)/2-2*j-2-k ∧
      (d-2)*(d-1)/2+j-2 < (d-2)*(d-1)/2+j) :=
  Veronese.planeInterp d j k a h

example (d c g b p s i k : Int)
    (h : 2*g ≤ d+3 ∧ g ≤ c ∧ d ≤ b ∧ 1 ≤ p ∧ s = 2*d+2+c-g) :
    2-i ≤ s-i-2*d ∧ d+2 ≤ (b+i)+(s-i-2*d) ∧
    2*g+k < d+2+p+k+1 :=
  Veronese.separating d c g b p s i k h

example (d a' b s i : Int)
    (h : 0 ≤ i ∧ d-1 ≤ b ∧ b ≤ a' ∧ s = 2*d+2 ∧ a'+b = s-i) :
    i ≤ 4 ∧ d+1 ≤ a'+i ∧ (s-i-d-b)+(b+i) = d+2 ∧
    s+2 < 2*(d+3) ∧ s+4 = 2*(d+3) :=
  Veronese.exceptionalTail d a' b s i h

-- The change in slope and the first degree below the predicted endpoint.
example : min (3*13-3 : Int) ((5*13+7)/2) = 36 := by decide
example : min (3*14-3 : Int) ((5*14+7)/2) = 38 := by decide

/-- info: 'Veronese.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.endpoint

/-- info: 'Veronese.concavity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.concavity

/-- info: 'Veronese.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.diagonal

/-- info: 'Veronese.line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.line

/-- info: 'Veronese.bott' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.bott

/-- info: 'Veronese.kostant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.kostant

/-- info: 'Veronese.margins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.margins

/-- info: 'Veronese.manyCrossings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.manyCrossings

/-- info: 'Veronese.lastTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.lastTail

/-- info: 'Veronese.thirdPart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.thirdPart

/-- info: 'Veronese.filtration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.filtration

/-- info: 'Veronese.tailCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.tailCutoff

/-- info: 'Veronese.shortRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.shortRange

/-- info: 'Veronese.lengthReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.lengthReduction

/-- info: 'Veronese.lineLow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.lineLow

/-- info: 'Veronese.markedParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.markedParams

/-- info: 'Veronese.planeDuality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.planeDuality

/-- info: 'Veronese.planeInterp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.planeInterp

/-- info: 'Veronese.separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.separating

/-- info: 'Veronese.exceptionalTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Veronese.exceptionalTail
