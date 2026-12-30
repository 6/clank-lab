import Eleven.Statement
import Rectangle.Cells

/-! Local estimates for a pair of height brackets. Horizontal coordinates
on each side are measured inwards from that side's true wall. -/
namespace Eleven
open Rectangle
noncomputable section

def half := Real.sqrt 3 / 2

theorem half_sq : half^2 = 3/4 := by
  unfold half
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem half_bounds : 0.86 ≤ half ∧ half ≤ 0.87 := by
  have hp : 0 ≤ half := by unfold half; positivity
  constructor <;> nlinarith [half_sq]

/-- A nonnegative component of a unit separation has a lower bound
when the other component has an upper bound. -/
private theorem disk {x y t d : ℝ} (hs : 1 ≤ x^2+y^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : y ≤ t) (hd : d^2+t^2 ≤ 1) : d ≤ x := by
  rw [add_comm] at hs hd
  simpa only [abs_of_nonneg hx] using gap hs ((abs_of_nonneg hy).le.trans ht) hd

private theorem three {y : Fin 4 → ℝ} {b d : ℝ} (h0 : 0 ≤ y 0) (h3 : y 3 ≤ b)
    (g : ∀ j : Fin 3, d ≤ y j.succ - y j.castSucc) :
    3*d ≤ b ∧ (∀ j : Fin 3, y j.succ - y j.castSucc ≤ b-2*d) ∧
    (∀ i : Fin 4, (i.val : ℝ)*d ≤ y i ∧ y i ≤ b-(3-i.val : ℝ)*d) := by
  have p : d ≤ y 1-y 0 := g 0
  have q : d ≤ y 2-y 1 := g 1
  have r : d ≤ y 3-y 2 := g 2
  refine ⟨by linarith,?_,?_⟩
  · intro j
    fin_cases j <;> norm_num <;> linarith
  · intro i
    fin_cases i <;> norm_num <;> constructor <;> linarith

/-- The middle point is within half the bracket length of one endpoint. -/
private theorem wall_gap {x u v y z Y : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ux : u ≤ x) (vx : v ≤ x)
    (l : 1 ≤ (x-u)^2+y^2) (r : 1 ≤ (x-v)^2+z^2)
    (hs : y+z ≤ 1+Y) (hY : 0 ≤ Y) (hY' : Y ≤ 0.0035) :
    half-0.3*Y ≤ x := by
  have h : (half-0.3*Y)^2+((1+Y)/2)^2 ≤ 1 := by
    have t : 0.5-0.6*half+0.34*Y ≤ 0 := by linarith [half_bounds.1]
    linarith only [half_sq,mul_nonpos_of_nonneg_of_nonpos hY t]
  rcases le_total y z with w|w
  · exact (disk l (sub_nonneg.mpr ux) hy (by linarith : y ≤ (1+Y)/2) h).trans
      (sub_le_self x hu)
  exact (disk r (sub_nonneg.mpr vx) hz (by linarith : z ≤ (1+Y)/2) h).trans
    (sub_le_self x hv)

/-- Once the middle column is narrow, both ends of every bracket must
lie close to the wall and each half-gap is close to 1/2. -/
private theorem pin {x u v y z Y D : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ux : u ≤ x) (vx : v ≤ x)
    (l : 1 ≤ (x-u)^2+y^2) (r : 1 ≤ (x-v)^2+z^2)
    (hs : y+z ≤ 1+Y) (hY : 0 ≤ Y) (hY' : Y ≤ 0.0035)
    (hD : 0 ≤ D) (hD' : D ≤ 0.0012) (hx : x ≤ half+D) :
    u ≤ 3*D+Y ∧ v ≤ 3*D+Y ∧ 1/2-2*D ≤ y ∧ y ≤ 1/2+(Y+2*D) := by
  have h : (1/2-2*D)^2+(half+D)^2 ≤ 1 := by
    have t : 2*half-2+5*D ≤ 0 := by linarith [half_bounds.2]
    linarith only [half_sq,mul_nonpos_of_nonneg_of_nonpos hD t]
  rw [add_comm] at l r
  have yl := disk l hy (sub_nonneg.mpr ux) ((sub_le_self x hu).trans hx) h
  have zl := disk r hz (sub_nonneg.mpr vx) ((sub_le_self x hv).trans hx) h
  let T := Y+2*D
  have yt : y ≤ 1/2+T := by unfold T; linarith
  have zt : z ≤ 1/2+T := by unfold T; linarith
  have g : (half-T)^2+(1/2+T)^2 ≤ 1 := by
    have t : 1-2*half+2*T ≤ 0 := by unfold T; linarith [half_bounds.1]
    have ht : 0 ≤ T := by unfold T; positivity
    linarith only [half_sq,mul_nonpos_of_nonneg_of_nonpos ht t]
  rw [add_comm] at l r
  have a := disk l (sub_nonneg.mpr ux) hy yt g
  have b := disk r (sub_nonneg.mpr vx) hz zt g
  unfold T at a b
  exact ⟨by linarith,by linarith,yl,yt⟩

private theorem squeeze {a b X Y : ℝ} (sm : Small a b) (ha : 1.730 ≤ a) (ha' : a ≤ 1.733)
    (eq : Y = b-3+3*X^2) (hY : 0 ≤ Y) (w : 2*(half-0.3*Y) ≤ a) :
    Y ≤ 30*X^2 ∧ a ≤ 2*half+3*X^2 := by
  have t : (1+a)*(b-3) ≤ -4*(a-2*half) := by
    unfold Small at sm
    unfold half
    linarith only [sm]
  have z : b-3 ≤ 0.9*Y := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+a by linarith)
    linarith only [t,w,mul_nonneg (sub_nonneg.mpr ha) hY,hY]
  have v : -3*X^2 ≤ b-3 := by linarith
  have p := mul_le_mul_of_nonneg_left v (show 0 ≤ 1+a by linarith)
  have k := mul_nonneg (show 0 ≤ 3-a by linarith) (sq_nonneg X)
  exact ⟨by linarith, by linarith only [p,t,k]⟩

private theorem vertical {x u y v X : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hx' : x ≤ X) (hu' : u ≤ X) (hy : y ≤ v) (hX : X ≤ 0.01)
    (hs : 1 ≤ (u-x)^2+(v-y)^2) : 1-X^2 ≤ v-y := by
  have t : |u-x| ≤ X := by rw [abs_le]; constructor <;> linarith
  have x2 : X^2 ≤ 1 := by nlinarith
  have g : X^2 + (1-X^2)^2 ≤ 1 := by
    linarith only [mul_nonneg (sq_nonneg X) (sub_nonneg.mpr x2)]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using gap hs t g

private theorem reflected {a b : ℝ} (p : Box 11 a b) (s : Bool) {i j : I}
    (ne : i ≠ j) : 1 ≤ (inward s a (p.x i) - inward s a (p.x j))^2 +
      (p.y i - p.y j)^2 := by
  cases s
  · exact p.sep i j ne
  · simp only [inward,ite_true]
    linarith only [p.sep i j ne]

set_option maxHeartbeats 1000000 in
theorem rigid {a b : ℝ} (p : Box 11 a b) (e : Labels) (sm : Small a b) (n : Near p e) :
    a = √3 ∧ b = 3 ∧ Pattern p.x p.y e := by
  let u (s : Bool) (i : Fin 4) := inward s a (p.x (e (outer s i)))
  let v (s : Bool) (i : Fin 4) := p.y (e (outer s i))
  let m (s : Bool) (j : Fin 3) := inward s a (p.x (e (mid j)))
  let z (j : Fin 3) := p.y (e (mid j))
  have u0 (s i) : 0 ≤ u s i := by
    cases s
    · exact (p.hx _).1
    · exact sub_nonneg.mpr (p.hx _).2
  have um (s i j) : u s i ≤ m s j := (n.wall s i).trans (n.inside s j)
  have ms (s j) : m s j + m (!s) j = a := by
    cases s <;> simp [m,inward]
  have lo (s j) : 0 ≤ z j - v s j.castSucc := sub_nonneg.mpr (n.between s j).1
  have hi (s j) : 0 ≤ v s j.succ - z j := sub_nonneg.mpr (n.between s j).2
  have sep (s j i) : 1 ≤ (m s j-u s i)^2+(z j-v s i)^2 :=
    reflected p s (e.injective.ne (show mid j ≠ outer s i from
      (by decide : ∀ (s : Bool) (j : Fin 3) (i : Fin 4), mid j ≠ outer s i) s j i))
  have sep' (s j i) : 1 ≤ (m s j-u s i)^2+(v s i-z j)^2 := by
    linarith only [sep s j i]
  obtain ⟨⟨s₀,i₀⟩,_,maximal⟩ := Finset.exists_max_image Finset.univ
    (fun t : Bool × Fin 4 => u t.1 t.2) Finset.univ_nonempty
  let X := u s₀ i₀
  have leX (s i) : u s i ≤ X := maximal (s,i) (Finset.mem_univ _)
  have hX : 0 ≤ X := u0 _ _
  have hX' : X ≤ 0.01 := n.wall _ _
  have gaps (s) (j : Fin 3) : 1-X^2 ≤ v s j.succ - v s j.castSucc := by
    have ne : outer s j.succ ≠ outer s j.castSucc :=
      (by decide : ∀ (s : Bool) (j : Fin 3), outer s j.succ ≠ outer s j.castSucc) s j
    exact vertical (u0 _ _) (u0 _ _) (leX s j.castSucc) (leX s j.succ)
      ((n.between s j).1.trans (n.between s j).2) hX' (reflected p s (e.injective.ne ne))
  have col (s) := three (y:=v s) (p.hy _).1 (p.hy _).2 (gaps s)
  let Y := b-3+3*X^2
  have hY : 0 ≤ Y := by unfold Y; linarith only [(col false).1]
  have hY' : Y ≤ 0.0035 := by
    unfold Y
    linarith only [n.top,pow_le_pow_left₀ hX hX' 2]
  have len (s) (j : Fin 3) : (z j-v s j.castSucc)+(v s j.succ-z j) ≤ 1+Y := by
    unfold Y
    linarith only [(col s).2.1 j,sq_nonneg X]
  have mw (s j) : half-0.3*Y ≤ m s j :=
    wall_gap (lo s j) (hi s j) (u0 _ _) (u0 _ _) (um _ _ _) (um _ _ _)
      (sep s j j.castSucc) (sep' s j j.succ) (len s j) hY hY'
  have w : 2*(half-0.3*Y) ≤ a := by
    have t : m false 0 + m true 0 = a := ms false 0
    linarith only [t,mw false 0,mw true 0]
  obtain ⟨ys,as'⟩ := squeeze (X:=X) (Y:=Y) sm n.lo n.hi rfl hY w
  let D := 12*X^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hD' : D ≤ 0.0012 := by unfold D; linarith only [pow_le_pow_left₀ hX hX' 2]
  have mx (s j) : m s j ≤ half+D := by
    unfold D
    linarith only [ms s j,mw (!s) j,as',ys]
  have ends (s j) := pin (lo s j) (hi s j) (u0 _ _) (u0 _ _) (um _ _ _) (um _ _ _)
    (sep s j j.castSucc) (sep' s j j.succ) (len s j) hY hY' hD hD' (mx s j)
  have xle : X ≤ 3*D+Y := by
    unfold X
    fin_cases i₀
    · exact (ends s₀ 0).1
    · exact (ends s₀ 1).1
    · exact (ends s₀ 2).1
    · exact (ends s₀ 2).2.1
  have xz : X = 0 := by
    unfold D at xle
    nlinarith only [hX,xle,ys,mul_nonneg hX (sub_nonneg.mpr hX')]
  have yz : Y = 0 := by rw [xz] at ys; linarith
  have dz : D = 0 := by unfold D; rw [xz]; norm_num
  have ea : a = √3 := by
    rw [yz] at w
    rw [xz] at as'
    unfold half at w as'
    linarith only [w,as']
  have eb : b = 3 := by unfold Y at yz; rw [xz] at yz; linarith only [yz]
  have vy (s i) : v s i = (i.val : ℝ) := by
    have t := (col s).2.2 i
    rw [xz,eb] at t
    linarith only [t]
  refine ⟨ea,eb,?_,?_⟩
  · intro s i
    have t : u s i = 0 := le_antisymm ((leX s i).trans_eq xz) (u0 _ _)
    refine ⟨?_,vy s i⟩
    cases s
    · exact t
    · change a - p.x _ = 0 at t
      change p.x _ = √3
      linarith only [t,ea]
  · intro j
    have mm : m false j = half := by linarith only [mx false j,mw false j,dz,yz]
    refine ⟨mm,?_⟩
    have br := (ends false j).2.2
    rw [vy,Fin.val_castSucc,dz,yz] at br
    change z j = _
    linarith only [br]

end
end Eleven
