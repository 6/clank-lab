import Rebuild
namespace Gompf.Gram
namespace Ratio
def unit : Int := 1000000000
theorem up : 0 < unit := by decide
def ceil (x y : Int) := -( (-x) / y )

theorem rounded {d : Int} (hd : 0 < d) (x : Int) :
    x ≤ ceil x d * d := by
  have h := Int.emod_add_mul_ediv (-x) d
  have k := Int.emod_nonneg (-x) (Int.ne_of_gt hd)
  unfold ceil; grind only

structure Cap (x d c : Int) : Prop where
  nx : 0 ≤ x
  pd : 0 < d
  le : unit*x ≤ c*d

variable {x y d e a b c t m n u v : Int}

theorem Cap.nn (k : Cap x d a) : 0 ≤ a := by
  apply Int.le_of_mul_le_mul_right _ k.pd
  rw [Int.zero_mul]
  exact Int.le_trans (Int.mul_nonneg (Int.le_of_lt up) k.nx) k.le

theorem Cap.times (h : Cap x d a) (k : Cap y e b) :
    Cap (x*y) (d*e) (ceil (a*b) unit) := by
  refine ⟨Int.mul_nonneg h.nx k.nx,Int.mul_pos h.pd k.pd,?_⟩
  have g := Int.mul_le_mul h.le k.le (Int.mul_nonneg (Int.le_of_lt up) k.nx)
    (Int.mul_nonneg h.nn (Int.le_of_lt h.pd))
  have j := Int.mul_le_mul_of_nonneg_right (rounded up (a*b))
    (Int.le_of_lt (Int.mul_pos h.pd k.pd))
  apply Int.le_of_mul_le_mul_left _ up
  grind only

theorem Cap.pad (h : Cap x d a) (he : 0 < e) : Cap (x*e) (d*e) a := by
  refine ⟨Int.mul_nonneg h.nx (Int.le_of_lt he),Int.mul_pos h.pd he,?_⟩
  have := Int.mul_le_mul_of_nonneg_right h.le (Int.le_of_lt he)
  grind only

theorem Cap.scale (h : Cap x d a) (hc : 0 ≤ c) : Cap (c*x) d (c*a) := by
  refine ⟨Int.mul_nonneg hc h.nx,h.pd,?_⟩
  have := Int.mul_le_mul_of_nonneg_left h.le hc
  grind only

theorem Cap.change (h : Cap x d a) (l : x = y) (r : d = e) : Cap y e a :=
  l ▸ r ▸ h

theorem Cap.cancel (h : Cap (x*t) (d*t) a) (ht : 0 < t) : Cap x d a := by
  obtain ⟨hx,hd,le⟩ := h
  refine ⟨Int.le_of_mul_le_mul_right (by rw [Int.zero_mul]; exact hx) ht,
    Int.lt_of_mul_lt_mul_right (by rw [Int.zero_mul]; exact hd) (Int.le_of_lt ht),?_⟩
  apply Int.le_of_mul_le_mul_right _ ht
  grind only

theorem cap_of_ratio (hx : 0 ≤ x) (hd : 0 < d) (hv : 0 < v)
    (l : v*x ≤ u*d) : Cap x d (ceil (unit*u) v) := by
  refine ⟨hx,hd,?_⟩
  have l₁ := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt up)
  have l₂ := Int.mul_le_mul_of_nonneg_right (rounded hv (unit*u)) (Int.le_of_lt hd)
  apply Int.le_of_mul_le_mul_left _ hv
  grind only
end Ratio
namespace Ratio

variable {m M a b n d u v j : Int}
def total (m M a : Int) := m+M+3*a
def prod (m M a : Int) := (m+a)*(M+a)
def capA (j a b v : Int) := ceil (unit*(b*v+a*a+j*j+3*a*j)) (j*v)
def capH (j a b v : Int) := ceil (unit*((2*j+3*a)*(b*v+a*a))) (j*v)
def capT (j a b v : Int) := b*unit+a*capA j a b v

structure Range (m M a b d j v : Int) : Prop where
  pj : 0 < j
  pv : 0 < v
  pa : 0 < a
  pb : 0 < b
  low : j ≤ m
  high : m ≤ M
  small : v ≤ d
  bound : m*M ≤ b*d+a*a

theorem Range.sumCap (r : Range m M a b d j v) :
    Cap (total m M a) d (capA j a b v) := by
  obtain ⟨hj,hv,ha,hb,lo,hi,sd,pr⟩ := r
  unfold capA total
  apply cap_of_ratio (by omega) (by omega) (Int.mul_pos hj hv)
  have l := Int.mul_nonneg (show 0 ≤ m-j by omega) (show 0 ≤ M-j by omega)
  have w := Int.mul_le_mul_of_nonneg_right pr (Int.le_of_lt hv)
  have z := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt hv)
  have h := Int.mul_le_mul_of_nonneg_left sd
    (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt ha) (Int.le_of_lt ha))
      (Int.mul_nonneg (Int.le_of_lt hj) (Int.le_of_lt hj)))
      (Int.mul_nonneg (by omega : 0 ≤ 3*a) (Int.le_of_lt hj)))
  grind only

theorem Range.highCap (r : Range m M a b d j v) :
    Cap (m*total m M a) d (capH j a b v) := by
  obtain ⟨hj,hv,ha,hb,lo,hi,sd,pr⟩ := r
  unfold capH total
  apply cap_of_ratio (Int.mul_nonneg (by omega) (by omega)) (by omega) (Int.mul_pos hj hv)
  have h₁ := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ m by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left (show j ≤ M by omega) (show 0 ≤ m by omega)
  have w₁ := Int.mul_le_mul_of_nonneg_left h₁ (Int.le_of_lt (Int.mul_pos hj hv))
  have w₂ := Int.mul_le_mul_of_nonneg_left h₂ (Int.mul_nonneg (by omega : 0 ≤ 3*a) (Int.le_of_lt hv))
  have w₃ := Int.mul_le_mul_of_nonneg_left pr (Int.mul_nonneg (by omega : 0 ≤ 2*j+3*a) (Int.le_of_lt hv))
  have w₄ := Int.mul_le_mul_of_nonneg_left sd (Int.mul_nonneg (by omega : 0 ≤ 2*j+3*a)
    (Int.le_of_lt (Int.mul_pos ha ha)))
  grind only

theorem Range.prodCap (r : Range m M a b d j v) :
    Cap (prod m M a) d (capT j a b v) := by
  have e := r.sumCap
  have h := Int.mul_le_mul_of_nonneg_left e.le (Int.le_of_lt r.pa)
  have k := Int.mul_le_mul_of_nonneg_left r.bound (Int.le_of_lt up)
  have t := Int.mul_nonneg (Int.le_of_lt up) (Int.le_of_lt (Int.mul_pos r.pa r.pa))
  have := r.pa
  have := r.low
  have := r.high
  have := r.pj
  refine ⟨Int.mul_nonneg (by omega : 0 ≤ m+a) (by omega : 0 ≤ M+a),e.pd,?_⟩
  unfold capT; unfold total at h; unfold prod
  grind only

end Ratio
namespace Ratio

def err (a : Int) := a*(2*a+6)
def size (a m n : Int) := 100*m*(m+a)*(a*n+m+err a)
def capD (j a u B : Int) := ceil (unit*(100*(j+a)*(a*u+j+err a))) (B*j*j*u)

variable {a B m n d u j : Int}

theorem err_nn (h : 0 < a) : 0 ≤ err a :=
  Int.mul_nonneg (by omega) (by omega)

theorem lower (ha : 0 < a) (hm : 0 < m) (hu : 0 < u) (hn : u ≤ n)
    (hd : 2*n-5 ≤ d) (hb : 0 < B) (h : B*d ≤ size a m n)
    (cut : size a (j-1) u < B*(2*u-5)) : j ≤ m := by
  by_cases l : j ≤ m
  · exact l
  have em := err_nn ha
  have z := Int.mul_le_mul (show 100*m ≤ 100*(j-1) by omega)
    (show m+a ≤ j-1+a by omega) (by omega) (by omega)
  have s := Int.mul_le_mul_of_nonneg_left (show a*n+m+err a ≤ a*n+(j-1)+err a by omega)
    (Int.mul_nonneg (by omega : 0 ≤ 100*m) (by omega : 0 ≤ m+a))
  have q := Int.mul_le_mul_of_nonneg_right z (show 0 ≤ a*n+(j-1)+err a by
    have := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ n); omega)
  have v := Int.mul_le_mul_of_nonneg_left hn
    (Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ 100*(j-1)) (by omega : 0 ≤ j-1+a))
      (by omega : 0 ≤ j-1+err a))
  have w := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt (Int.mul_pos hu hb))
  have x := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hb)
  have y := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hu)
  have t := Int.mul_lt_mul_of_pos_left cut (by omega : 0 < n)
  have r := Int.mul_le_mul_of_nonneg_left (Int.le_trans s q) (Int.le_of_lt hu)
  unfold size at y t
  grind only

theorem capEdge (ha : 0 < a) (hj : 0 < j) (hu : 0 < u) (hn : u ≤ n)
    (hm : j ≤ m) (hd : 0 < d) (hb : 0 < B) (h : B*d ≤ size a m n) :
    Cap d (m*m*m*n) (capD j a u B) := by
  have pm : 0 < m := by omega
  have pn : 0 < n := by omega
  apply cap_of_ratio (Int.le_of_lt hd) (Int.mul_pos (Int.mul_pos (Int.mul_pos pm pm) pm) pn)
    (Int.mul_pos (Int.mul_pos (Int.mul_pos hb hj) hj) hu)
  have l : j*(m+a) ≤ (j+a)*m := by
    have := Int.mul_le_mul_of_nonneg_left hm (Int.le_of_lt ha)
    grind only
  have q : j*u*(a*n+m+err a) ≤ (a*u+j+err a)*m*n := by
    have := Int.mul_le_mul_of_nonneg_left hm
      (Int.le_of_lt (Int.mul_pos (Int.mul_pos ha hu) pn))
    have := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt (Int.mul_pos hj pm))
    have gg := Int.mul_le_mul hm hn (Int.le_of_lt hu) (Int.le_of_lt pm)
    have := Int.mul_le_mul_of_nonneg_right gg (err_nn ha)
    grind only
  have gh := Int.mul_le_mul l q
    (Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hj hu)) (by
      have := Int.mul_pos ha pn; have := err_nn ha; omega))
    (Int.mul_nonneg (by omega) (by omega))
  have p := Int.mul_le_mul_of_nonneg_left gh (by omega : 0 ≤ 100*m)
  have t := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos (Int.mul_pos hj hj) hu))
  unfold size at t
  grind only

end Ratio
end Gompf.Gram
