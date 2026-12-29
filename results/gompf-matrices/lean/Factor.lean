import Moments
namespace Gompf.Gram

theorem det_tp (a : M) : det (tp a) = det a := by
  simp only [det,tp,dot,cross]; grind only

theorem det_cycle (a b c : V) : det ⟨a,b,c⟩ = det ⟨c,a,b⟩ := by
  simp only [det,dot,cross]; grind only

theorem rows_map (a : M) (x y z : V) :
    det ⟨mv a x,mv a y,mv a z⟩ = det ⟨x,y,z⟩ * det a := by
  have e := detMul ⟨x,y,z⟩ (tp a)
  rw [det_tp] at e
  exact e

theorem trans (a : M) : tp (tp a) = a := rfl

theorem cs_tp {p : M} (h : CS p) : CS (tp p) :=
  ⟨(det_tp p).trans h.1,(det_tp (minusId p)).trans h.2⟩

theorem tr_tp (a : M) : tr (tp a) = tr a := rfl
theorem q_tp (a : M) : q (tp a) = tp (q a) := by
  ext <;> simp only [tp,q,adj,cross] <;> grind only
theorem r_tp (a : M) : r (tp a) = tp (r a) := by
  ext <;> simp only [r,scale,sc,minusId,tp,adj,cross] <;> grind only

variable {p : M} (L w : V)

def rows (p : M) (w : V) : M := ⟨mv p w,mv (q p) w,mv (r p) w⟩

theorem first_factor (h : CS p) :
    det ⟨w,mv p w,mv (q p) w⟩ = det ⟨w,mv p w,mv p (mv p w)⟩ := by
  have e := rows_map p w (mv p w) (mv (q p) w)
  rw [←mvMul p (q p),pq h,eyeV,h.1,Int.mul_one,det_cycle] at e
  exact e.symm

theorem second_factor (p : M) :
    det (rows p w) = (tr p-1)*det ⟨w,mv p w,mv (q p) w⟩ := by
  have s := sum (cross (mv p w) (mv (q p) w)) w p
  have a (x y : V) : dot (cross x y) x = 0 := by unfold dot cross; grind only
  have b (x y : V) : dot (cross x y) y = 0 := by unfold dot cross; grind only
  rw [a,b,Int.zero_add,Int.zero_add,dotSymm,dotSymm _ w] at s
  rw [rows,det_cycle]
  exact s

theorem base_rows_value (h : CS p) (hn : 70 ≤ tr p) :
    mag (det (rows p w)) = (tr p-1)*value p w := by
  rw [second_factor,first_factor w h,mag_convert _ _ (by omega),det_cycle]
  unfold value
  rw [dotSymm]
  rfl

theorem rows_value (h : CS p) (hn : 30000 ≤ tr p) :
    mag (det (rows p w)) = (tr p-1)*value p w :=
  base_rows_value w h (by omega)

theorem gram_eq (h : CS p) :
    gram (tr p) (dot L w) (dot L (mv p w)) (dot L (mv (q p) w)) (dot L (mv (r p) w)) =
    mul (rows (tp p) L) (tp (rows p w)) := by
  have pq₀ : mv p (mv (q p) w) = w := by rw [←mvMul,pq h,eyeV]
  have qp₀ : mv (q p) (mv p w) = w := by rw [←mvMul,qp h,eyeV]
  symm
  simp only [rows,q_tp,r_tp,mul,trans]
  have x (a : M) (b : V) : (mv a b).x = dot a.a b := rfl
  have y (a : M) (b : V) : (mv a b).y = dot a.b b := rfl
  have z (a : M) (b : V) : (mv a b).z = dot a.c b := rfl
  have e (a b : M) : dot (mv a w) (mv (tp b) L) = dot L (mv b (mv a w)) := by
    rw [dotSymm,dotFlip]
  ext <;> simp only [gram,x,y,z,e,pp L w h,qq L w h,rr L w h,pq₀,qp₀,
    pr L w h,rp L w h,qr L w h,rq L w h]

theorem base_gram_value (h : CS p) (hn : 70 ≤ tr p) :
    mag (det (gram (tr p) (dot L w) (dot L (mv p w)) (dot L (mv (q p) w)) (dot L (mv (r p) w)))) =
      (tr p-1)*(tr p-1)*value (tp p) L*value p w := by
  rw [gram_eq L w h,detMul,det_tp,mag_mul,base_rows_value w h hn,
      base_rows_value L (cs_tp h) hn,tr_tp]
  grind only


theorem gram_value (h : CS p) (hn : 30000 ≤ tr p) :
    mag (det (gram (tr p) (dot L w) (dot L (mv p w)) (dot L (mv (q p) w)) (dot L (mv (r p) w)))) =
      (tr p-1)*(tr p-1)*value (tp p) L*value p w :=
  base_gram_value L w h (by omega)

theorem good_cancel {n y k d e : Int}
    (hn : 30000 ≤ n) (hd : 0 < d)
    (g : Good n y (k*d) ((n-1)*(n-1)*(d*d)*e)) :
    10*n*n*mag (y*k) ≤ 43*d*e := by
  unfold Good at g
  rw [←Int.mul_assoc y,mag_mul,mag_pos (Int.le_of_lt hd)] at g
  apply Int.le_of_mul_le_mul_left _
    (Int.mul_pos (Int.mul_pos (show 0 < n-1 by omega) (show 0 < n-1 by omega)) hd)
  grind only

theorem select {n y k d e : Int}
    (hn : 30000 ≤ n) (hd : 0 < d) (cap : d ≤ 2*n) (he : 100*e ≤ 218*n)
    (g : Good n y (k*d) ((n-1)*(n-1)*(d*d)*e)) :
    mag (y*k) ≤ 18 ∧ 3000*mag (y*k) ≤ d := by
  have m := good_cancel hn hd g
  have r := Int.mul_le_mul_of_nonneg_left he (Int.le_of_lt hd)
  have u := Int.mul_le_mul_of_nonneg_right cap (show 0 ≤ n by omega)
  have z := Int.mul_le_mul_of_nonneg_left hn (mag_ge (y*k))
  have e₁ : 1000*n*mag (y*k) ≤ 9374*d := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < n by omega)
    grind only
  have e₂ : 1000*mag (y*k) ≤ 18748 := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < n by omega)
    grind only
  grind only

theorem choose_minor (h : CS p) (hn : 30000 ≤ tr p)
    {d e i j k : Int} (hd : 0 < d) (cap : d ≤ 2*tr p) (he : 100*e ≤ 218*tr p)
    (vl : value (tp p) L = d*d) (vw : value p w = e)
    (hb : Balanced p L w)
    (hi : I (dot L w) (dot L (mv (q p) w)) (dot L (mv (r p) w)) = i*d)
    (hj : J (dot L w) (dot L (mv p w)) (dot L (mv (r p) w)) = j*d)
    (hk : K (dot L w) (dot L (mv p w)) (dot L (mv (q p) w)) = k*d) :
    ∃ l, (l = i ∨ l = -j ∨ l = k) ∧ mag (dot L w*l) ≤ 18 ∧
      3000*mag (dot L w*l) ≤ d := by
  have e₀ := Bounds.product hb
  rw [gram_value L w h hn,vl,vw,hi,hj,hk] at e₀
  rcases e₀ with g|g|g
  · exact ⟨i,.inl rfl,select hn hd cap he g⟩
  · refine ⟨-j,.inr (.inl rfl),?_⟩
    rw [Int.mul_neg,show mag (-(dot L w*j)) = mag (dot L w*j) by unfold mag; omega]
    exact select hn hd cap he g
  · exact ⟨k,.inr (.inr rfl),select hn hd cap he g⟩

#print axioms choose_minor

end Gompf.Gram
