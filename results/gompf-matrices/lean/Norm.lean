import Factor
namespace Gompf.Gram

def lin (a b : Int) (p : M) := sub (scale a eye) (scale b p)
def cubic (n m e a b : Int) := a*a*a-n*a*a*b+m*a*b*b-e*b*b*b

theorem linDet (p : M) (a b : Int) :
    det (lin a b p) = cubic (tr p) (tr (q p)) (det p) a b := by
  simp only [lin,sub,scale,eye,sc,cubic,tr,q,adj,det,tp,cross,dot]
  grind only

theorem linDot (p : M) (a b : Int) (L w : V) :
    dot (mv (lin a b p) L) w = a*dot L w-b*dot (mv p L) w := by
  simp only [lin,sub,scale,eye,sc,dot,mv]; grind only

theorem linComm {p z : M} (e : mul p z = mul z p) (a b : Int) :
    mul p (lin a b z) = mul (lin a b z) p := by
  have s (a b c : M) : mul a (sub b c) = sub (mul a b) (mul a c) := by
    ext <;> simp only [sub,mul,tp,mv,dot] <;> grind only
  have t (a b c : M) : mul (sub b c) a = sub (mul b a) (mul c a) := by
    ext <;> simp only [sub,mul,tp,mv,dot] <;> grind only
  rw [lin,s,t,mulScale,mulScale,scaleMul,scaleMul,mulEye,eyeMul,e]

variable {p : M}

theorem trq (h : CS p) : tr (q p) = tr p-1 := by
  obtain ⟨i,j⟩ := h
  simp only [det,minusId,q,adj,dot,cross,tp,tr] at *
  grind only

theorem trr (h : CS p) : tr (r p) = tr p-2 := by
  have e := trq h
  simp only [tr,r,q,adj,minusId,tp,cross,scale,sc] at *
  grind only

theorem detq (h : CS p) : det (q p) = 1 := by
  have e := congrArg det (qp h)
  rwa [detMul,h.1,Int.mul_one,show det eye = 1 by decide] at e

theorem detr (h : CS p) : det (r p) = -1 := by
  have e := congrArg det (rd h)
  rw [detMul,diffDet,h.2,show det eye = 1 by decide] at e
  omega

theorem qq_eq (h : CS p) : q (q p) = p := by
  rw [←mulEye (q (q p)),←qp h,←mulAssoc]
  change mul (mul (adj (q p)) (q p)) p = _
  rw [adjMul,detq h,show scale 1 eye = eye by decide,eyeMul]

theorem qr_eq (h : CS p) : q (r p) = minusId p := by
  rw [←mulEye (q (r p)),←rd h,←mulAssoc]
  change mul (mul (adj (r p)) (r p)) _ = _
  rw [adjMul,detr h]
  ext <;> simp [mul,tp,eye,scale,diff,mv,dot,sc]

theorem trminus (p : M) : tr (minusId p) = tr p-3 := by
  simp only [minusId,tr]; omega

theorem valueMap (v : V) {z : M} (e : mul p z = mul z p) :
    value p (mv z v) = mag (det z)*value p v := by
  unfold value
  rw [intertwine e,intertwine e,crossDot,mag_mul]

theorem valueSc (p : M) (v : V) {d : Int} (hd : 0 < d) :
    value p (sc d v) = d*d*d*value p v := by
  unfold value
  have e (p : M) (w : V) : mv p (sc d w) = sc d (mv p w) := by
    ext <;> simp only [mv,dot,sc] <;> grind only
  have t (u v w : V) : dot (cross (sc d u) (sc d v)) (sc d w) =
      d*d*d*dot (cross u v) w := by
    simp only [sc,cross,dot]; grind only
  rw [e,e,t,mag_mul,mag_mul,mag_mul,mag_pos (Int.le_of_lt hd)]


theorem lin_not_zero {a b : Int} {L : V} (e : value p L ≠ 0)
    (b₀ : b ≠ 0) : mv (lin a b p) L ≠ ⟨0,0,0⟩ := by
  intro g
  have t (w : V) := linDot p a b L w
  have s := t (cross L (mv p (mv p L)))
  rw [g] at s
  have h (X Y Z : V) (a b : Int) :
      dot ⟨0,0,0⟩ (cross X Z) = a*dot X (cross X Z)-b*dot Y (cross X Z) →
      b*dot (cross X Y) Z = 0 := by
    simp only [dot,cross]; intro; grind only
  have w := Int.eq_of_mul_eq_mul_left b₀ ((h _ _ _ _ _ s).trans (Int.mul_zero b).symm)
  apply e
  unfold value
  rw [w]; decide

theorem lin_action (p : M) (a b : Int) (L : V) :
    mv (lin a b p) L =
      ⟨a*L.x-b*(mv p L).x,a*L.y-b*(mv p L).y,a*L.z-b*(mv p L).z⟩ := by
  ext <;> simp only [lin,sub,scale,sc,eye,mv,dot] <;> grind only

theorem lin_none {p z : M} {L : V} {a b : Int} (h : CS p)
    (e : value p L ≠ 0) (b₀ : b ≠ 0) (hz : z = p ∨ z = q p ∨ z = r p) :
    mv (lin a b z) L ≠ ⟨0,0,0⟩ := by
  rcases hz with rfl|rfl|rfl
  · exact lin_not_zero e b₀
  · intro g
    have t : mv p (mv (lin a b (q p)) L) = mv (lin b a p) (sc (-1) L) := by
      have s : mv p (mv (q p) L) = L := by rw [←mvMul,pq h,eyeV]
      rw [lin_action,lin_action]
      generalize mv (q p) L = v at *
      ext <;> simp only [mv,dot,sc] at * <;> grind only
    have s := congrArg (mv p) g
    rw [t,show mv p ⟨0,0,0⟩ = ⟨0,0,0⟩ by ext <;> simp [mv,dot]] at s
    have g₁ : mv (lin b a p) L = ⟨0,0,0⟩ := by
      ext <;> simp only [mv,sc,dot] at * <;> grind only
    by_cases a₀ : a = 0
    · rw [lin_action,a₀] at g₁
      have eq : L = ⟨0,0,0⟩ := by ext <;> apply Int.eq_of_mul_eq_mul_left b₀ <;> grind only
      rw [eq] at e
      simp [value,mv,dot,cross,mag] at e
    exact lin_not_zero e a₀ g₁
  · intro g
    have w : mv (diff p) (mv (r p) L) = L := by
      rw [←mvMul,diff,scaleMul,minusEq (cr h).2,←mulScale,←diff,rd h,eyeV]
    have t : mv (diff p) (mv (lin a b (r p)) L) = mv (lin (a-b) a p) L := by
      rw [lin_action,lin_action]
      generalize mv (r p) L = v at *
      ext <;> simp only [diff,minusId,scale,sc,mv,dot] at * <;> grind only
    rw [g,show mv (diff p) ⟨0,0,0⟩ = ⟨0,0,0⟩ by ext <;> simp [mv,dot]] at t
    by_cases a₀ : a = 0
    · rw [lin_action,a₀] at t
      have eq : L = ⟨0,0,0⟩ := by ext <;> apply Int.eq_of_mul_eq_mul_left b₀ <;> grind only
      rw [eq] at e
      simp [value,mv,dot,cross,mag] at e
    exact lin_not_zero e a₀ t.symm


def Eig (p : M) (L : V) (d c : Int) :=
  ∀ w, d ∣ dot L (mv p w) - c*dot L w

theorem diff_inv (h : CS p) (w : V) : mv (diff p) (mv (r p) w) = w := by
  rw [←mvMul,diff,scaleMul,minusEq (cr h).2,←mulScale,←diff,rd h,eyeV]

variable {L : V} {d c : Int}

theorem eig_q (h : CS p) (e : Eig p L d c) (w : V) :
    d ∣ c*dot L (mv (q p) w) - dot L w := by
  have t := e (mv (q p) w)
  rw [←mvMul,pq h,eyeV] at t
  exact Int.dvd_neg.mp (by rw [Int.neg_sub]; exact t)

theorem eig_r (h : CS p) (e : Eig p L d c) (w : V) :
    d ∣ (1-c)*dot L (mv (r p) w) - dot L w := by
  have t := e (mv (r p) w)
  rw [pr L w h] at t
  rw [show (1-c)*dot L (mv (r p) w) - dot L w =
    dot L (mv (r p) w) - dot L w - c*dot L (mv (r p) w) by grind only]
  exact t

theorem divisible {z : M} (h : CS p) (e : Eig p L d c)
    (hz : z = p ∨ z = q p ∨ z = r p) (w t : V) :
    d ∣ dot L (mv z w)*dot L t - dot L w*dot L (mv z t) := by
  rcases hz with rfl|rfl|rfl
  · obtain ⟨a,ha⟩ := e w
    obtain ⟨b,hb⟩ := e t
    exact ⟨a*dot L t-b*dot L w,by grind only⟩
  · obtain ⟨a,ha⟩ := eig_q h e w
    obtain ⟨b,hb⟩ := eig_q h e t
    exact ⟨a*dot L (mv (q p) t)-b*dot L (mv (q p) w),by grind only⟩
  · obtain ⟨a,ha⟩ := eig_r h e w
    obtain ⟨b,hb⟩ := eig_r h e t
    exact ⟨a*dot L (mv (r p) t)-b*dot L (mv (r p) w),by grind only⟩

theorem divRow {z : M} (h : CS p) (e : Eig p L d c)
    (hz : z = p ∨ z = q p ∨ z = r p) (w : V) :
    ∃ l, mv (lin (dot L (mv z w)) (dot L w) (tp z)) L = sc d l := by
  have m (t : V) : d ∣ dot (mv (lin (dot L (mv z w)) (dot L w) (tp z)) L) t := by
    rw [linDot,dotFlip]
    exact divisible h e hz w t
  obtain ⟨a,ha⟩ := m ⟨1,0,0⟩
  obtain ⟨b,hb⟩ := m ⟨0,1,0⟩
  obtain ⟨c,hc⟩ := m ⟨0,0,1⟩
  refine ⟨⟨a,b,c⟩,?_⟩
  ext
  · simpa [sc,dot] using ha
  · simpa [sc,dot] using hb
  · simpa [sc,dot] using hc


def Floor (p : M) (B : Int) :=
  ∀ v : V, v ≠ ⟨0,0,0⟩ → B ≤ 100*value (tp p) v

theorem norm_bound {z : M} {B : Int} (h : CS p) (e : Eig p L d c)
    (hd : 0 < d) (vl : value (tp p) L = d*d) (dual : Floor p B)
    (hz : z = p ∨ z = q p ∨ z = r p) (w : V) (hy : dot L w ≠ 0) :
    d*B ≤ 100*mag (cubic (tr z) (tr (q z)) (det z) (dot L (mv z w)) (dot L w)) := by
  have cs := cs_tp h
  have u : tp z = tp p ∨ tp z = q (tp p) ∨ tp z = r (tp p) := by
    rw [q_tp,r_tp]
    rcases hz with rfl|rfl|rfl <;> simp
  have m : mul (tp p) (tp z) = mul (tp z) (tp p) := by
    rcases u with g|g|g
    · rw [g]
    · rw [g]; exact (cq cs).2
    · rw [g]; exact (cr cs).2
  obtain ⟨l,el⟩ := divRow h e hz w
  have nn := Int.mul_pos hd hd
  have nz := lin_none (a:=dot L (mv z w)) cs (by rw [vl]; omega) hy u
  rw [el] at nz
  have lb := dual l (by rintro rfl; simp [sc] at nz)
  have t := valueMap L (linComm m (dot L (mv z w)) (dot L w))
  rw [el,valueSc _ _ hd,linDet,tr_tp,q_tp,tr_tp,det_tp,vl] at t
  have eq : d*value (tp p) l =
      mag (cubic (tr z) (tr (q z)) (det z) (dot L (mv z w)) (dot L w)) := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt nn)
    grind only
  rw [←eq]
  have g := Int.mul_le_mul_of_nonneg_left lb (Int.le_of_lt hd)
  grind only

def Norms (n d B y P Q R : Int) :=
    d*B ≤ 100*mag (cubic n (n-1) 1 P y) ∧
    d*B ≤ 100*mag (cubic (n-1) n 1 Q y) ∧
    d*B ≤ 100*mag (cubic (n-2) (n-3) (-1) R y)

theorem norms {B : Int} (h : CS p) (e : Eig p L d c)
    (hd : 0 < d) (vl : value (tp p) L = d*d) (dual : Floor p B)
    (w : V) (hy : dot L w ≠ 0) :
    Norms (tr p) d B (dot L w) (dot L (mv p w)) (dot L (mv (q p) w))
      (dot L (mv (r p) w)) := by
  have t := norm_bound h e hd vl dual (.inl rfl) w hy
  have u := norm_bound h e hd vl dual (.inr (.inl rfl)) w hy
  have v := norm_bound h e hd vl dual (.inr (.inr rfl)) w hy
  rw [trq h,h.1] at t
  rw [trq h,qq_eq h,detq h] at u
  rw [trr h,qr_eq h,trminus,detr h] at v
  exact ⟨t,u,v⟩

#print axioms norms

end Gompf.Gram
