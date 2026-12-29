import Tiny
namespace Gompf.Gram

def reflect (p : M) := diff (r p)
variable {p : M} {f s : Flag} {g : Int}

theorem refl_tp (p : M) : reflect (tp p) = tp (reflect p) := by
  rw [reflect,r_tp]; rfl

theorem refl_tr (h : CS p) : tr (reflect p) = 5-tr p := by
  have s := trr h
  simp only [reflect,diff,scale,minusId,tr,sc] at *
  omega

theorem refl_N (h : CS p) : N (reflect p) = N p := by unfold N; rw [refl_tr h]; omega

theorem refl_mul (h : CS p) : mul (minusId p) (reflect p) = p := by
  have i : mul (minusId p) (r p) = scale (-1) eye := by
    rw [r,mulScale,mulAdj,h.2]; ext <;> simp [scale,sc]
  rw [mSub] at i
  have x : mul (minusId p) (diff (r p)) = sub (minusId p) (mul (minusId p) (r p)) := by
    ext <;> simp only [mul,sub,diff,tp,mv,dot,scale,sc,minusId] <;> grind only
  rw [reflect,x,mSub p (r p),i]
  ext <;> simp [sub,eye,scale,sc,minusId] <;> omega

theorem refl_cs (h : CS p) : CS (reflect p) := by
  have e := congrArg det (refl_mul h)
  rw [detMul,h.2,Int.one_mul,h.1] at e
  have j : minusId (reflect p) = scale (-1) (r p) := by
    ext <;> simp [reflect,diff,scale,minusId,sc] <;> omega
  refine ⟨e,?_⟩
  rw [j,show ∀ a, det (scale (-1) a) = -det a by
    intro a; simp only [det,scale,sc,dot,cross]; grind only,detr h]
  decide

theorem minus_action (p : M) (w : V) :
    mv (minusId p) w = ⟨(mv p w).x-w.x,(mv p w).y-w.y,(mv p w).z-w.z⟩ := by
  ext <;> simp only [mv,minusId,dot] <;> grind only

def dx (v w : V) : V := ⟨v.x-w.x,v.y-w.y,v.z-w.z⟩
theorem minus_x (p : M) (w : V) : mv (minusId p) w = dx (mv p w) w :=
  minus_action p w

theorem refl_value (h : CS p) (w : V) : value (reflect p) w = value p w := by
  have t (v : V) : mv (minusId p) (mv (reflect p) v) = mv p v := by
    rw [←mvMul,refl_mul h]
  have j (v : V) : mv (minusId p) (mv p v) = mv p (mv (minusId p) v) :=
    intertwine (minusEq (self h).2) v
  have m := crossDot (mul (minusId p) (minusId p)) w (mv (reflect p) w)
    (mv (reflect p) (mv (reflect p) w))
  simp only [detMul,h.2,Int.one_mul,mvMul,t] at m
  rw [j (mv (reflect p) w),t,minus_x _ (mv p w),minus_x _ (mv (minusId p) w),
    ←j,minus_x _ (mv p w),minus_x] at m
  unfold value
  rw [←m]
  rw [←show ∀ k, mag (-k) = mag k by intro k; unfold mag; omega]
  congr 1
  generalize mv p (mv p w) = b
  generalize mv p w = a
  simp only [dx,cross,dot]; grind only

theorem refl_dual (h : CS p) (d : Dual p) : Dual (reflect p) := by
  intro v hv
  rw [←refl_tp,refl_value (cs_tp h),refl_N h]
  exact d v hv

theorem refl_cross (h : CS p) (v : V) :
    cross v (mv (reflect p) v) = mv (tp (diff p)) (cross v (mv p v)) := by
  apply dotExt; intro w
  have a := crossDot (minusId p) v (mv (reflect p) v) w
  rw [←mvMul,refl_mul h,h.2,Int.one_mul,minus_x p v] at a
  rw [←a,dotFlip]
  have t : mv (diff p) w = sc (-1) (mv (minusId p) w) := by
    ext <;> simp [diff,sc,scale,mv,dot] <;> grind only
  rw [t,dot_sc]
  generalize mv (minusId p) w = b
  generalize mv p v = c
  simp only [dx,cross,dot]; grind only

structure Partner (f s : Flag) : Prop where
  eq : s.d = f.d
  low : 1 ≤ s.r
  high : s.r ≤ s.d
  inv : f.d ∣ (f.r-1)*(s.r-1)-1

theorem Partner.rev (m : Partner f s) (a : 1 ≤ f.r) (b : f.r ≤ f.d) :
    Partner s f := ⟨m.eq.symm,a,b,by rw [m.eq,Int.mul_comm]; exact m.inv⟩

theorem Partner.unique {t : Flag} (m : Partner f s) (l : Partner f t) : t = s := by
  obtain ⟨d₁,a,b,c,hc⟩ := m
  obtain ⟨d₂,i,j,k,hk⟩ := l
  have v : f.d ∣ t.r-s.r := ⟨(s.r-1)*k-(t.r-1)*c,by grind only⟩
  have e : t.r = s.r := by
    rcases Int.lt_trichotomy t.r s.r with u|u|u
    · have := Int.le_of_dvd (by omega : 0 < -(t.r-s.r)) (Int.dvd_neg.mpr v); omega
    · exact u
    · have := Int.le_of_dvd (by omega : 0 < t.r-s.r) v; omega
  cases t; cases s; simp_all

theorem partner (h : CS p) (i : Index p f g) : ∃ s, Partner f s := by
  obtain ⟨a,b,v,F,pv,⟨w,hw⟩,_,_,e⟩ := i
  have l := eig_r h (show Eig p F f.d f.r from e) w
  rw [hw] at l
  let x := -dot F (mv (r p) w)
  have pos : 0 < f.d := by omega
  refine ⟨⟨x % f.d+1,f.d⟩,rfl,?_,?_,?_⟩
  · exact Int.le_add_of_nonneg_left (Int.emod_nonneg _ (by omega))
  · have := Int.emod_lt_of_pos x pos; dsimp; omega
  · obtain ⟨u,hu⟩ := l
    have z := Int.emod_add_mul_ediv x f.d
    refine ⟨u-(f.r-1)*(x/f.d),?_⟩
    dsimp only
    unfold x at *
    grind only

theorem Partner.data {y P Q R k : Int} (m : Partner f s) (d : Data f y P Q R k) :
    Data s y (y-R) (y-Q) (y-P) k := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩,c⟩ := d
  obtain ⟨e,_,_,t,ht⟩ := m
  unfold Data
  rw [e]
  refine ⟨⟨(s.r-1)*l+t*R,by grind only⟩,⟨t*Q-(s.r-1)*j,by grind only⟩,
    ⟨(s.r-1)*i+t*y,by grind only⟩,?_⟩
  unfold I J K at *
  grind only

theorem Partner.mark (m : Partner f s) (d : Mark f) : Mark s := by
  obtain ⟨y,P,Q,R,k,u,v,w⟩ := d
  exact ⟨_,_,_,_,_,m.data u,v,w⟩

theorem Partner.reverse (h : CS p) (m : Partner f s) (d : ReverseThree p f) :
    ReverseThree (reflect p) s := by
  obtain ⟨y,P,Q,R,k,t,u,v,w,j⟩ := d
  refine ⟨_,_,_,_,_,t,m.data u,v,?_,?_⟩
  · rw [refl_tr h]; grind only
  · rw [m.eq]
    have a : I y (y-Q) (y-P) = K y P Q := by unfold I K; grind only
    have b : J y (y-R) (y-P) = J y P R := by unfold J; grind only
    have c : K y (y-R) (y-Q) = I y Q R := by unfold I K; grind only
    rw [a,b,c]; grind only

theorem Partner.index (h : CS p) (m : Partner f s) (i : Index p f g) :
    Index (reflect p) s g := by
  obtain ⟨a,b,v,F,pv,pf,e,l,w⟩ := i
  have u : UnitDet (tp (diff p)) := .inr (by rw [det_tp,diffDet,h.2])
  refine ⟨m.low,m.high,v,mv (tp (diff p)) F,pv,primitiveMul u pf,?_,?_,?_⟩
  · change cross v (mv p v) = sc g F at e
    rw [refl_cross h,e,sc_mv]; rfl
  · rw [refl_value h,l,m.eq]
  · intro x
    rw [m.eq,dotFlip,dotFlip,diff_apply F x]
    have q : dot F (mv (diff p) (mv (reflect p) x)) = -dot F (mv p x) := by
      rw [←mvMul,diff,scaleMul,refl_mul h]
      simp only [scale,mv,dot,sc]; grind only
    rw [q]
    obtain ⟨t,ht⟩ := m.inv
    obtain ⟨k,hk⟩ := w x
    exact ⟨(s.r-1)*k+t*dot F x,by grind only⟩

theorem Partner.small (h : CS p) (m : Partner f s) (i : Small p f g) :
    Small (reflect p) s g := by
  refine ⟨m.index h i.1,i.2.1,?_⟩
  unfold Limit
  rw [m.eq,refl_N h]
  exact i.2.2

theorem pair (a : Has p f) (hn : 30000 < N p) (d : Dual p)
    (c : f.d ≤ Gompf.h p) (no : ¬Mark f) (i : Small p s g) :
    g = 1 ∧ s = f := by
  by_cases t : 30000 < tr p
  · exact positive_pair a t d c no i
  obtain ⟨u,m⟩ := partner a.1 a.2
  obtain ⟨v,l⟩ := partner a.1 i.1
  have j := m.rev a.2.1 a.2.2.1
  have high : 30000 < tr (reflect p) := by rw [refl_tr a.1]; unfold N at hn; omega
  have cap : u.d ≤ Gompf.h (reflect p) := by rw [Gompf.h,refl_N a.1,m.eq]; exact c
  obtain ⟨g₁,rfl⟩ := positive_pair ⟨refl_cs a.1,m.index a.1 a.2⟩ high
    (refl_dual a.1 d) cap (fun k => no (j.mark k)) (l.small a.1 i)
  exact ⟨g₁,j.unique (l.rev i.1.1 i.1.2.1)⟩

#print axioms pair
end Gompf.Gram
