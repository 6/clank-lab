import Project
namespace Gompf.Gram
namespace Finite

variable {a b j y k n : Int} {p : M} {s : Flag}

def narrow (a b t : Int) :=
  a*b = t ∧ t ≠ 0 ∧ (a*a ≤ mag t ∨ b*b ≤ mag t)

theorem narrow_of (h : a*b = k*j+y) (m : mag y < j) (z : k ≠ 0) :
    narrow a b (k*j+y) := by
  have w := Int.mul_le_mul_of_nonneg_right (mag_ne z) (mag_ge j)
  rw [Int.one_mul,←mag_mul] at w
  refine ⟨h,by unfold mag at *; omega,?_⟩
  rw [←h,mag_mul,mag_square a,mag_square b]
  rcases Int.le_total (mag a) (mag b) with e|e
  · exact .inl (Int.mul_le_mul_of_nonneg_left e (mag_ge a))
  · exact .inr (Int.mul_le_mul_of_nonneg_right e (mag_ge b))

def broken (n j y P Q R : Int) :=
  P+Q+R = (n-1)*y →
  ¬3*j*j ∣ I y Q R * J y P R + I y Q R * K y P Q + J y P R * K y P Q

def Factors (s : Flag) (n b : Int) :=
  b*b < s.d ∧
  ∀ y k, 1 ≤ mag y → mag y ≤ b → 1 ≤ mag k → mag (y*k) ≤ b →
    (∀ Q R, s.d ∣ s.r*Q-y → s.d ∣ (1-s.r)*R-y →
      narrow (Q-y) (R-y) (k*s.d+y*y) →
      b = 1 ∧ broken n s.d y ((n-1)*y-Q-R) Q R) ∧
    (∀ P R, s.d ∣ P-s.r*y → s.d ∣ (1-s.r)*R-y →
      narrow (P-y) R (k*s.d+ -(y*y)) →
      b = 1 ∧ broken n s.d y P ((n-1)*y-P-R) R) ∧
    (∀ P Q, s.d ∣ P-s.r*y → s.d ∣ s.r*Q-y →
      narrow P Q (k*s.d+y*y) →
      b = 1 ∧ broken n s.d y P Q ((n-1)*y-P-Q))

theorem Factors.reduce {P Q R : Int} (h : Factors s n b)
    (d : Data s y P Q R k) (u : 1 ≤ mag (y*k)) (v : mag (y*k) ≤ b) :
    b = 1 ∧ broken n s.d y P Q R := by
  have nz : k ≠ 0 := by intro e; rw [e,Int.mul_zero] at u; unfold mag at u; omega
  have ny : y ≠ 0 := by intro e; rw [e,Int.zero_mul] at u; unfold mag at u; omega
  have m := Int.mul_le_mul_of_nonneg_left (mag_ne nz) (mag_ge y)
  rw [Int.mul_one,←mag_mul] at m
  have l : mag y ≤ b := by omega
  have w := h.2 y k (mag_ne ny) l (mag_ne nz) v
  have e : mag (y*y) < s.d := by
    rw [mag_pos (sq_nn _),mag_square]
    exact Int.lt_of_le_of_lt (Int.mul_le_mul l l (mag_ge _) (by omega)) h.1
  obtain ⟨p,q,r,t|t|t⟩ := d
  · unfold I at t
    obtain ⟨i,j⟩ := w.1 Q R q r (narrow_of (by omega) e nz)
    exact ⟨i,fun eq => by rw [show P = (n-1)*y-Q-R by omega]; apply j; omega⟩
  · unfold J at t
    have z : mag (-(y*y)) < s.d := by unfold mag at e ⊢; omega
    obtain ⟨i,j⟩ := w.2.1 P R p r (narrow_of (by omega) z nz)
    exact ⟨i,fun eq => by rw [show Q = (n-1)*y-P-R by omega]; apply j; omega⟩
  · unfold K at t
    obtain ⟨i,j⟩ := w.2.2 P Q p q (narrow_of (by omega) e nz)
    exact ⟨i,fun eq => by rw [show R = (n-1)*y-P-Q by omega]; apply j; omega⟩

theorem Factors.one (h : Factors s n 4) : ¬Mark s := by
  rintro ⟨_,_,_,_,_,d,u,v⟩
  have := (h.reduce d u v).1
  omega

theorem Factors.three (h : Factors s (tr p) 1) : ¬ReverseThree p s := by
  rintro ⟨y,P,Q,R,k,t,d,e,i,j⟩
  exact (h.reduce d (by omega) (by omega)).2 i ⟨y*t, by grind only⟩

end Finite
namespace Finite

variable {p : M} {s : Flag} {g j : Int} {v F G : V} {out : Flag → Prop}

theorem normal_unique (a : 0 < j) (b : 0 < g) (c : sc j G = sc g F)
    (d : primitive G) (e : primitive F) : j = g ∧ G = F := by
  obtain ⟨u,hu⟩ := d
  obtain ⟨w,hw⟩ := e
  have l := congrArg (fun x => dot x u) c
  have r := congrArg (fun x => dot x w) c
  rw [dotScale,dotScale,hu,Int.mul_one] at l
  rw [dotScale,dotScale,hw,Int.mul_one] at r
  have x := Int.le_of_dvd a (show g ∣ j from ⟨_,l⟩)
  have y := Int.le_of_dvd b (show j ∣ g from ⟨_,r.symm⟩)
  have z : j = g := by omega
  rw [z] at c ⊢
  refine ⟨rfl,dotExt fun w => ?_⟩
  have h := congrArg (fun x => dot x w) c
  rw [dotScale,dotScale] at h
  exact Int.eq_of_mul_eq_mul_left (by omega) h

def gates (p : M) (out : Flag → Prop) (s : Flag) (g : Int) :=
  (g = 1 → s.d ≤ 30000+tr p-5 → out s) ∧
  (100*(g*g*s.d) ≤ cutoff (tr p)*tr p →
    Factors s (tr p) (if g = 1 then 4 else 1))

def audit (p : M) (out : Flag → Prop) (v : V) :=
  0 < value p v → value p v ≤ rightCap (tr p) →
    ∃ m F w, 0 < m ∧ normal p v = sc m F ∧ dot F w = 1 ∧
      (m = 1 ∨ m = 3 → ∀ j, 0 < j → value p v = m*m*j →
        gates p out ⟨(dot F (mv p w)-1)%j+1,j⟩ m)

theorem audit.tests (h : audit p out v) (z : IndexAt p s g v) (g0 : g = 1 ∨ g = 3)
    (hi : g*g*s.d ≤ rightCap (tr p)) : Tests p out s g := by
  obtain ⟨a,b,F,_,pf,e,l,r⟩ := z
  have pos : 0 < g := by omega
  have pd : 0 < s.d := by omega
  have pv := Int.mul_pos (Int.mul_pos pos pos) pd
  obtain ⟨m,G,w,i,u,z,t⟩ := h (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ := normal_unique i pos (G := G) (F := F) (u.symm.trans e) ⟨w,z⟩ pf
  have eq : (dot G (mv p w)-1)%s.d+1 = s.r := by
    obtain ⟨x,hx⟩ := r w
    rw [z,Int.mul_one] at hx
    rw [show dot G (mv p w)-1 = s.r-1+s.d*x by omega,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have k := t g0 _ pd l
  rw [eq] at k
  refine ⟨k.1,fun cap => ?_⟩
  have f := k.2 cap
  constructor
  · intro u
    simp only [u,↓reduceIte] at f
    exact f.one
  · intro u
    simp only [u,Int.reduceEq,↓reduceIte] at f
    exact f.three

end Finite
namespace Finite

variable {f : Flag} {n : Int} {out : Flag → Prop}

def scanCell (f : Flag) (n : Int) (out : Flag → Prop) :=
  ∃ l r : Edges,
    overshoot n (3*(n-1)*(n-1)*(f.d*leftCap n)) l ∧
    overshoot n (3*(n-1)*(n-1)*(f.d*f.d*rightCap n)) r ∧
    (∀ y P Q R, grid l y P Q R → LeftMoments f n y P Q R →
      let w := leftVec f n y P Q
      w ≠ ⟨0,0,0⟩ → leftCap n < value (tp (canonical f n)) w) ∧
    (∀ y P Q R, grid r y P Q R → RightMoments f n y P Q R →
      audit (canonical f n) out (rightVec f n y P Q))

theorem scanCell.inspect (a : scanCell f n out) : inspect f n out := by
  obtain ⟨l,r,hl,hr,cl,cr⟩ := a
  refine ⟨l,r,hl,hr,cl,?_⟩
  intro y P Q R z m w s g g0 lim v
  exact (cr _ _ _ _ z m).tests v g0 (by rw [traceC]; exact lim)

structure Checked (out : Flag → Prop) : Prop where
  start : out ⟨104,141⟩
  scan : ∀ f t, out f → 1 ≤ f.r → f.r ≤ f.d →
    f.d ∣ 1+(f.r-1)*(t-f.r-1)*f.r → 5-30000 ≤ t → t ≤ 30000 →
    70 ≤ max t (5-t) ∧
    (if 5-t ≤ t then scanCell f t out else
      ∃ s, Partner f s ∧ CS (canonical s (5-t)) ∧ scanCell s (5-t) (flipped out))

theorem Checked.book (h : Checked out) : Book out := by
  refine ⟨h.start,?_⟩
  intro f t o a b c d e
  obtain ⟨lo,m⟩ := h.scan f t o a b c d e
  refine ⟨lo,?_⟩
  split at m <;> rename_i k <;> simp only [k,↓reduceIte]
  · exact m.inspect
  · obtain ⟨s,z,cs,u⟩ := m
    exact ⟨s,z,cs,u.inspect⟩

theorem main_of_checked (cert : Checked out) : Claim := main_of_book cert.book
#print axioms main_of_checked

end Finite
end Gompf.Gram
