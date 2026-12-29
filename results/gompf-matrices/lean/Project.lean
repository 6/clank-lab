import Atlas
namespace Gompf.Gram
namespace Finite

/-- Arithmetic conditions used by the moment loops. -/
def RightMoments (f : Flag) (n y P Q R : Int) :=
  P+Q+R = (n-1)*y ∧ f.d ∣ P-f.r*y ∧ f.d ∣ f.r*Q-y ∧ f.d ∣ (1-f.r)*R-y

def LeftMoments (f : Flag) (n y P Q R : Int) :=
  P+Q+R = (n-1)*y ∧ f.d ∣ Q+f.r*P-f.r*(n-f.r)*y

def rightVec (f : Flag) (n y P Q : Int) : V :=
  ⟨(Q+(f.r-1)*(n-f.r-1)*y)/f.d,y,(P-f.r*y)/f.d⟩

def leftVec (f : Flag) (n y P Q : Int) : V :=
  ⟨y,(Q+f.r*P-f.r*(n-f.r)*y)/f.d,P⟩

variable {f : Flag} {n y P Q R m : Int} {w : V}

theorem projectRight (h : CS (canonical f n)) (d : 0 < f.d)
    (z : InBox (canonical f n) e₂ m w) :
    ∃ y P Q R, RightMoments f n y P Q R ∧
      box n (3*(n-1)*(n-1)*m) y P Q R ∧ w = rightVec f n y P Q := by
  let p := canonical f n
  have eig : Eig p e₂ f.d f.r := at_second _ _ _ _ _
  have s := sum e₂ w p
  have t : tr p = n := traceC ..
  unfold InBox at z
  rw [traceC] at z
  rw [t] at s
  refine ⟨_,_,_,_,⟨s,eig w,eig_q h eig w,eig_r h eig w⟩,z,?_⟩
  have x : dot e₂ (mv (q p) w)+(f.r-1)*(n-f.r-1)*dot e₂ w = w.x*f.d := by
    simp only [p,canonical,q,adj,tp,S,cross,dot,e₂,mv]; grind only
  have u : dot e₂ (mv p w)-f.r*dot e₂ w = w.z*f.d := by
    simp only [p,canonical,S,dot,e₂,mv]; grind only
  unfold rightVec
  rw [x,u,Int.mul_ediv_cancel _ (by omega),Int.mul_ediv_cancel _ (by omega)]
  simp [dot,e₂]

theorem projectLeft (d : 0 < f.d) (z : InBox (tp (canonical f n)) e₁ m w) :
    ∃ y P Q R, LeftMoments f n y P Q R ∧
      box n (3*(n-1)*(n-1)*m) y P Q R ∧ w = leftVec f n y P Q := by
  let p := tp (canonical f n)
  have s := sum e₁ w p
  have t : tr p = n := traceC ..
  unfold InBox at z
  rw [tr_tp,traceC] at z
  rw [t] at s
  have eq : dot e₁ (mv (q p) w)+f.r*dot e₁ (mv p w)-f.r*(n-f.r)*dot e₁ w = w.y*f.d := by
    simp only [p,canonical,q,adj,tp,S,cross,dot,e₁,mv]; grind only
  refine ⟨_,_,_,_,⟨s,by rw [eq]; exact Int.dvd_mul_left ..⟩,z,?_⟩
  unfold leftVec
  rw [eq,Int.mul_ediv_cancel _ (by omega)]
  simp [dot,e₁,mv,p,tp,canonical,S]

end Finite
namespace Finite

/-- Upper endpoints supplied by a checker. Overshooting is allowed. -/
structure Edges where
  Y : Int
  W : Int
  B : Int
  a : Int → Int
  b : Int → Int

def grid (e : Edges) (y P Q R : Int) :=
  mag y ≤ e.Y ∧ biggest P Q R ≤ e.W ∧
  ((y = 0 ∧ mag P ≤ e.B ∧ mag Q ≤ e.B) ∨
   (y ≠ 0 ∧ orders (fun p q => mag p ≤ e.a y ∧ mag q ≤ e.b y) P Q R))

def overshoot (n D : Int) (e : Edges) :=
  factor n*D < cube ((n-6)*(n-1)*(e.Y+1)) ∧
  (n+7)*(n+7)*D < cube ((n-5)*(e.W+1)) ∧
  4*(n+7)*D < cube ((n-5)*(e.B+1)) ∧
  ∀ y, y ≠ 0 → mag y ≤ e.Y →
    let s := major n y
    let a := n*(e.a y+1)-5*e.W
    let b := n*(e.b y+1)-5*e.W
    (e.W ≤ e.a y ∨ (0 ≤ a ∧ 3*D < a*a*s)) ∧
    (e.W ≤ e.b y ∨ (0 ≤ b ∧ 9*(n+7)*D < b*s*s))

variable {n D y P Q R p q : Int} {e : Edges}

theorem cube_edge {x a z b : Int} (hn : 0 ≤ a) (hx : 0 ≤ x)
    (h : cube (a*x) ≤ z) (m : z < cube (a*(b+1))) : x ≤ b := by
  apply Classical.byContradiction
  intro bad
  have le := Int.mul_le_mul_of_nonneg_left (show b+1 ≤ x by omega) hn
  have nn : 0 ≤ a*(b+1) := by
    by_cases l : 0 ≤ b+1
    · exact Int.mul_nonneg hn l
    have s := Int.mul_nonpos_of_nonneg_of_nonpos hn (by omega : b+1 ≤ 0)
    have u := Int.mul_nonpos_of_nonneg_of_nonpos (sq_nn (a*(b+1))) s
    have v := Int.mul_nonneg (sq_nn (a*x)) (Int.mul_nonneg hn hx)
    unfold cube at *
    omega
  have := triple_le nn nn nn le le le
  unfold cube at *
  omega

theorem order_edge (hn : 70 ≤ n) (h : overshoot n D e)
    (ny : y ≠ 0) (yb : mag y ≤ e.Y) (mw : m ≤ e.W)
    (hp : mag p ≤ m) (hq : mag q ≤ m)
    (t : two n D m y p q) : mag p ≤ e.a y ∧ mag q ≤ e.b y := by
  have z := h.2.2.2 y ny yb
  have ss : 0 ≤ major n y :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (mag_ge _)
  have aux (x a : Int) (neg : ¬mag x ≤ a) : n*(a+1)-5*e.W ≤ side n m x := by
    have := Int.mul_le_mul_of_nonneg_left (show a+1 ≤ mag x by omega) (show 0 ≤ n by omega)
    unfold side
    omega
  unfold two at t
  dsimp only at z t
  constructor
  · apply Classical.byContradiction; intro bad
    rcases z.1 with l|⟨l,r⟩
    · omega
    have := triple_le l l ss (aux p _ bad) (aux p _ bad) (Int.le_refl _)
    omega
  · apply Classical.byContradiction; intro bad
    rcases z.2 with l|⟨l,r⟩
    · omega
    have := triple_le l ss ss (aux q _ bad) (Int.le_refl _) (Int.le_refl _)
    omega

end Finite
namespace Finite

variable {n D y P Q R : Int} {e : Edges}

theorem cover_grid (hn : 70 ≤ n) (h : overshoot n D e) (b : box n D y P Q R) :
    grid e y P Q R := by
  have yb := cube_edge (Int.mul_nonneg (show 0 ≤ n-6 by omega) (show 0 ≤ n-1 by omega))
    (mag_ge y) b.1 h.1
  have mw := cube_edge (by omega) (big_nn P Q R) b.2.1 h.2.1
  refine ⟨yb,mw,?_⟩
  by_cases z : y = 0
  · have l := cube_edge (by omega) (big_nn P Q R) (b.2.2.1 z) h.2.2.1
    left; unfold biggest at l; exact ⟨z,by omega,by omega⟩
  right
  have u {p q : Int} := order_edge (p := p) (q := q) hn h z yb mw
  have a : mag P ≤ biggest P Q R := by unfold biggest; omega
  have c : mag Q ≤ biggest P Q R := by unfold biggest; omega
  have d : mag R ≤ biggest P Q R := by unfold biggest; omega
  refine ⟨z,?_⟩
  rcases b.2.2.2 with (l|l)|(l|l)|(l|l)
  · exact .inl (.inl (u a c l))
  · exact .inl (.inr (u c a l))
  · exact .inr (.inl (.inl (u a d l)))
  · exact .inr (.inl (.inr (u d a l)))
  · exact .inr (.inr (.inl (u c d l)))
  · exact .inr (.inr (.inr (u d c l)))

end Finite
namespace Finite

variable {f : Flag} {n : Int} {out : Flag → Prop}

def inspect (f : Flag) (n : Int) (out : Flag → Prop) :=
  ∃ l r : Edges,
    overshoot n (3*(n-1)*(n-1)*(f.d*leftCap n)) l ∧
    overshoot n (3*(n-1)*(n-1)*(f.d*f.d*rightCap n)) r ∧
    (∀ y P Q R, grid l y P Q R → LeftMoments f n y P Q R →
      let w := leftVec f n y P Q
      w ≠ ⟨0,0,0⟩ → leftCap n < value (tp (canonical f n)) w) ∧
    (∀ y P Q R, grid r y P Q R → RightMoments f n y P Q R →
      let w := rightVec f n y P Q
      ∀ s g, g = 1 ∨ g = 3 → g*g*s.d ≤ rightCap n →
        IndexAt (canonical f n) s g w → Tests (canonical f n) out s g)

theorem cell_of_grid (h : CS (canonical f n)) (d : 0 < f.d) (hn : 70 ≤ n)
    (a : inspect f n out) : Cell f n out := by
  obtain ⟨l,r,hl,hr,cl,cr⟩ := a
  constructor
  · intro w nw bx
    obtain ⟨y,P,Q,R,i,j,rfl⟩ := projectLeft d bx
    exact cl _ _ _ _ (cover_grid hn hl j) i nw
  · intro w s g g0 lim bx v
    obtain ⟨y,P,Q,R,i,j,rfl⟩ := projectRight h d bx
    exact cr _ _ _ _ (cover_grid hn hr j) i s g g0 lim v

/-- check every allowed trace on each ray, directly from the canonical determinant -/
structure Book (out : Flag → Prop) : Prop where
  start : out ⟨104,141⟩
  scan : ∀ f t, out f → 1 ≤ f.r → f.r ≤ f.d →
    f.d ∣ 1+(f.r-1)*(t-f.r-1)*f.r → 5-30000 ≤ t → t ≤ 30000 →
    70 ≤ max t (5-t) ∧
    (if 5-t ≤ t then inspect f t out else
      ∃ s, Partner f s ∧ CS (canonical s (5-t)) ∧ inspect s (5-t) (flipped out))

theorem Book.atlas (a : Book out) : Atlas out := by
  refine ⟨a.start,?_⟩
  intro f t o u v h hi
  have eq := (normS.mp h).1
  have j : f.d ∣ 1+(f.r-1)*(t-f.r-1)*f.r := by
    refine ⟨(1+(f.r-1)*(t-f.r-1)*f.r)/f.d,?_⟩
    grind only
  obtain ⟨lo,k⟩ := a.scan f t o u v j (by omega) (by omega)
  refine ⟨lo,?_⟩
  split at k <;> rename_i e
  · simp only [e,↓reduceIte]
    exact cell_of_grid h (by omega) (by omega) k
  · simp only [e,↓reduceIte]
    obtain ⟨s,m,z,g⟩ := k
    exact ⟨s,m,cell_of_grid z (by rw [m.eq]; omega) (by omega) g⟩

theorem main_of_book (cert : Book out) : Claim := obstruction cert.atlas
#print axioms main_of_book

end Finite
end Gompf.Gram
