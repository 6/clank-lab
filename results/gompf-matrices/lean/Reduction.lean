import Std

/- Conditional reduction for Gompf, AGT 10 (2010), Conjecture 3.6.
   No Inputs instance is claimed. -/
namespace Gompf

structure V where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

structure M where
  a : V
  b : V
  c : V
  deriving DecidableEq

def dot (u v : V) := u.x*v.x + u.y*v.y + u.z*v.z
def cross (u v : V) : V :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩
def mv (A : M) (v : V) : V := ⟨dot A.a v, dot A.b v, dot A.c v⟩
def tr (A : M) := A.a.x + A.b.y + A.c.z
def tp (A : M) : M :=
  ⟨⟨A.a.x,A.b.x,A.c.x⟩, ⟨A.a.y,A.b.y,A.c.y⟩, ⟨A.a.z,A.b.z,A.c.z⟩⟩
def mul (A B : M) : M := ⟨mv (tp B) A.a, mv (tp B) A.b, mv (tp B) A.c⟩
def det (A : M) := dot A.a (cross A.b A.c)
def minusId (A : M) : M :=
  ⟨{A.a with x := A.a.x-1}, {A.b with y := A.b.y-1}, {A.c with z := A.c.z-1}⟩
def CS (A : M) := det A = 1 ∧ det (minusId A) = 1
def X : M := ⟨⟨0,-2659,-3605⟩,⟨0,104,141⟩,⟨1,0,-34⟩⟩
def A₀ : M := ⟨⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,1⟩⟩
def Δ : M := ⟨⟨1,-1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩⟩
def Sim (A B : M) := ∃ P, (det P = 1 ∨ det P = -1) ∧ mul A P = mul P B
def Twist (A B : M) :=
  A.a.x = 0 ∧ A.b.x = 0 ∧ A.c.x = 1 ∧ (B = mul Δ A ∨ B = mul A Δ)
def Step (A B : M) :=
  CS A ∧ CS B ∧ (Sim A B ∨ Sim B A ∨ Twist A B ∨ Twist B A)
inductive Path : M → M → Prop
  | refl (A) : Path A A
  | next {A B C} : Path A B → Step B C → Path A C

def Claim := CS X ∧ CS A₀ ∧ ¬Path X A₀

def N (A : M) := max (tr A) (5 - tr A)
def h (A : M) := 2 * N A - 5
def mag (a : Int) := max a (-a)
def value (A : M) (v : V) := mag (dot (cross v (mv A v)) (mv A (mv A v)))
def primitive (v : V) := ∃ w, dot v w = 1

structure Flag where
  r : Int
  d : Int

/-- g is the index of the pair in its saturation. -/
def Index (A : M) (f : Flag) (g : Int) :=
  1 ≤ f.r ∧ f.r ≤ f.d ∧ ∃ v F : V,
    primitive v ∧ primitive F ∧
    cross v (mv A v) = ⟨g*F.x,g*F.y,g*F.z⟩ ∧ value A v = g*g*f.d ∧
    ∀ w, f.d ∣ dot F (mv A w) - f.r * dot F w
def Has (A : M) (f : Flag) := CS A ∧ Index A f 1
def Ray (A B : M) (f : Flag) :=
  Has A f ∧ Has B f ∧ f.d ∣ tr B - tr A

def I (y Q R : Int) := (Q-y)*(R-y)-y*y
def J (y P R : Int) := (P-y)*R+y*y
def K (y P Q : Int) := P*Q-y*y
def Data (f : Flag) (y P Q R k : Int) :=
  f.d ∣ P-f.r*y ∧ f.d ∣ f.r*Q-y ∧ f.d ∣ (1-f.r)*R-y ∧
  (I y Q R = k*f.d ∨ J y P R = k*f.d ∨ K y P Q = k*f.d)
def Mark (f : Flag) := ∃ y P Q R k,
  Data f y P Q R k ∧ 1 ≤ mag (y*k) ∧ mag (y*k) ≤ 4
def ReverseThree (A : M) (f : Flag) := ∃ y P Q R k t,
  Data f y P Q R k ∧ mag (y*k) = 1 ∧ P+Q+R = (tr A-1)*y ∧
  I y Q R * J y P R + I y Q R * K y P Q + J y P R * K y P Q =
    y*f.d*f.d*(3*t)
def Limit (A : M) : Int :=
  if N A < 200 then 900 else if N A < 1000 then 500 else
  if N A < 10000 then 300 else if N A ≤ 30000 then 230 else 218
def Small (A : M) (f : Flag) (g : Int) :=
  Index A f g ∧ (g = 1 ∨ g = 3) ∧ 100 * (g*g*f.d) ≤ Limit A * N A
def Dual (A : M) :=
  ∀ v : V, v ≠ ⟨0,0,0⟩ →
    if N A ≤ 30000 then 41*(N A+165) < 100*value (tp A) v
    else 12000 ≤ value (tp A) v

inductive Core : M → Prop
  | root : Core X
  | sim {A B} : Core A → Sim A B → Core B
  | move {A B f} : Core A → Ray A B f → N B ≤ 30000 → Core B

/-- Version 1. The finite exclusions are split from the uniform estimates. -/
structure Inputs : Prop where
  same : ∀ {A B f}, Ray A B f → tr A = tr B → Sim A B
  simRev : ∀ {A B}, Sim A B → Sim B A
  simRay : ∀ {A B C f}, Ray A B f → Sim B C → Ray A C f ∧ N B = N C
  twistRay : ∀ {A B}, CS A → CS B → Twist A B → ∃ f, Ray A B f
  center : ∀ {A f}, Has A f → ∃ C, Ray A C f ∧ N C ≤ N A ∧ h C ≤ f.d
  coreSize : ∀ {A}, Core A → 70 ≤ N A ∧ N A ≤ 30000
  coreDual : ∀ {A}, Core A → Dual A
  coreOne : ∀ {A r}, Core A → Small A r 1 → ¬Mark r
  coreThree : ∀ {A r}, Core A → Small A r 3 → ¬ReverseThree A r
  liftDual : ∀ {A B f}, Ray A B f → 70 ≤ N A → h A ≤ f.d →
    N A < N B → 30000 < N B → Dual A → Dual B
  largeMark : ∀ {A f}, Has A f → 70 ≤ N A → Dual A → h A ≤ f.d → Mark f →
    ∃ r, (Small A r 1 ∧ Mark r) ∨ (Small A r 3 ∧ ReverseThree A r)
  pair : ∀ {A f r g}, Has A f → 30000 < N A → Dual A → f.d ≤ h A →
    ¬Mark f → Small A r g → g = 1 ∧ r = f

theorem back {A B f} (r : Ray A B f) : Ray B A f :=
  ⟨r.2.1, r.1, by rw [show tr A - tr B = -(tr B - tr A) by omega]; exact Int.dvd_neg.mpr r.2.2⟩

theorem join {A B C f} (r : Ray A B f) (s : Ray B C f) : Ray A C f :=
  ⟨r.1, s.2.1, by
    have a := Int.dvd_add s.2.2 r.2.2
    rwa [show tr C - tr B + (tr B - tr A) = tr C - tr A by omega] at a⟩

theorem incident {A B f} (r : Ray A B f) (dis : tr A ≠ tr B) :
    f.d ≤ max (h A) (h B) := by
  have hp := r.1.2.1
  have hq := r.1.2.2.1
  rcases Int.lt_or_gt_of_ne dis with e | e
  · have d := Int.le_of_dvd (by omega : 0 < tr B - tr A) r.2.2
    unfold h N
    omega
  · have d := Int.le_of_dvd (by omega : 0 < tr A - tr B) (back r).2.2
    unfold h N
    omega

theorem smallOne {A f} (hf : Has A f) (hd : f.d ≤ h A) (hn : 70 ≤ N A) :
    Small A f 1 := by
  refine ⟨hf.2, Or.inl rfl, ?_⟩
  unfold h at hd
  unfold Limit
  repeat' first | split | omega

/-- An edge out of a high center must have strictly larger step than its height. -/
inductive Safe : M → Prop
  | low {A} : Core A → Safe A
  | up {C A f} : Safe C → Ray C A f → h C ≤ f.d →
      (30000 < N C → h C < f.d) → N C < N A → 30000 < N A → Safe A

def Good (A : M) := 70 ≤ N A ∧ Dual A ∧ ∀ f, Has A f → ¬Mark f

theorem good (i : Inputs) {A} (s : Safe A) : Good A := by
  induction s with
  | @low A a =>
    have na := (i.coreSize a).1
    have da := i.coreDual a
    refine ⟨na,da,?_⟩
    intro f hf m
    by_cases hd : f.d ≤ h A
    · exact i.coreOne a (smallOne hf hd na) m
    obtain ⟨r, ⟨u,v⟩ | ⟨u,v⟩⟩ := i.largeMark hf na da (by omega) m
    · exact i.coreOne a u v
    · exact i.coreThree a u v
  | @up C A f _ r hd _ lt hi ih =>
    have da := i.liftDual r ih.1 hd lt hi ih.2.1
    have nm := ih.2.2 f r.1
    have d := incident r (by intro e; apply (Int.ne_of_lt lt); simp [N,e])
    have unique := fun {q g} => i.pair (r.2.1) hi da
      (by unfold h at *; omega) nm (r := q) (g := g)
    have na : 70 ≤ N A := by omega
    refine ⟨na,da,?_⟩
    intro t ht m
    by_cases dt : t.d ≤ h A
    · exact nm ((unique (smallOne ht dt na)).2 ▸ m)
    obtain ⟨q, ⟨u,v⟩ | ⟨u,v⟩⟩ := i.largeMark ht na da (by omega) m
    · exact nm ((unique u).2 ▸ v)
    · have bad := (unique u).1
      omega

theorem safeSim (i : Inputs) {A B} (a : Safe A) (e : Sim A B) : Safe B := by
  cases a with
  | low c => exact .low (.sim c e)
  | up c r d strict lt hi =>
    obtain ⟨t,eq⟩ := i.simRay r e
    exact .up c t d strict (by omega) (by omega)

theorem fromCenter (i : Inputs) {C B f} (c : Safe C) (r : Ray C B f)
    (d : h C ≤ f.d) (strict : 30000 < N C → h C < f.d) : Safe B := by
  by_cases eq : tr C = tr B
  · exact safeSim i c (i.same r eq)
  have inc := incident r eq
  by_cases hi : 30000 < N C
  · have ds := strict hi
    have lt : N C < N B := by unfold h at *; omega
    exact .up c r d strict lt (by omega)
  by_cases hb : 30000 < N B
  · exact .up c r d strict (by omega) hb
  cases c with
  | low a => exact .low (.move a r (by omega))
  | up => contradiction

theorem safeRay (i : Inputs) {A B t} (a : Safe A) (s : Ray A B t) : Safe B := by
  by_cases eq : tr A = tr B
  · exact safeSim i a (i.same s eq)
  cases a with
  | low c =>
    obtain ⟨C,u,le,d⟩ := i.center s.1
    have hi := (i.coreSize c).2
    exact fromCenter i (.low (.move c u (by omega))) (join (back u) s) d (by omega)
  | @up C _ f c r hd strict lt hi =>
    have a := Safe.up c r hd strict lt hi
    by_cases same : t = f
    · subst t
      exact fromCenter i c (join r s) hd strict
    have ds : h A < t.d := by
      have d := incident r (by intro e; apply (Int.ne_of_lt lt); simp [N,e])
      have dn := (good i c).2.2 f r.1
      apply Int.lt_of_not_ge
      intro le
      exact same (i.pair r.2.1 hi (good i a).2.1 (by unfold h at *; omega) dn
        (smallOne s.1 le (by omega))).2
    exact fromCenter i a s (by omega) (fun _ => ds)

theorem endpoint (i : Inputs) {C} (path : Path X C) : 70 ≤ N C := by
  have closed : ∀ {B}, Path X B → Safe B := by
    intro B p
    induction p with
    | refl => exact .low .root
    | next _ step ih =>
      obtain ⟨a,b,ab|ba|ab|ba⟩ := step
      · exact safeSim i ih ab
      · exact safeSim i ih (i.simRev ba)
      · obtain ⟨_,r⟩ := i.twistRay a b ab
        exact safeRay i ih r
      · obtain ⟨_,r⟩ := i.twistRay b a ba
        exact safeRay i ih (back r)
  exact (good i (closed path)).1

theorem main_of_inputs : Inputs → Claim := by
  intro i
  refine ⟨by unfold CS; decide, by unfold CS; decide, ?_⟩
  intro path
  exact (by decide : ¬70 ≤ N A₀) (endpoint i path)

#print axioms endpoint
#print axioms main_of_inputs
end Gompf
