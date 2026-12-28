-- Exchanging a white vertex for its neighbors of type `P`, and the effect on the three criteria.
import Std
namespace Exchange
set_option autoImplicit false
variable {V : Type}
def S (l : List V) (f : V → Int) : Int := (l.map f).sum

theorem lin (l : List V) (f g : V → Int) (a b : Int) :
    S l (fun x => a * f x + b * g x) = a * S l f + b * S l g := by
  induction l with
  | nil => simp [S]
  | cons x xs ih =>
    unfold S at *
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    rw [ih]
    omega

theorem plus (l : List V) (f g : V → Int) :
    S l (fun x => f x + g x) = S l f + S l g := by
  simpa using lin l f g 1 1

theorem minus (l : List V) (f g : V → Int) :
    S l (fun x => f x - g x) = S l f - S l g := by
  simpa [Int.sub_eq_add_neg] using lin l f g 1 (-1)

theorem times (l : List V) (f : V → Int) (a : Int) :
    S l (fun x => a * f x) = a * S l f := by
  simpa using lin l f f a 0

theorem swap (l k : List V) (f : V → V → Int) :
    S l (fun x => S k (f x)) = S k (fun y => S l (fun x => f x y)) := by
  induction l with
  | nil =>
    have h : S k (fun _ => 0) = 0 := by
      induction k with
      | nil => rfl
      | cons x xs ih => unfold S at *; simp [ih]
    exact h.symm
  | cons x xs ih =>
    have step (g : V → Int) : S (x :: xs) g = g x + S xs g := by simp [S]
    simp only [step, plus, ih]

open Classical in
structure Graph (V : Type) where
  vs : List V
  A : V → V → Int
  sym : ∀ x y, A x y = A y x
  binary : ∀ x y, A x y = 0 ∨ A x y = 1
  diag : ∀ x, A x x = 0
  cubic : ∀ x, S vs (A x) = 3
  point : ∀ (x : V) (f : V → Int), S vs (fun y => (if y = x then (1:Int) else 0) * f y) = f x

namespace Graph
variable (G : Graph V)
def N (f : V → Int) (x : V) := S G.vs (fun y => G.A x y * f y)
def dot (f g : V → Int) := S G.vs (fun x => f x * G.N g x)
theorem symmetric (f g : V → Int) : G.dot f g = G.dot g f := by
  unfold dot N
  simp only [← times]
  rw [swap]
  congr 1
  funext y
  congr 1
  funext x
  rw [G.sym x y, Int.mul_left_comm, Int.mul_left_comm (g y), Int.mul_comm (f x)]
end Graph

open Classical
noncomputable section
def bit (p : Prop) : Int := if p then 1 else 0
def δ (w x : V) := bit (x = w)
def E (f : V → Int) (x : V) := bit (f x = 1)
def P (f : V → Int) (x : V) := bit (f x = 2)
def Z (f : V → Int) (x : V) := bit (f x = 0)
def endpoints (G : Graph V) (f : V → Int) := S G.vs (E f)
def pp (G : Graph V) (f : V → Int) := G.dot (P f) (P f)

namespace Graph
variable (G : Graph V)

theorem unit (w : V) : S G.vs (δ w) = 1 := by
  have h := G.point w (fun _ => 1)
  simp only [Int.mul_one] at h
  exact h

theorem Nunit (w x : V) : G.N (δ w) x = G.A w x := by
  unfold N
  simp only [Int.mul_comm (G.A x _)]
  rw [G.sym w x]
  exact G.point w (G.A x)

theorem degreeSum (f : V → Int) : S G.vs (G.N f) = 3 * S G.vs f := by
  have h := G.symmetric (fun _ => 1) f
  unfold dot at h
  simp only [Int.one_mul] at h
  rw [h, ← times]
  apply congrArg (S G.vs)
  funext x
  have : G.N (fun _ => 1) x = 3 := by simpa [N] using G.cubic x
  rw [this, Int.mul_comm]

theorem Nmove (i t : V → Int) (w x : V) :
    G.N (fun y => i y - δ w y + t y) x = G.N i x - G.A w x + G.N t x := by
  rw [← G.Nunit w x]
  simp only [N, Int.mul_add, Int.mul_sub, plus, minus]

def Valid (i : V → Int) : Prop :=
  ∀ x, (i x = 1 ∧ G.N i x = 0) ∨ (i x = 0 ∧ 1 ≤ G.N i x ∧ G.N i x ≤ 3)
def paint (i : V → Int) (x : V) := if i x = 1 then (-1:Int) else 3 - G.N i x
def takeP (i : V → Int) (w x : V) := G.A w x * P (G.paint i) x
def move (i : V → Int) (w x : V) := i x - δ w x + G.takeP i w x
def D (i : V → Int) (w : V) := G.dot (G.takeP i w) (P (G.paint i))
def r (i : V → Int) (w : V) := G.N (P (G.paint i)) w
def b (i : V → Int) (w : V) := G.N (E (G.paint i)) w
def c (i : V → Int) (w : V) := G.N (Z (G.paint i)) w

-- The only geometry required for the simultaneous move.
-- A neighbor of w is nonwhite and sees no taken neighbor (no triangle).
-- Away from w at most one taken neighbor (no square), none at a white
-- vertex (a taken vertex has only w as white neighbor).
structure Star (i : V → Int) (w : V) : Prop where
  valid : G.Valid i
  white : i w = 1
  pos : 1 ≤ G.r i w
  total : G.r i w + G.b i w + G.c i w = 3
  bounds : 0 ≤ G.b i w ∧ 0 ≤ G.c i w
  leaf : ∀ x, G.A w x = 1 → i x = 0 ∧ G.N (G.takeP i w) x = 0
  far : ∀ x, x ≠ w → G.N (G.takeP i w) x = 0 ∨
    (G.N (G.takeP i w) x = 1 ∧ i x = 0 ∧ G.N i x ≤ 2)

variable {G} {i : V → Int} {w : V}

theorem atCenter (_h : G.Star i w) : G.N (G.takeP i w) w = G.r i w := by
  unfold N r takeP
  apply congrArg (S G.vs)
  funext x
  rcases G.binary w x with u|u <;> simp [u]

theorem colorMove (_h : G.Star i w) (x : V) :
    G.N (G.move i w) x = G.N i x - G.A w x + G.N (G.takeP i w) x :=
  G.Nmove i (G.takeP i w) w x

theorem validMove (h : G.Star i w) : G.Valid (G.move i w) := by
  intro x
  rw [colorMove h]
  have val := h.valid x
  by_cases eq : x = w
  · subst x
    have := h.total
    have := h.bounds
    have := h.pos
    have := h.white
    simp only [move, takeP, δ, bit, ite_true, G.diag, Int.zero_mul, atCenter h, Int.sub_zero]
    omega
  · have far := h.far x eq
    rcases G.binary w x with u|u
    · simp [move, δ, bit, eq, takeP, u] at *
      omega
    · have leaf := h.leaf x u
      simp only [move, δ, bit, eq, ite_false, Int.sub_zero, takeP, u, Int.one_mul, P, paint] at *
      omega

theorem pointGain (h : G.Star i w) (x : V) :
    E (G.paint (G.move i w)) x - E (G.paint i) x =
    (bit (G.r i w = 2) + G.r i w) * δ w x +
    (G.A w x * Z (G.paint i) x - G.A w x * E (G.paint i) x) +
    2 * (P (G.paint i) x * G.N (G.takeP i w) x) - G.N (G.takeP i w) x := by
  have val := h.valid x
  simp only [E, Z, P, paint, colorMove h]
  by_cases eq : x = w
  · subst x
    have := h.white
    have u : G.N i w = 0 := by omega
    rw [atCenter h]
    simp [move, takeP, δ, bit, G.diag, this, u]
    omega
  · have far := h.far x eq
    rcases G.binary w x with u|u
    · have mv : G.move i w x = i x := by simp [move, takeP, u, δ, bit, eq]
      rcases far with j|⟨j,_,_⟩ <;> simp [mv, u, δ, bit, eq, j] <;> omega
    · have leaf := h.leaf x u
      have mv : G.move i w x = P (G.paint i) x := by simp [move, takeP, u, δ, bit, eq, leaf.1]
      simp [mv, u, δ, bit, eq, leaf.2, P, paint]
      omega

theorem endpointGain (h : G.Star i w) :
    endpoints G (G.paint (G.move i w)) - endpoints G (G.paint i) =
    2 * G.D i w - 2 * G.r i w + G.c i w - G.b i w + bit (G.r i w = 2) := by
  unfold endpoints
  rw [← minus, funext (pointGain h), minus, plus, plus, times, G.unit, minus, times,
    G.degreeSum, ← dot, G.symmetric]
  change _ + (G.c i w - G.b i w) + 2 * G.D i w - 3 * G.r i w = _
  omega

def Optimal (G : Graph V) (i : V → Int) : Prop :=
  ∀ j, G.Valid j →
  endpoints G (G.paint j) < endpoints G (G.paint i) ∨
  (endpoints G (G.paint j) = endpoints G (G.paint i) ∧
   (S G.vs j < S G.vs i ∨
   (S G.vs j = S G.vs i ∧ pp G (G.paint j) ≤ pp G (G.paint i))))

theorem sizeMove (_h : G.Star i w) :
    S G.vs (G.move i w) = S G.vs i - 1 + G.r i w := by
  unfold move
  rw [plus, minus, G.unit]
  rfl

def Leading (G : Graph V) (i : V → Int) : Prop :=
  ∀ j, G.Valid j →
  endpoints G (G.paint j) < endpoints G (G.paint i) ∨
  (endpoints G (G.paint j) = endpoints G (G.paint i) ∧ S G.vs j ≤ S G.vs i)

theorem leading (opt : G.Optimal i) : G.Leading i := by
  intro j hj
  have := opt _ hj
  omega

theorem ownerBound (h : G.Star i w) (opt : G.Leading i) :
    (G.r i w ≤ 2 → G.D i w ≤ G.b i w) ∧ (G.r i w = 3 → G.D i w ≤ 2) := by
  have a := h.total
  have b := h.pos
  have c := h.bounds
  have d := opt _ (validMove h)
  have e := endpointGain h
  unfold bit at e
  have f := sizeMove h
  omega

theorem preserve (h : G.Star i w) (opt : G.Optimal i)
    (one : G.r i w = 1) (tight : G.D i w = G.b i w) :
    G.Leading (G.move i w) ∧ pp G (G.paint (G.move i w)) ≤ pp G (G.paint i) := by
  have a := h.total
  have e := endpointGain h
  have f := sizeMove h
  unfold bit at e
  have d := opt _ (validMove h)
  constructor
  · intro j hj
    have := opt _ hj
    omega
  · omega

-- The ordered P-P edge count changes by the sum over changed vertices
-- of their signed status changes times their old plus new P counts.
theorem ppDelta (G : Graph V) (f g : V → Int) :
    pp G g - pp G f = S G.vs (fun x =>
      (P g x - P f x) * (G.N (P f) x + G.N (P g) x)) := by
  simp only [Int.sub_mul, Int.mul_add, minus, plus, pp]
  have := G.symmetric (P g) (P f)
  unfold dot at *
  omega

def target (G : Graph V) (i : V → Int) (w x : V) := G.A w x * E (G.paint i) x
def former (G : Graph V) (i : V → Int) (w x : V) :=
  P (G.paint i) x * G.N (G.takeP i w) x

theorem pointP (h : G.Star i w) (one : G.r i w = 1) (x : V) :
    P (G.paint (G.move i w)) x - P (G.paint i) x =
      δ w x - G.takeP i w x + G.target i w x - G.former i w x := by
  have val := h.valid x
  unfold former target
  simp only [E, P, paint, colorMove h]
  by_cases eq : x = w
  · subst x
    rw [atCenter h, one]
    have := h.white
    have u : G.N i w = 0 := by omega
    simp [move, takeP, δ, bit, G.diag, this, u]
  · have far := h.far x eq
    rcases G.binary w x with u|u
    · have mv : G.move i w x = i x := by simp [move, takeP, u, δ, bit, eq]
      rcases far with j|⟨j,_,_⟩ <;> simp [mv, u, δ, bit, eq, j, takeP] <;> omega
    · have leaf := h.leaf x u
      have mv : G.move i w x = P (G.paint i) x := by simp [move, takeP, u, δ, bit, eq, leaf.1]
      simp [mv, u, δ, bit, eq, leaf.2, takeP, P, paint]
      omega

theorem Nchange (h : G.Star i w) (one : G.r i w = 1) (x : V) :
    G.N (P (G.paint (G.move i w))) x - G.N (P (G.paint i)) x =
      G.A w x - G.N (G.takeP i w) x + G.N (G.target i w) x - G.N (G.former i w) x := by
  rw [← G.Nunit w x]
  have e := congrArg (fun f => G.N f x) (funext (pointP h one))
  simp only [N, Int.mul_sub, Int.mul_add, plus, minus] at e
  exact e

-- For r=1, v is the taken singleton. Neighbors of w other than v
-- have no link to one another (w off triangles). Former P neighbors
-- cannot see each other (v off triangles), or targets (no square).
structure Single (G : Graph V) (i : V → Int) (w v : V) : Prop extends G.Star i w where
  one : G.r i w = 1
  singleton : G.takeP i w = δ v
  touch : G.A w v = 1
  clearW : ∀ x y, G.A w x = 1 → G.A w y = 1 → G.A x y = 0
  clearV : ∀ x y, G.A v x = 1 → G.A v y = 1 → G.A x y = 0
  cross : ∀ x y, G.target i w x = 1 → G.former i w y = 1 → G.A x y = 0

variable {v : V}

theorem formerEq (h : G.Single i w v) (x : V) :
    G.former i w x = G.A v x * P (G.paint i) x := by
  unfold former
  rw [h.singleton, G.Nunit, Int.mul_comm]

theorem none (G : Graph V) (x : V) (f : V → Int)
    (h : ∀ y, f y ≠ 0 → G.A x y = 0) : G.N f x = 0 := by
  have e : (fun y => G.A x y * f y) = fun _ => 0 := by
    funext y
    by_cases u : f y = 0
    · simp [u]
    · simp [h y u]
  unfold N
  rw [e]
  have z := times G.vs f 0
  simpa using z

theorem bitProd {a b : Int} (ha : a = 0 ∨ a = 1) {p : Prop}
    (eq : b = a * bit p) (nz : b ≠ 0) : a = 1 ∧ b = 1 := by
  unfold bit at eq
  rcases ha with h|h <;> rw [h] at eq <;> omega

theorem targetNZ (nz : G.target i w v ≠ 0) :
    G.A w v = 1 ∧ G.target i w v = 1 := bitProd (G.binary w v) rfl nz

theorem formerNZ (h : G.Single i w v) {x : V} (nz : G.former i w x ≠ 0) :
    G.A v x = 1 ∧ G.former i w x = 1 :=
  bitProd (G.binary v x) (formerEq h x) nz

theorem targetStep (h : G.Single i w v) {x : V} (nz : G.target i w x ≠ 0) :
    G.N (P (G.paint (G.move i w))) x - G.N (P (G.paint i)) x = 1 := by
  obtain ⟨wx,t⟩ := targetNZ nz
  have a := (h.leaf x wx).2
  have b : G.N (G.target i w) x = 0 :=
    G.none x _ (fun y e => h.clearW x y wx (targetNZ e).1)
  have c : G.N (G.former i w) x = 0 :=
    G.none x _ (fun y e => h.cross x y t (formerNZ h e).2)
  rw [Nchange h.toStar h.one, a,b,c,wx]
  decide

theorem formerStep (h : G.Single i w v) {x : V} (nz : G.former i w x ≠ 0) :
    G.N (P (G.paint (G.move i w))) x - G.N (P (G.paint i)) x = -1 := by
  obtain ⟨vx,t⟩ := formerNZ h nz
  have a : G.A w x = 0 := h.clearV w x ((G.sym v w).trans h.touch) vx
  have b : G.N (G.target i w) x = 0 := G.none x _ (fun y e =>
    (G.sym x y).trans (h.cross y x (targetNZ e).2 t))
  have c : G.N (G.former i w) x = 0 :=
    G.none x _ (fun y e => h.clearV x y vx (formerNZ h e).1)
  rw [Nchange h.toStar h.one, h.singleton, G.Nunit, vx, a,b,c]
  decide

theorem Nmask (G : Graph V) (v : V) (f : V → Int) :
    G.N (fun y => G.A v y * f y) v = G.N f v := by
  unfold N
  apply congrArg (S G.vs)
  funext x
  rcases G.binary v x with e|e <;> simp [e]

theorem ownerStep (h : G.Single i w v) :
    G.N (P (G.paint (G.move i w))) w = G.b i w := by
  have c : G.N (G.former i w) w = 0 := G.none w _ (fun y e =>
    h.clearV w y ((G.sym v w).trans h.touch) (formerNZ h e).1)
  have z := Nchange h.toStar h.one w
  rw [G.diag, c, atCenter h.toStar, show G.N (G.target i w) w = G.b i w from
    G.Nmask w (E (G.paint i))] at z
  unfold r at z
  omega

theorem takenStep (h : G.Single i w v) :
    G.N (P (G.paint (G.move i w))) v = 1 := by
  have c : G.N (G.target i w) v = 0 := G.none v _ (fun y e =>
    h.clearW v y h.touch (targetNZ e).1)
  have z := Nchange h.toStar h.one v
  rw [h.touch, c, h.singleton, G.Nunit, G.diag, funext (formerEq h), G.Nmask] at z
  omega

def pMates (G : Graph V) (i : V → Int) (w : V) :=
  G.dot (G.target i w) (P (G.paint i))
def xNeighbors (G : Graph V) (i : V → Int) (w : V) :=
  S G.vs (fun x => G.former i w x * (G.N (P (G.paint i)) x - 1))

theorem outsideTerm (G : Graph V) (s f g : V → Int) (a : Int)
    (step : ∀ x, s x ≠ 0 → g x - f x = a) :
    S G.vs (fun x => s x * (f x + g x)) =
      2 * S G.vs (fun x => s x * f x) + a * S G.vs s := by
  rw [← lin]
  apply congrArg (S G.vs)
  funext x
  by_cases h : s x = 0
  · simp [h]
  · have e : g x = f x + a := by have := step x h; omega
    rw [e, Int.mul_add, Int.mul_add, Int.mul_comm a]
    omega

theorem ppGain (h : G.Single i w v) :
    pp G (G.paint (G.move i w)) - pp G (G.paint i) =
    2 * (G.pMates i w - G.xNeighbors i w + G.b i w - G.D i w) := by
  let f := G.N (P (G.paint i))
  let g := G.N (P (G.paint (G.move i w)))
  have d : G.D i w = f v := by
    unfold D dot
    rw [h.singleton]
    exact G.point v f
  have sf : S G.vs (G.former i w) = G.D i w :=
    G.symmetric (P (G.paint i)) (G.takeP i w)
  have st : S G.vs (G.target i w) = G.b i w := rfl
  have xeq : G.xNeighbors i w = S G.vs (fun x => G.former i w x * f x) -
      S G.vs (G.former i w) := by
    simp only [xNeighbors, Int.mul_sub, Int.mul_one, minus, f]
  have pw : S G.vs (fun x => δ w x * (f x + g x)) = f w + g w :=
    G.point w (fun x => f x + g x)
  have pv : S G.vs (fun x => G.takeP i w x * (f x + g x)) = f v + g v := by
    rw [h.singleton]
    exact G.point v (fun x => f x + g x)
  rw [ppDelta]
  change S G.vs (fun x => _ * (f x + g x)) = _
  simp only [pointP h.toStar h.one, Int.sub_mul, Int.add_mul, minus, plus]
  rw [pw, pv, outsideTerm G _ f g 1 (fun _ => targetStep h),
    outsideTerm G _ f g (-1) (fun _ => formerStep h)]
  have fw : f w = 1 := h.one
  have gw : g w = G.b i w := ownerStep h
  have gv : g v = 1 := takenStep h
  have mp : G.pMates i w = S G.vs (fun x => G.target i w x * f x) := rfl
  rw [fw, gw, gv, ← d, mp, xeq, sf, st]
  omega

theorem ppBound (h : G.Single i w v) (opt : G.Optimal i)
    (tight : G.D i w = G.b i w) : G.pMates i w ≤ G.xNeighbors i w := by
  have := ppGain h
  have := (preserve h.toStar opt h.one tight).2
  omega

-- Ordinary graph hypotheses for constructing Star and Single.
structure Triple (G : Graph V) (x a b c : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  xa : G.A x a = 1
  xb : G.A x b = 1
  xc : G.A x c = 1
  eval : ∀ f, G.N f x = f a + f b + f c

def Clear (G : Graph V) (w : V) : Prop :=
  ∀ x y, G.A w x = 1 → G.A w y = 1 → G.A x y = 0

structure Geometry (G : Graph V) : Prop where
  three : ∀ x, ∃ a b c, G.Triple x a b c
  square : ∀ x y a b, x ≠ y → G.A x a = 1 → G.A x b = 1 →
    G.A y a = 1 → G.A y b = 1 → a = b

variable {x y a b' c' : V}

theorem Triple.casesOf (t : G.Triple x a b' c') (xy : G.A x y = 1) :
    y = a ∨ y = b' ∨ y = c' := by
  have e := t.eval (δ y)
  rw [G.Nunit, G.sym, xy] at e
  simp only [δ, bit] at e
  by_cases p : y = a
  · exact .inl p
  by_cases q : y = b'
  · exact .inr (.inl q)
  by_cases r : y = c'
  · exact .inr (.inr r)
  simp [Ne.symm p, Ne.symm q, Ne.symm r] at e

theorem adjNe (xy : G.A x y = 1) : x ≠ y := by
  intro h
  subst y
  rw [G.diag] at xy
  contradiction

theorem rev (xy : G.A x y = 1) : G.A y x = 1 := (G.sym y x).trans xy

def Flag (f : V → Int) := ∀ x, f x = 0 ∨ f x = 1

theorem flags (h : G.Valid i) : Flag i := by
  intro x
  have := h x
  omega

theorem pFlag (f : V → Int) : Flag (P f) := by
  intro x
  unfold P bit
  omega

theorem lower (geo : G.Geometry) {f : V → Int} (bin : Flag f)
    (xy : G.A x y = 1) : f y ≤ G.N f x ∧ G.N f x ≤ 2 + f y := by
  obtain ⟨a,b,c,t⟩ := geo.three x
  have := bin a
  have := bin b
  have := bin c
  rw [t.eval]
  rcases t.casesOf xy with rfl|rfl|rfl <;> omega

theorem uniqueOne (geo : G.Geometry) {f : V → Int} (bin : Flag f)
    (cnt : G.N f x = 1) (xa : G.A x a = 1) (xy : G.A x y = 1)
    (fa : f a = 1) (fy : f y = 1) : a = y := by
  obtain ⟨u,b,c,t⟩ := geo.three x
  have := bin u
  have := bin b
  have := bin c
  rw [t.eval] at cnt
  rcases t.casesOf xa with e|e|e <;> rcases t.casesOf xy with g|g|g <;>
    rw [e] at fa <;> rw [g] at fy <;> first | exact e.trans g.symm | omega

theorem whiteLeaf (geo : G.Geometry) (h : G.Valid i)
    (wh : i w = 1) (wx : G.A w x = 1) :
    i x = 0 ∧ 0 ≤ G.paint i x ∧ G.paint i x ≤ 2 := by
  have := h w
  have := h x
  have := lower geo (flags h) wx
  unfold paint
  omega

theorem takeNZ (nz : G.takeP i w x ≠ 0) :
    G.A w x = 1 ∧ G.paint i x = 2 := by
  have p := bitProd (G.binary w x) (show G.takeP i w x = G.A w x * bit (G.paint i x = 2) from rfl) nz
  exact ⟨p.1, by unfold takeP P bit at nz; split at nz <;> simp_all⟩

theorem makeStar (geo : G.Geometry) (h : G.Valid i) (wh : i w = 1)
    (clr : G.Clear w) (pos : 1 ≤ G.r i w) : G.Star i w := by
  obtain ⟨a,b,c,t⟩ := geo.three w
  have all (y : V) (wy : G.A w y = 1) :
      P (G.paint i) y + E (G.paint i) y + Z (G.paint i) y = 1 ∧
      0 ≤ E (G.paint i) y ∧ 0 ≤ Z (G.paint i) y := by
    have := whiteLeaf geo h wh wy
    unfold P E Z bit
    omega
  have := all _ t.xa
  have := all _ t.xb
  have := all _ t.xc
  refine ⟨h,wh,pos,?_,?_,?_,?_⟩
  · simp only [r, Graph.b, Graph.c, t.eval]
    omega
  · simp only [Graph.b, Graph.c, t.eval]
    omega
  · intro x wx
    exact ⟨(whiteLeaf geo h wh wx).1, G.none x _
      (fun y nz => clr x y wx (takeNZ nz).1)⟩
  · intro x ne
    by_cases ex : ∃ y, G.A x y = 1 ∧ G.takeP i w y ≠ 0
    · obtain ⟨y,xy,nz⟩ := ex
      obtain ⟨wy,py⟩ := takeNZ nz
      have iy := (whiteLeaf geo h wh wy).1
      have cy : G.N i y = 1 := by unfold paint at py; omega
      have ix : i x = 0 := by
        rcases flags h x with q|q
        · exact q
        · exact False.elim (ne (uniqueOne geo (flags h) cy (rev xy) (rev wy) q wh))
      have eq : G.N (G.takeP i w) x = G.N (δ y) x := by
        unfold N
        apply congrArg (S G.vs)
        funext z
        by_cases e : z = y
        · subst z
          simp [takeP, wy, P, py, δ, bit]
        · have u : δ y z = 0 := by simp [δ, bit, e]
          rw [u, Int.mul_zero]
          rcases G.binary x z with xz|xz
          · rw [xz, Int.zero_mul]
          by_cases z0 : G.takeP i w z = 0
          · rw [z0, Int.mul_zero]
          exact False.elim (e (geo.square x w z y ne xz xy (takeNZ z0).1 wy))
      rw [G.Nunit, G.sym, xy] at eq
      have := lower geo (flags h) xy
      right
      omega
    · left
      apply G.none
      intro y nz
      rcases G.binary x y with p|p
      · exact p
      exact False.elim (ex ⟨y,p,nz⟩)

theorem makeSingle (geo : G.Geometry) (h : G.Star i w)
    (one : G.r i w = 1) (wv : G.A w v = 1) (pv : G.paint i v = 2)
    (cw : G.Clear w) (cv : G.Clear v) : G.Single i w v := by
  have sing : G.takeP i w = δ v := by
    funext x
    by_cases e : x = v
    · subst x
      simp [takeP, wv, P, pv, δ, bit]
    simp [δ, bit, e]
    apply Classical.byContradiction
    intro nz
    obtain ⟨wx,px⟩ := takeNZ nz
    exact e (uniqueOne geo (pFlag (G.paint i)) one wx wv
      (by simp [P, bit, px]) (by simp [P, bit, pv]))
  refine ⟨h,one,sing,wv,cw,cv,?_⟩
  intro x y tx fy
  have wx := (targetNZ (show G.target i w x ≠ 0 by omega)).1
  have vx : v ≠ x := by
    intro e
    subst x
    simp [target, E, bit, pv] at tx
  unfold former at fy
  rw [sing, G.Nunit] at fy
  have vy : G.A v y = 1 := by
    rcases G.binary v y with u|u
    · simp [u] at fy
    · exact u
  have yw : y ≠ w := by
    intro e
    subst y
    simp [P, paint, bit, h.white] at fy
  rcases G.binary x y with u|u
  · exact u
  exact False.elim (vx (geo.square y w v x yw (rev vy) (rev u) wv wx))

def nP (G : Graph V) (i : V → Int) (x : V) := G.N (P (G.paint i)) x

theorem dTriple (t : G.Triple w x y v) :
    G.D i w = P (G.paint i) x * G.nP i x + P (G.paint i) y * G.nP i y +
      P (G.paint i) v * G.nP i v := by
  rw [← t.eval (fun z => P (G.paint i) z * G.nP i z)]
  simp only [D, dot, takeP, N, nP, Int.mul_assoc]

theorem nonneg (geo : G.Geometry) (i : V → Int) (x : V) : 0 ≤ G.nP i x := by
  obtain ⟨a,b,c,t⟩ := geo.three x
  have := lower geo (pFlag (G.paint i)) t.xa
  have := pFlag (G.paint i) a
  unfold nP
  omega

theorem singleAt (h : G.Single i w v) :
    G.paint i v = 2 ∧ G.paint (G.move i w) w = 2 := by
  have eq : G.takeP i w v ≠ 0 := by rw [h.singleton]; simp [δ, bit]
  refine ⟨(takeNZ eq).2,?_⟩
  have hi := h.white
  have hn : G.N i w = 0 := by have := h.valid w; omega
  unfold paint
  rw [colorMove h.toStar, atCenter h.toStar, h.one]
  simp [move, takeP, δ, bit, hi, hn, G.diag]

theorem update (h : G.Single i w v) (xw : x ≠ w) (xv : x ≠ v)
    (zero : i x = 0) : G.paint (G.move i w) x = G.paint i x + G.A w x - G.A v x := by
  have e : G.move i w x = 0 := by simp [move, h.singleton, δ, bit, xw, xv, zero]
  unfold paint
  rw [colorMove h.toStar, h.singleton, G.Nunit]
  omega

theorem updated (h : G.Single i w v) (xv : x ≠ v)
    (col : 0 ≤ G.paint i x) :
    G.paint (G.move i w) x = G.paint i x + G.A w x - G.A v x := by
  have val := h.valid x
  unfold paint at col
  have z : i x = 0 := by omega
  have ne : x ≠ w := by intro e; subst x; have := h.white; omega
  exact update h ne xv z

theorem afterTarget (h : G.Single i w v) (wx : G.A w x = 1)
    (ex : G.paint i x = 1) :
    G.paint (G.move i w) x = 2 ∧ G.nP (G.move i w) x = G.nP i x + 1 := by
  have nz : G.target i w x ≠ 0 := by simp [target, E, bit, wx, ex]
  have pv := (singleAt h).1
  have ne : x ≠ v := by intro e; rw [e] at ex; omega
  have u := updated h ne (by omega : 0 ≤ G.paint i x)
  have n := targetStep h nz
  have := h.clearW v x h.touch wx
  unfold nP
  omega

theorem afterP (h : G.Single i w v) (ne : x ≠ v) (px : G.paint i x = 2)
    (apart : G.A v x = 0) : G.paint (G.move i w) x = 2 := by
  have e : G.A w x = 0 := by
    have t := congrFun h.singleton x
    simp [takeP, δ, bit, P, px, ne] at t
    exact t
  have := updated h ne (by omega : 0 ≤ G.paint i x)
  omega

-- Losing a P neighbor at B, with B nonadjacent to v, really
-- produces a common P neighbor. Other coincidences are permitted.
def Common (G : Graph V) (i : V → Int) (v B z : V) :=
  G.A v z = 1 ∧ G.A B z = 1 ∧ G.paint i z = 2

theorem loss (geo : G.Geometry) (h : G.Single i w v)
    (apart : G.A v x = 0) (drop : G.nP (G.move i w) x < G.nP i x) :
    ∃ z, G.Common i v x z := by
  apply Classical.byContradiction
  intro no
  have inc (z : V) (xz : G.A x z = 1) :
      P (G.paint i) z ≤ P (G.paint (G.move i w)) z := by
    by_cases p : G.paint i z = 2
    · have vz : G.A v z = 0 := by
        rcases G.binary v z with u|u
        · exact u
        · exact False.elim (no ⟨z,u,xz,p⟩)
      have ne : z ≠ v := by intro e; subst z; have := rev xz; omega
      simp [P, p, afterP h ne p vz]
    · simp [P, bit, p]
      omega
  obtain ⟨a,b,c,t⟩ := geo.three x
  have := inc _ t.xa
  have := inc _ t.xb
  have := inc _ t.xc
  simp only [nP, t.eval] at drop
  omega

structure Ex (G : Graph V) (i : V → Int) (w v : V) : Prop
    extends G.Single i w v where
  geo : G.Geometry
  opt : G.Optimal i
  tight : G.D i w = G.b i w

variable {u B z : V}

theorem postBound (h : G.Ex i w v) (wu : w ≠ u) (iu : i u = 1) (cu : G.Clear u)
    (lo : 1 ≤ G.r (G.move i w) u) (hi : G.r (G.move i w) u ≤ 2) :
    G.D (G.move i w) u ≤ G.b (G.move i w) u := by
  have uv : u ≠ v := by
    intro e
    subst u
    have := (h.leaf v h.touch).1
    omega
  have um : G.move i w u = 1 := by simp [move, h.singleton, δ, bit, Ne.symm wu, uv, iu]
  exact (ownerBound (makeStar h.geo (validMove h.toStar) um cu lo)
    (preserve h.toStar h.opt h.one h.tight).1).1 hi

theorem pairBound (h : G.Ex i w v) (wu : w ≠ u) (iu : i u = 1) (cu : G.Clear u)
    (t : G.Triple u x B z) (px : G.paint (G.move i w) x = 2)
    (pb : G.paint (G.move i w) B = 2) (dz : G.paint (G.move i w) z ≠ 2) :
    G.nP (G.move i w) x + G.nP (G.move i w) B ≤ E (G.paint (G.move i w)) z := by
  have n : G.r (G.move i w) u = 2 := by simp [r, t.eval, P, bit, px, pb, dz]
  have bd := postBound h wu iu cu (by omega) (by omega)
  rw [dTriple t] at bd
  simpa [Graph.b, t.eval, P, E, bit, px, pb, dz] using bd

theorem oneLoss (geo : G.Geometry) (h : G.Single i w v)
    (apart : G.A v B = 0) (ne : v ≠ B) (cx : G.Common i v B x)
    (zero : G.nP (G.move i w) B = 0) : G.nP i B = 1 := by
  have localEq (y : V) (by' : G.A B y = 1) : P (G.paint i) y = δ x y := by
    by_cases eq : y = x
    · subst y
      simp [P, δ, bit, cx.2.2]
    have no : G.paint i y ≠ 2 := by
      intro py
      have vy : G.A v y = 0 := by
        rcases G.binary v y with q|q
        · exact q
        · exact False.elim (eq (geo.square v B y x ne q cx.1 by' cx.2.1))
      have yv : y ≠ v := by intro e; subst y; have := rev by'; omega
      have p := afterP h yv py vy
      have bd := (lower geo (pFlag (G.paint (G.move i w))) by').1
      unfold nP at zero
      simp [P, bit, p, zero] at bd
    simp [P, δ, bit, eq, no]
  obtain ⟨a,b,c,t⟩ := geo.three B
  unfold nP
  rw [t.eval, localEq _ t.xa, localEq _ t.xb, localEq _ t.xc, ← t.eval, G.Nunit]
  exact rev cx.2.1

theorem side (h : G.Ex i w v) (wu : w ≠ u) (wx : G.A w x = 1)
    (ux : G.A u x = 1) (uz : G.A u z = 1) (xz : x ≠ z)
    (small : G.paint i z = 0 ∨ G.paint i z = 1) :
    G.paint (G.move i w) z ≤ G.paint i z := by
  have zv : z ≠ v := by intro e; subst z; have := (singleAt h.toSingle).1; omega
  have wz : G.A w z = 0 := by
    rcases G.binary w z with q|q
    · exact q
    · exact False.elim (xz (h.geo.square w u x z wu wx q ux uz))
  have := G.binary v z
  have := updated h.toSingle zv (by omega : 0 ≤ G.paint i z)
  omega

theorem activeShare (h : G.Ex i w v) (wu : w ≠ u) (iu : i u = 1)
    (cu : G.Clear u) (t : G.Triple u x B z)
    (wx : G.A w x = 1) (ex : G.paint i x = 1)
    (pb : G.paint i B = 2) (active : 1 ≤ G.nP i B)
    (small : G.paint i z = 0 ∨ G.paint i z = 1) (apart : G.A v B = 0) :
    G.nP i B = 1 ∧ G.paint i z = 1 ∧ G.nP i x = 0 ∧
    G.nP (G.move i w) B = 0 ∧ ∃ y, G.Common i v B y := by
  have vb : v ≠ B := by
    intro eq
    subst B
    exact t.ab (h.geo.square w u x v wu wx h.touch t.xa t.xb)
  obtain ⟨px,delta⟩ := afterTarget h.toSingle wx ex
  have pB := afterP h.toSingle (Ne.symm vb) pb apart
  have s := side h wu wx t.xa t.xc t.ac small
  have bd := pairBound h wu iu cu t px pB (by omega)
  unfold E bit at bd
  have := nonneg h.geo i x
  have := nonneg h.geo (G.move i w) B
  have zero : G.nP (G.move i w) B = 0 := by omega
  obtain ⟨y,cy⟩ := loss h.geo h.toSingle apart (by omega : G.nP (G.move i w) B < G.nP i B)
  exact ⟨oneLoss h.geo h.toSingle apart vb cy zero, by omega, by omega, zero, y, cy⟩

theorem inactiveShare (h : G.Ex i w v) (wu : w ≠ u) (iu : i u = 1)
    (cu : G.Clear u) (t : G.Triple u x y z)
    (wx : G.A w x = 1) (ex : G.paint i x = 1) (bad : G.nP i x = 1)
    (sy : G.paint i y = 0 ∨ G.paint i y = 1)
    (sz : G.paint i z = 0 ∨ G.paint i z = 1) :
    G.paint i y = 1 ∧ G.paint i z = 1 := by
  obtain ⟨px,delta⟩ := afterTarget h.toSingle wx ex
  have ay := side h wu wx t.xa t.xb t.ab sy
  have az := side h wu wx t.xa t.xc t.ac sz
  have ny : G.paint (G.move i w) y ≠ 2 := by omega
  have nz : G.paint (G.move i w) z ≠ 2 := by omega
  have n : G.r (G.move i w) u = 1 := by simp [r, t.eval, P, bit, px, ny, nz]
  have bd := postBound h wu iu cu (by omega) (by omega)
  rw [dTriple t] at bd
  simp [Graph.b, t.eval, P, E, bit, px, ny, nz] at bd
  omega

theorem mateRule (h : G.Ex i w v) (wu : w ≠ u) (iu : i u = 1) (cu : G.Clear u)
    (t : G.Triple u a B z) (va : G.A v a = 1) (ea : G.paint i a = 1)
    (tv : G.nP i v = 1) (pb : G.paint i B = 2) (xb : G.nP i B = 2)
    (ez : G.paint i z = 1) :
    G.paint (G.move i w) a = 0 ∧ G.paint (G.move i w) z ≠ 2 ∧
    G.nP (G.move i w) B ≤ 1 ∧ ∃ y, G.Common i v B y := by
  have vb : v ≠ B := by intro e; rw [e] at tv; omega
  have uv : u ≠ v := by intro e; subst u; have := (h.leaf v h.touch).1; omega
  have apart : G.A v B = 0 := by
    rcases G.binary v B with q|q
    · exact q
    exact False.elim (t.ab (h.geo.square u v a B uv t.xa t.xb va q))
  have wa := h.clearV w a (rev h.touch) va
  have av := Ne.symm (adjNe va)
  have za : G.paint (G.move i w) a = 0 := by
    rw [updated h.toSingle av (by omega), wa, va, ea]
    decide
  have pB := afterP h.toSingle (Ne.symm vb) pb apart
  have nz : G.paint (G.move i w) z ≠ 2 := by
    intro pz
    have zv : z ≠ v := by intro e; subst z; have := (singleAt h.toSingle).1; omega
    have step := updated h.toSingle zv (by omega : 0 ≤ G.paint i z)
    have := G.binary w z
    have := G.binary v z
    have wz : G.A w z = 1 := by omega
    have plus := (afterTarget h.toSingle wz ez).2
    have n : G.r (G.move i w) u = 2 := by simp [r, t.eval, P, bit, za, pB, pz]
    have bd := postBound h wu iu cu (by omega) (by omega)
    rw [dTriple t] at bd
    simp [Graph.b, t.eval, P, E, bit, za, pB, pz] at bd
    have := nonneg h.geo i z
    have := nonneg h.geo (G.move i w) B
    omega
  have n : G.r (G.move i w) u = 1 := by simp [r, t.eval, P, bit, za, pB, nz]
  have bd := postBound h wu iu cu (by omega) (by omega)
  rw [dTriple t] at bd
  simp [Graph.b, t.eval, P, E, bit, za, pB, nz] at bd
  exact ⟨za, nz, by omega, loss h.geo h.toSingle apart (by omega)⟩

theorem commonX (geo : G.Geometry) (val : G.Valid i) (vb : v ≠ B)
    (pv : G.paint i v = 2) (pb : G.paint i B = 2) (cy : G.Common i v B y) :
    G.nP i y = 2 ∧ ∀ z, G.A y z = 1 → G.paint i z = 2 → z = v ∨ z = B := by
  obtain ⟨a,b,c,t⟩ := geo.three y
  have valid (q : V) : i q + P (G.paint i) q ≤ 1 := by
    have := val q
    unfold P bit paint
    omega
  have p1 : P (G.paint i) v = 1 := by simp [P, bit, pv]
  have p2 : P (G.paint i) B = 1 := by simp [P, bit, pb]
  have ny : G.N i y = 1 := by have := cy.2.2; unfold paint at this; omega
  have := valid a
  have := valid b
  have := valid c
  rw [t.eval] at ny
  have le : G.nP i y ≤ 2 := by unfold nP; rw [t.eval]; omega
  have one := t.casesOf (rev cy.1)
  have two := t.casesOf (rev cy.2.1)
  have := pFlag (G.paint i) a
  have := pFlag (G.paint i) b
  have := pFlag (G.paint i) c
  constructor
  · unfold nP at *
    rw [t.eval] at le ⊢
    rcases one with e|e|e <;> rcases two with f|f|f <;>
      rw [e] at p1 <;> rw [f] at p2 <;> first | exact False.elim (vb (e.trans f.symm)) | omega
  · intro z yz pz
    have p3 : P (G.paint i) z = 1 := by simp [P, bit, pz]
    unfold nP at le
    rw [t.eval] at le
    by_cases zv : z = v
    · exact .inl zv
    by_cases zb : z = B
    · exact .inr zb
    exfalso
    rcases one with e|e|e <;> rcases two with f|f|f <;>
      rcases t.casesOf yz with g|g|g <;>
      first | exact vb (e.trans f.symm) | exact zv (g.trans e.symm) |
        exact zb (g.trans f.symm) | (rw [e] at p1; rw [f] at p2; rw [g] at p3; omega)

-- Two white owners of a P coincide. Hence even if the loose end is
-- specified only by its edge to the common X, its charged share is unique.
theorem ownUnique (geo : G.Geometry) (val : G.Valid i)
    (px : G.paint i x = 2) (iw : i w = 1) (iu : i u = 1)
    (wx : G.A w x = 1) (ux : G.A u x = 1) : w = u := by
  unfold paint at px
  exact uniqueOne geo (flags val) (by omega : G.N i x = 1) (rev wx) (rev ux) iw iu

structure Charge (G : Graph V) (i : V → Int) (B y x : V) : Prop where
  witness : ∃ v w u, v ≠ B ∧ G.paint i v = 2 ∧ G.Common i v B y ∧
    w ≠ u ∧ i w = 1 ∧ i u = 1 ∧ G.A w v = 1 ∧ G.A u B = 1 ∧
    G.A w x = 1 ∧ G.A u x = 1

theorem chargeUnique (geo : G.Geometry) (val : G.Valid i)
    (pb : G.paint i B = 2) (a1 : G.Charge i B y x) (a2 : G.Charge i B y z) :
    x = z := by
  obtain ⟨v,w,u,ne,pv,cy,wu,iw,iu,wv,ub,wx,ux⟩ := a1.witness
  obtain ⟨l,m,n,nl,pl,cl,_,im,inn,ml,nb,mz,nz⟩ := a2.witness
  have lv := ((commonX geo val ne pv pb cy).2 l (rev cl.1) pl).resolve_right nl
  subst l
  have mw := ownUnique geo val pv im iw ml wv
  have nu := ownUnique geo val pb inn iu nb ub
  subst m n
  exact geo.square w u x z wu wx mz ux nz

-- In the mate rule two different normal X targets are impossible even
-- without adjacency. The common P must be the same at the tight T.
theorem mateUnique (geo : G.Geometry) (val : G.Valid i)
    (tv : G.nP i v = 1) (pv : G.paint i v = 2)
    (pb : G.paint i B = 2) (nb : v ≠ B) (nx : v ≠ x) (cb : G.Common i v B y)
    (cx : G.Common i v x z) (px : G.paint i x = 2) : x = B := by
  have yz : y = z := uniqueOne geo (pFlag (G.paint i)) tv cb.1 cx.1
    (by simp [P, bit, cb.2.2]) (by simp [P, bit, cx.2.2])
  subst z
  exact ((commonX geo val nb pv pb cb).2 x (rev cx.2.1) px).resolve_left (Ne.symm nx)

-- The core interface only uses retention at a T and the fact that
-- each exceptional X has an exceptional neighbor (denote the set by J).
theorem normalCommon (K J : V → Prop) (geo : G.Geometry) (val : G.Valid i)
    (ne : v ≠ B) (pv : G.paint i v = 2) (pb : G.paint i B = 2)
    (cy : G.Common i v B y) (nv : ¬ J v) (nb : ¬ J B)
    (retain : (∀ q, G.A v q = 1 → K q) ∨ (∀ q, G.A B q = 1 → K q))
    (partner : J y → ∃ q, G.A y q = 1 ∧ G.paint i q = 2 ∧ J q) :
    K y ∧ G.nP i y = 2 ∧ ¬ J y := by
  obtain ⟨xc,only⟩ := commonX geo val ne pv pb cy
  refine ⟨retain.elim (fun l => l y cy.1) (fun l => l y cy.2.1), xc, ?_⟩
  intro jy
  obtain ⟨q,yq,pq,jq⟩ := partner jy
  rcases only q yq pq with rfl|rfl <;> contradiction

-- Triangle w,y,B. Let d be y's external P neighbor and v the
-- external neighbor of w. Take y, and also v exactly when k=1.
def triMove (i : V → Int) (w y v : V) (k : Int) (x : V) :=
  i x - δ w x + δ y x + k * δ v x

theorem triN (G : Graph V) (i : V → Int) (w y v x : V) (k : Int) :
    G.N (triMove i w y v k) x =
      G.N i x - G.A w x + G.A y x + k * G.A v x := by
  rw [← G.Nunit w x, ← G.Nunit y x, ← G.Nunit v x]
  unfold triMove N
  simp only [Int.mul_add, Int.mul_sub, plus, minus]
  simp only [Int.mul_left_comm (G.A x _) k, times]

theorem triSize (G : Graph V) (i : V → Int) (w y v : V) (k : Int) :
    S G.vs (triMove i w y v k) = S G.vs i + k := by
  unfold triMove
  rw [plus, plus, minus, times, G.unit, G.unit, G.unit]
  omega

structure Tri (G : Graph V) (i : V → Int) (w y B v d : V) : Prop where
  geo : G.Geometry
  valid : G.Valid i
  wh : i w = 1
  tw : G.Triple w y B v
  ty : G.Triple y w B d
  py : G.paint i y = 2
  pd : G.paint i d = 2

variable {d : V} {k : Int}

theorem Tri.edges (t : G.Tri i w y B v d) :
    G.A w d = 0 ∧ G.A y v = 0 ∧ G.A v B = 0 ∧ G.A v d = 0 ∧ d ≠ v := by
  have a := t.tw
  have b := t.ty
  have wd : G.A w d = 0 := by
    rcases G.binary w d with e|e
    · exact e
    exact False.elim (b.bc (t.geo.square w y B d (adjNe a.xa) a.xb e b.xb b.xc))
  have yv : G.A y v = 0 := by
    rcases G.binary y v with e|e
    · exact e
    exact False.elim (a.bc (t.geo.square w y B v (adjNe a.xa) a.xb a.xc b.xb e))
  have vb : G.A v B = 0 := by
    rcases G.binary v B with e|e
    · exact e
    exact False.elim (b.ab (t.geo.square y v w B a.ac b.xa b.xb (rev a.xc) e))
  have vd : G.A v d = 0 := by
    rcases G.binary v d with e|e
    · exact e
    exact False.elim (b.ac (t.geo.square y v w d a.ac b.xa b.xc (rev a.xc) e))
  exact ⟨wd, yv, vb, vd, fun e => by subst d; have := b.xc; omega⟩

def TriRow (G : Graph V) (i : V → Int) (w y v d : V) (k : Int) (x : V) :=
  let j := triMove i w y v k
  ((j x = 1 ∧ G.N j x = 0) ∨ (j x = 0 ∧ 1 ≤ G.N j x ∧ G.N j x ≤ 3)) ∧
    δ d x + (1-k)*δ v x + (2*k)*δ w x - k * G.A v x ≤ E (G.paint j) x - E (G.paint i) x

theorem Tri.check (t : G.Tri i w y B v d)
    (mode : (k = 0 ∧ G.paint i v = 0) ∨ (k = 1 ∧ G.paint i v = 2)) (x : V) :
    G.TriRow i w y v d k x := by
  have a := t.tw
  have b := t.ty
  obtain ⟨wd,yv,vb,vd,dv⟩ := t.edges
  have wh := t.wh
  have vw := adjNe a.xc
  have wy := adjNe a.xa
  have wb := adjNe a.xb
  have yd := adjNe b.xc
  have py := t.py
  have pd := t.pd
  have val := t.valid x
  have iv := (whiteLeaf t.geo t.valid wh a.xc).1
  have iy := (whiteLeaf t.geo t.valid wh a.xa).1
  have id : i d = 0 := by have := t.valid d; unfold paint at pd; omega
  unfold TriRow
  dsimp only
  unfold E paint
  rw [triN]
  unfold paint at py pd mode
  by_cases xw : x = w
  · subst x
    simp [triMove, δ, bit, wy, vw, b.ac, G.diag, b.xa, rev a.xc]
    omega
  by_cases xy : x = y
  · subst x
    simp [triMove, δ, bit, xw, a.ac, yd, G.diag, a.xa, (G.sym v y).trans yv]
    omega
  by_cases xv : x = v
  · subst x
    simp [triMove, δ, bit, xw, xy, Ne.symm dv, G.diag, a.xc, yv]
    omega
  by_cases xd : x = d
  · subst x
    simp [triMove, δ, bit, xw, xy, xv, b.xc, wd, vd]
    omega
  by_cases xb : x = B
  · subst x
    simp [triMove, δ, bit, xw, xy, xv, xd, a.xb, b.xb, vb]
    omega
  have wx : G.A w x = 0 := by
    rcases G.binary w x with q|q
    · exact q
    rcases a.casesOf q with e|e|e <;> contradiction
  have yx : G.A y x = 0 := by
    rcases G.binary y x with q|q
    · exact q
    rcases b.casesOf q with e|e|e <;> contradiction
  simp [triMove, δ, bit, xw, xy, xv, xd, wx, yx]
  rcases mode with ⟨rfl,_⟩|⟨rfl,pv⟩
  · simp; omega
  rcases G.binary v x with q|q
  · simp [q]; omega
  have ix : i x = 0 := by
    rcases flags t.valid x with ix|ix
    · exact ix
    exact False.elim (xw (uniqueOne t.geo (flags t.valid) (by omega : G.N i v = 1) q
      (rev a.xc) ix wh))
  have := lower t.geo (flags t.valid) (rev q)
  simp [q]
  omega

theorem mono (l : List V) (f g : V → Int) (le : ∀ x, f x ≤ g x) :
    S l f ≤ S l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    have := le x
    unfold S at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem Tri.gain (t : G.Tri i w y B v d)
    (mode : (k = 0 ∧ G.paint i v = 0) ∨ (k = 1 ∧ G.paint i v = 2)) :
    G.Valid (triMove i w y v k) ∧
    2 - 2 * k ≤ endpoints G (G.paint (triMove i w y v k)) - endpoints G (G.paint i) := by
  refine ⟨fun x => (t.check mode x).1, ?_⟩
  have bd := mono G.vs _ _ (fun x => (t.check mode x).2)
  rw [minus, plus, plus, times, times, times, G.unit, G.unit, G.unit, G.cubic, minus] at bd
  unfold endpoints
  omega

theorem triangleException (t : G.Tri i w y B v d) (opt : G.Leading i) :
    G.paint i v = 1 := by
  have no (k : Int) (mode : (k = 0 ∧ G.paint i v = 0) ∨ (k = 1 ∧ G.paint i v = 2)) :
      False := by
    obtain ⟨valid,gain⟩ := t.gain mode
    have := opt _ valid
    have := triSize G i w y v k
    omega
  have := whiteLeaf t.geo t.valid t.wh t.tw.xc
  have nz : G.paint i v ≠ 0 := fun hz => no 0 (.inl ⟨rfl,hz⟩)
  have np : G.paint i v ≠ 2 := fun hp => no 1 (.inr ⟨rfl,hp⟩)
  omega

theorem pCapacity (geo : G.Geometry) (val : G.Valid i) (x : V)
    (nx : 0 ≤ G.paint i x) : G.nP i x ≤ G.paint i x := by
  have valid (q : V) : i q + P (G.paint i) q ≤ 1 := by
    have := val q
    unfold P bit paint
    omega
  obtain ⟨a,b,c,t⟩ := geo.three x
  have := valid a
  have := valid b
  have := valid c
  unfold paint at nx ⊢
  unfold nP
  rw [t.eval, t.eval i]
  rw [t.eval i] at nx
  omega

-- At a target, "no P mate" is equivalent to the mate being E.
theorem mateE (geo : G.Geometry) (val : G.Valid i) (ex : G.paint i x = 1)
    (np : G.nP i x = 0) (xy : G.A x y = 1) (ny : 0 ≤ G.paint i y) :
    G.paint i y = 1 := by
  have ix : i x = 0 := by have := val x; unfold paint at ex; omega
  have bd := lower geo (flags val) (rev xy)
  have pc := (lower geo (pFlag (G.paint i)) xy).1
  unfold nP at np
  have npy : G.paint i y ≠ 2 := by
    intro py
    rw [np] at pc
    simp [P, bit, py] at pc
  have := val y
  unfold paint at ny npy ⊢
  omega

-- These counts really are 0/1 tests on the changed vertices.
theorem mateIndicator (geo : G.Geometry) (val : G.Valid i) (ex : G.paint i x = 1) :
    G.nP i x = bit (G.nP i x = 1) := by
  have := pCapacity geo val x (by omega)
  have := nonneg geo i x
  unfold bit
  omega

theorem xIndicator (h : G.Ex i w v) (old : G.former i w x ≠ 0) :
    G.nP i x - 1 = bit (G.nP i x = 2) := by
  have a := (formerNZ h.toSingle old).1
  have px : G.paint i x = 2 := by
    rw [formerEq h.toSingle x, a] at old
    unfold P bit at old
    omega
  have bd := pCapacity h.geo h.valid x (by omega)
  have le := (lower h.geo (pFlag (G.paint i)) (rev a)).1
  have pv := (singleAt h.toSingle).1
  unfold nP bit at *
  simp [P, bit, pv] at le
  omega

-- The core input says a T misses no M at its owner, an X misses
-- at most one. These are precisely the losses needed here.
def IsM (G : Graph V) (i : V → Int) (a : V) :=
  G.paint i a = 2 ∧ G.nP i a = 0

theorem activeOwner (geo : G.Geometry) (h : G.Star i w) (opt : G.Leading i)
    (t : G.Triple w v a z) (pv : G.paint i v = 2) (live : 1 ≤ G.nP i v)
    (miss : (G.IsM i a ∨ G.IsM i z → G.nP i v = 2) ∧ ¬ (G.IsM i a ∧ G.IsM i z)) :
    G.r i w = 1 ∧ G.D i w = G.nP i v ∧ G.nP i v ≤ G.b i w ∧ G.b i w ≤ 2 := by
  have ta := whiteLeaf geo h.valid h.white t.xb
  have tz := whiteLeaf geo h.valid h.white t.xc
  have := nonneg geo i a
  have := nonneg geo i z
  have bd := ownerBound h opt
  have all := h.total
  have bc := h.bounds
  have de := dTriple (i := i) t
  have re : G.r i w = _ := t.eval (P (G.paint i))
  have be : G.b i w = _ := t.eval (E (G.paint i))
  unfold IsM at miss
  by_cases pa : G.paint i a = 2 <;> by_cases pz : G.paint i z = 2 <;>
    simp [P,E,bit,pv,pa,pz] at de re be <;> omega

theorem exchangeable (geo : G.Geometry) (h : G.Star i w) (opt : G.Optimal i)
    (t : G.Triple w v a z) (pv : G.paint i v = 2) (live : 1 ≤ G.nP i v)
    (miss : (G.IsM i a ∨ G.IsM i z → G.nP i v = 2) ∧ ¬ (G.IsM i a ∧ G.IsM i z))
    (cw : G.Clear w) (cv : G.Clear v) (kind : G.nP i v = 2 ∨ G.b i w = 1) :
    G.Ex i w v := by
  obtain ⟨one,de,_,_⟩ := activeOwner geo h (leading opt) t pv live miss
  exact ⟨makeSingle geo h one t.xa pv cw cv, geo, opt, by omega⟩

-- End-to-end local comparison in indicator form (one per vertex).
theorem compareCounts (h : G.Ex i w v) :
    S G.vs (fun x => G.target i w x * bit (G.nP i x = 1)) ≤
    S G.vs (fun x => G.former i w x * bit (G.nP i x = 2)) := by
  have left : (fun x => G.target i w x * bit (G.nP i x = 1)) =
      fun x => G.target i w x * G.nP i x := by
    funext x
    by_cases nz : G.target i w x = 0
    · simp [nz]
    have ex : G.paint i x = 1 := by
      by_cases c : G.paint i x = 1
      · exact c
      simp [target, E, bit, c] at nz
    rw [← mateIndicator h.geo h.valid ex]
  have right : (fun x => G.former i w x * bit (G.nP i x = 2)) =
      fun x => G.former i w x * (G.nP i x - 1) := by
    funext x
    by_cases nz : G.former i w x = 0
    · simp [nz]
    rw [xIndicator h nz]
  rw [left,right]
  exact ppBound h.toSingle h.opt h.tight

-- Collect the nonadjacent share, with the two core inputs isolated.
theorem activeShareCore (K J : V → Prop) (h : G.Ex i w v)
    (wu : w ≠ u) (iu : i u = 1) (cu : G.Clear u) (t : G.Triple u x B z)
    (wx : G.A w x = 1) (ex : G.paint i x = 1)
    (pb : G.paint i B = 2) (active : 1 ≤ G.nP i B)
    (small : G.paint i z = 0 ∨ G.paint i z = 1) (apart : G.A v B = 0)
    (nv : ¬ J v) (nb : ¬ J B)
    (retain : G.nP i B = 1 → ∀ q, G.A B q = 1 → K q)
    (partner : ∀ y, J y → ∃ q, G.A y q = 1 ∧ G.paint i q = 2 ∧ J q) :
    G.nP i B = 1 ∧ G.b i u = 2 ∧ G.nP i x = 0 ∧
    (∀ m, G.A x m = 1 → 0 ≤ G.paint i m → G.paint i m = 1) ∧
    ∃ y, G.Common i v B y ∧ K y ∧ G.nP i y = 2 ∧ ¬ J y ∧ G.Charge i B y x := by
  obtain ⟨tb,ez,np,_,y,cy⟩ := activeShare h wu iu cu t wx ex pb active small apart
  have vb : v ≠ B := by
    intro eq
    subst B
    exact t.ab (h.geo.square w u x v wu wx h.touch t.xa t.xb)
  have pv := (singleAt h.toSingle).1
  obtain ⟨ky,xy,ny⟩ := normalCommon K J h.geo h.valid vb pv pb cy nv nb
    (.inr (retain tb)) (partner y)
  refine ⟨tb,?_,np,fun _ e m => mateE h.geo h.valid ex np e m,y,cy,ky,xy,ny,
    ⟨v,w,u,vb,pv,cy,wu,h.white,iu,h.touch,t.xb,wx,t.xa⟩⟩
  simp [Graph.b,t.eval,E,bit,ex,pb,ez]

theorem inactiveUnmixed (h : G.Ex i w v) (wu : w ≠ u) (iu : i u = 1)
    (t : G.Triple u x y z) (wx : G.A w x = 1) (ex : G.paint i x = 1)
    (bad : G.nP i x = 1)
    (classification : (G.Clear u ∧ G.paint i y ≠ 2 ∧ G.paint i z ≠ 2) ∨
      (G.paint i y = 2 ∧ G.paint i z = 2)) :
    G.c i u = 0 ∧ (G.b i u = 3 ∨ G.r i u = 2) := by
  rcases classification with ⟨cu,ny,nz⟩|⟨py,pz⟩
  · have := whiteLeaf h.geo h.valid iu t.xb
    have := whiteLeaf h.geo h.valid iu t.xc
    obtain ⟨ey,ez⟩ := inactiveShare h wu iu cu t wx ex bad (by omega) (by omega)
    simp [Graph.c,Graph.b,r,t.eval,E,Z,bit,ex,ey,ez]
  · simp [Graph.c,Graph.b,r,t.eval,P,Z,bit,ex,py,pz]

theorem mateCore (K J : V → Prop) (h : G.Ex i w v)
    (wu : w ≠ u) (iu : i u = 1) (cu : G.Clear u)
    (t : G.Triple u a B z) (va : G.A v a = 1) (ea : G.paint i a = 1)
    (tv : G.nP i v = 1) (pb : G.paint i B = 2) (xb : G.nP i B = 2)
    (ez : G.paint i z = 1) (nv : ¬ J v) (nb : ¬ J B)
    (retain : ∀ q, G.A v q = 1 → K q)
    (partner : ∀ y, J y → ∃ q, G.A y q = 1 ∧ G.paint i q = 2 ∧ J q) :
    ∃ y, G.Common i v B y ∧ K y ∧ G.nP i y = 2 ∧ ¬ J y := by
  obtain ⟨_,_,_,y,cy⟩ := mateRule h wu iu cu t va ea tv pb xb ez
  have vb : v ≠ B := by intro e; rw [e] at tv; omega
  exact ⟨y,cy,normalCommon K J h.geo h.valid vb (singleAt h.toSingle).1 pb cy nv nb
    (.inl retain) (partner y)⟩

theorem fromNormal (geo : G.Geometry) (val : G.Valid i) (opt : G.Optimal i)
    (wh : i w = 1) (t : G.Triple w v a z) (pv : G.paint i v = 2)
    (live : 1 ≤ G.nP i v)
    (miss : (G.IsM i a ∨ G.IsM i z → G.nP i v = 2) ∧ ¬ (G.IsM i a ∧ G.IsM i z))
    (cw : G.Clear w) (cv : G.Clear v) (kind : G.nP i v = 2 ∨ G.b i w = 1) :
    G.Ex i w v ∧ G.Valid (G.move i w) ∧ G.Leading (G.move i w) ∧
    endpoints G (G.paint (G.move i w)) = endpoints G (G.paint i) ∧
    S G.vs (G.move i w) = S G.vs i := by
  have pos : 1 ≤ G.r i w := by
    have le := (lower geo (pFlag (G.paint i)) t.xa).1
    simp only [P,bit,pv,ite_true] at le
    exact le
  have h := exchangeable geo (makeStar geo val wh cw pos) opt t pv live miss cw cv kind
  refine ⟨h,validMove h.toStar,(preserve h.toStar opt h.one h.tight).1,?_⟩
  have e := endpointGain h.toStar
  have s := sizeMove h.toStar
  have := h.one
  have := h.total
  have := h.tight
  unfold bit at e
  omega

-- Graph.point is just list enumeration without repetition.
theorem pointOfList (l : List V) (nodup : l.Nodup) (x : V) (f : V → Int) :
    S l (fun y => δ x y * f y) = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp [S]
  | cons y ys ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nodup
    have rest := ih tail
    unfold S at *
    simp only [List.map_cons,List.sum_cons,rest,List.mem_cons]
    by_cases e : y = x
    · subst y; simp [δ,bit,notin]
    · simp [δ,bit,e,Ne.symm e]

end Graph
end
end Exchange
