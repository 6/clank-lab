import Std

/- Six ordinary sites. The missing grains in an outer firing go to the sink. -/
namespace Delay

inductive Site where
  | a | b | c | p | q | r
  deriving DecidableEq, Repr
open Site
abbrev Pile := Site → Nat
instance : Add Pile := ⟨fun x y i => x i + y i⟩
@[simp] theorem add_at (x y : Pile) (i : Site) : (x+y) i = x i + y i := rfl

def row (u v w x y z : Nat) : Pile
  | a => u | b => v | c => w | p => x | q => y | r => z

def edge : Site → Pile
  | a => row 0 2 2 2 0 1
  | b => row 2 0 2 1 2 0
  | c => row 2 2 0 0 1 2
  | p => row 2 1 0 0 3 3
  | q => row 0 2 1 3 0 3
  | r => row 1 0 2 3 3 0

def loss (s : Nat) := row 0 0 0 s s s
def wt (x : Pile) := x a + x b + x c + x p + x q + x r
def deg (s : Nat) (i : Site) := wt (edge i) + loss s i

def legal (s : Nat) (x : Pile) (i : Site) := deg s i ≤ x i
def stable (s : Nat) (x : Pile) := ∀ i, x i < deg s i
def fire (s : Nat) (x : Pile) (i : Site) : Pile :=
  fun j => if j = i then x j - deg s i else x j + edge i j

inductive Path (s : Nat) : Pile → Pile → Prop
  | done (x) : Path s x x
  | step {x y i} : legal s x i → Path s (fire s x i) y → Path s x y

-- A reachability path also allows adding a finite pile at any time.
inductive Reach (s : Nat) : Pile → Pile → Prop
  | done (x) : Reach s x x
  | step {x y i} : legal s x i → Reach s (fire s x i) y → Reach s x y
  | add {x y z} : (∀ i, x i ≤ y i) → Reach s y z → Reach s x z

def recurrent (s : Nat) (y : Pile) := stable s y ∧ ∀ x, Reach s x y
def transient (s : Nat) (x : Pile) :=
  ∃ y, Path s x y ∧ stable s y ∧ ¬ recurrent s y

variable {s : Nat} {x y z : Pile}

theorem Reach.trans (h : Reach s x y) (k : Reach s y z) : Reach s x z := by
  induction h with
  | done => exact k
  | step l _ ih => exact .step l (ih k)
  | add l _ ih => exact .add l (ih k)

theorem Path.reach (h : Path s x y) : Reach s x y := by
  induction h with
  | done => exact .done _
  | step l _ ih => exact .step l ih

theorem Path.lift (h : Path s x y) (w : Pile) : Path s (x+w) (y+w) := by
  induction h with
  | done => exact .done _
  | @step u v i l _ ih =>
    have eq : fire s (u+w) i = fire s u i + w := by
      funext j
      change (if j = i then u j + w j - deg s i else u j + w j + edge i j) =
        fire s u i j + w j
      unfold fire
      unfold legal at l
      split <;> subst_vars <;> omega
    apply Path.step (i := i)
    · change deg s i ≤ u i + w i
      exact Nat.le_add_right_of_le l
    · rw [eq]
      exact ih

private theorem persists {i j : Site} (ne : i ≠ j) (l : legal s x i) :
    legal s (fire s x j) i := by
  simp only [legal, fire, ne]
  exact Nat.le_add_right_of_le l

-- Strip an arbitrary legal first step from a complete stabilization.
theorem Path.strip (h : Path s x y) (t : stable s y) {i} (l : legal s x i) :
    Path s (fire s x i) y := by
  induction h generalizing i with
  | done => exact False.elim (Nat.not_le_of_lt (t i) l)
  | @step u v j lj _ ih =>
    by_cases ne : i = j
    · subst i
      assumption
    have eq : fire s (fire s u i) j = fire s (fire s u j) i := by
      funext k
      unfold legal at l lj
      unfold fire
      by_cases hi : k = i
      · subst k
        simp [ne]
        omega
      by_cases hj : k = j
      · subst k
        simp [hi]
        omega
      simp [hi,hj]
      omega
    apply Path.step (persists (Ne.symm ne) lj)
    rw [eq]
    exact ih t (persists ne l)

theorem Path.cancel (h : Path s x y) (k : Path s x z) (t : stable s z) : Path s y z := by
  induction h with
  | done => exact k
  | step l _ ih => exact ih (k.strip t l)

-- Each toppling lowers this: by 3 inside, by 6s-3 outside.
def energy (x : Pile) := 7*(x a + x b + x c) + 6*(x p + x q + x r)

theorem normal (hs : 1 ≤ s) (x : Pile) : ∃ y, Path s x y ∧ stable s y := by
  by_cases can : ∃ i, legal s x i
  · obtain ⟨i, l⟩ := can
    have smaller : energy (fire s x i) < energy x := by
      cases i <;> simp [energy, fire, legal, deg, wt, edge, loss, row] at * <;> omega
    obtain ⟨y,h,t⟩ := normal hs (fire s x i)
    exact ⟨y, .step l h, t⟩
  · exact ⟨x,.done _,fun i => Nat.lt_of_not_ge (fun h => can ⟨i,h⟩)⟩
termination_by energy x

-- Any nonempty subset has a vertex meeting its internal degree.
def inside (u : Site → Bool) (i : Site) :=
  wt (fun j => if u j then edge i j else 0)

def allowed (x : Pile) :=
  ∀ u : Site → Bool, (∃ i, u i = true) → ∃ i, u i = true ∧ inside u i ≤ x i

theorem allowed.mono (h : allowed x) (inc : ∀ i, x i ≤ y i) : allowed y := by
  intro u nonempty
  obtain ⟨i,hi,g⟩ := h u nonempty
  exact ⟨i,hi,Nat.le_trans g (inc i)⟩

theorem allowed.step (h : allowed x) (i : Site) : allowed (fire s x i) := by
  intro u nonempty
  let v := fun j => if j = i then false else u j
  by_cases more : ∃ j, v j = true
  · obtain ⟨j,hj,g⟩ := h v more
    obtain ⟨ne,uj⟩ : j ≠ i ∧ u j = true := by simpa [v] using hj
    refine ⟨j,uj,?_⟩
    have symm : edge j i = edge i j := by cases i <;> cases j <;> rfl
    have bound : inside u j ≤ inside v j + edge j i := by
      cases t : u i <;> cases i <;> simp [inside,wt,v,t] <;> omega
    rw [symm] at bound
    simp [fire,ne]
    omega
  · obtain ⟨j,hj⟩ := nonempty
    have only : ∀ k, u k = true → k = i := by
      intro k hk
      apply Classical.byContradiction
      intro ne
      exact more ⟨k, by simp [v,ne,hk]⟩
    have ui := only j hj
    subst j
    refine ⟨i,hj,?_⟩
    have hu : u = fun k => decide (k = i) := by
      funext k
      by_cases eq : k = i
      · simp [eq,hj]
      · have no : u k ≠ true := fun t => eq (only k t)
        simp [eq,no]
    rw [hu]
    cases i <;> simp [inside,wt,edge,row]

theorem Reach.allowed_end (h : Reach s x y) (g : allowed x) : allowed y := by
  induction h with
  | done => exact g
  | step _ _ ih => exact ih (g.step _)
  | add inc _ ih => exact ih (g.mono inc)

theorem necessary (h : recurrent s y) : allowed y := by
  apply (h.2 (fun _ => 9)).allowed_end
  intro u nonempty
  obtain ⟨i,hi⟩ := nonempty
  refine ⟨i,hi,?_⟩
  have le (k : Site) : (if u k then edge i k else 0) ≤ edge i k := by split <;> omega
  have bound : wt (edge i) ≤ 9 := by cases i <;> decide
  unfold inside wt
  unfold wt at bound
  have := le a
  have := le b
  have := le c
  have := le p
  have := le q
  have := le r
  dsimp only
  omega

theorem Path.join (h : Path s x y) (k : Path s y z) : Path s x z := by
  induction h with
  | done => exact k
  | step l _ ih => exact .step l (ih k)

def times (n : Nat) (x : Pile) : Pile := fun i => n * x i

-- If one copy of the sink vector returns to `y`, so do any number.
theorem many (h : Path s (y + loss s) y) (n : Nat) : Path s (y + times n (loss s)) y := by
  induction n with
  | zero =>
    have e : y + times 0 (loss s) = y := by funext i; simp [times]
    exact e.symm ▸ .done _
  | succ n ih =>
    have e : y + times (n+1) (loss s) = (y + loss s) + times n (loss s) := by
      funext i
      simp only [add_at, times, Nat.add_mul, Nat.one_mul]
      omega
    exact e ▸ (h.lift _).join ih

-- A twice repeated outer sweep creates at least six grains at each
-- inner site. Twenty copies of the sink addition leave enough outside.
theorem burns (hs : 1 ≤ s) (t : stable s y) (h : Path s (y + loss s) y) :
    recurrent s y := by
  let w := y + times 20 (loss s)
  have all : Path s w y := many h 20
  let sweep := fun x => fire s (fire s (fire s x p) q) r
  have early : Path s w (sweep (sweep w)) := by
    refine .step (i:=p) ?_ (.step (i:=q) ?_ (.step (i:=r) ?_
      (.step (i:=p) ?_ (.step (i:=q) ?_ (.step (i:=r) ?_ (.done _))))))
    all_goals simp [legal,deg,fire,w,times,edge,wt,row,loss] <;> omega
  refine ⟨t, fun x => ?_⟩
  obtain ⟨u,hu,tu⟩ := normal hs x
  apply hu.reach.trans
  apply Reach.add (y := sweep (sweep w)) _ (early.cancel all t).reach
  intro i
  have lim := tu i
  cases i <;> simp [sweep,deg,fire,w,times,edge,wt,row,loss] at lim ⊢ <;> omega

def stack (i : Site) (n : Nat) : Pile := fun j => if j = i then n else 0

theorem excludes (h : Path s x y) (rec : recurrent s y) (w : Pile) :
    ¬ transient s (x+w) := by
  rintro ⟨z,k,t,no⟩
  refine no ⟨t, fun u => (rec.2 u).trans ?_⟩
  exact .add (y := y+w) (fun i => Nat.le_add_right _ _) ((h.lift w).cancel k t).reach

def rot : Site → Site
  | a => b | b => c | c => a | p => q | q => r | r => p
def turn (x : Pile) := row (x c) (x a) (x b) (x r) (x p) (x q)
theorem atRot (u : Pile) (i) : turn u (rot i) = u i := by cases i <;> rfl
theorem rotOnto (i) : ∃ j, rot j = i := by
  exact ⟨rot (rot i), by cases i <;> rfl⟩

theorem Path.turns (h : Path s x y) : Path s (turn x) (turn y) := by
  induction h with
  | done => exact .done _
  | @step u v i l _ ih =>
    have dl : deg s (rot i) = deg s i := by cases i <;> rfl
    have e : fire s (turn u) (rot i) = turn (fire s u i) := by
      funext j
      cases i <;> cases j <;> rfl
    apply Path.step (i:=rot i)
    · rw [legal,atRot,dl]
      exact l
    · rw [e]
      exact ih

theorem stable.turns (h : stable s y) : stable s (turn y) := by
  intro i
  obtain ⟨j,rfl⟩ := rotOnto i
  rw [atRot]
  exact (show deg s (rot j) = deg s j by cases j <;> rfl).symm ▸ h j

structure Cert (s : Nat) (x y : Pile) : Prop where
  path : Path s x y
  final : stable s y
  burn : Path s (y + loss s) y

theorem Cert.turns (h : Cert s x y) : Cert s (turn x) (turn y) := by
  have e : turn (y + loss s) = turn y + loss s := by funext i; cases i <;> rfl
  exact ⟨h.path.turns,h.final.turns,e ▸ h.burn.turns⟩

theorem pathEq (h : x = y) : Path s x y := h ▸ Path.done _

theorem inner (hs : 1 ≤ s) :
    Cert s (stack a 28) (row 4 3 3 9 3 6) := by
  constructor
  · refine .step (i:=a) ?_ (.step (i:=a) ?_ (.step (i:=a) ?_
      (.step (i:=a) ?_ (.step (i:=b) ?_ (.step (i:=c) ?_ ?_)))))
    all_goals try apply pathEq; funext i; cases i
    all_goals simp [legal,deg,fire,stack,edge,wt,row,loss]
  · intro i
    cases i <;> simp [deg,wt,edge,row,loss] <;> omega
  · refine .step (i:=p) ?_ (.step (i:=r) ?_ (.step (i:=a) ?_
      (.step (i:=c) ?_ (.step (i:=b) ?_ (.step (i:=q) ?_ ?_)))))
    all_goals try apply pathEq; funext i; cases i
    all_goals simp [legal,deg,fire,edge,wt,row,loss] <;> omega

theorem outer (hs : 1 ≤ s) :
    Cert s (stack p (2*s+27)) (row 4 2 0 9 6 6) := by
  constructor
  · refine .step (i:=p) ?_ (.step (i:=p) ?_ ?_)
    all_goals try apply pathEq; funext i; cases i
    all_goals simp [legal,deg,fire,stack,edge,wt,row,loss] <;> omega
  · intro i
    cases i <;> simp [deg,wt,edge,row,loss] <;> omega
  · refine .step (i:=p) ?_ (.step (i:=q) ?_ (.step (i:=r) ?_
      (.step (i:=a) ?_ (.step (i:=b) ?_ (.step (i:=c) ?_ ?_)))))
    all_goals try apply pathEq; funext i; cases i
    all_goals simp [legal,deg,fire,edge,wt,row,loss] <;> omega

def mix (s : Nat) := row 0 0 0 (2*s+14) (2*s+14) (2*s+14)
theorem mixed (hs : 1 ≤ s) : transient s (mix s) := by
  refine ⟨row 6 6 6 8 8 8, ?_, ?_, ?_⟩
  · refine .step (i:=p) ?_ (.step (i:=q) ?_ (.step (i:=r) ?_
      (.step (i:=p) ?_ (.step (i:=q) ?_ (.step (i:=r) ?_ ?_)))))
    all_goals try apply pathEq; funext i; cases i
    all_goals simp [legal,deg,fire,mix,edge,wt,row,loss] <;> omega
  · intro i
    cases i <;> simp [deg,wt,edge,row,loss] <;> omega
  · intro rec
    obtain ⟨i,_,bad⟩ := necessary rec (fun _ => true) ⟨a,rfl⟩
    cases i <;> simp [inside,wt,edge,row] at bad

theorem Cert.cap {i : Site} {n m : Nat} (hs : 1 ≤ s)
    (h : Cert s (stack i n) y) (ht : transient s (stack i m)) : m < n := by
  apply Nat.lt_of_not_ge
  intro big
  have e : stack i m = stack i n + stack i (m-n) := by
    funext j
    simp [stack]
    split <;> omega
  rw [e] at ht
  exact excludes h.path (burns hs h.final h.burn) _ ht

theorem Cert.next {i : Site} {n : Nat} (h : Cert s (stack i n) y) :
    Cert s (stack (rot i) n) (turn y) := by
  have e : turn (stack i n) = stack (rot i) n := by funext j; cases i <;> cases j <;> rfl
  rw [← e]
  exact h.turns

theorem localUpper (hs : 1 ≤ s) (i : Site) (n : Nat)
    (h : transient s (stack i n)) : n ≤ 2*s+26 := by
  have hi := inner hs
  have ho := outer hs
  cases i with
  | a => have := hi.cap hs h; omega
  | b =>
    have t : Cert s (stack b 28) _ := hi.next
    have := t.cap hs h
    omega
  | c =>
    have t : Cert s (stack c 28) _ := hi.next.next
    have := t.cap hs h
    omega
  | p => have := ho.cap hs h; omega
  | q =>
    have t : Cert s (stack q (2*s+27)) _ := ho.next
    have := t.cap hs h
    omega
  | r =>
    have t : Cert s (stack r (2*s+27)) _ := ho.next.next
    have := t.cap hs h
    omega

theorem localLower (hs : 1 ≤ s) : transient s (stack p (2*s+26)) := by
  refine ⟨row 4 2 0 8 6 6, ?_, ?_, ?_⟩
  · refine .step (i:=p) ?_ (.step (i:=p) ?_ ?_)
    all_goals try apply pathEq; funext i; cases i
    all_goals simp [legal,deg,fire,stack,edge,wt,row,loss] <;> omega
  · intro i
    cases i <;> simp [deg,wt,edge,row,loss] <;> omega
  · intro rec
    obtain ⟨i,_,bad⟩ := necessary rec (fun _ => true) ⟨a,rfl⟩
    cases i <;> simp [inside,wt,edge,row] at bad

-- Least action. A script f is feasible if firing its multiplicities
-- formally puts every site below threshold, even allowing deficits.
def incoming (f : Pile) (i : Site) := wt (fun j => edge i j * f j)
def feasible (s : Nat) (x f : Pile) :=
  ∀ i, x i + incoming f i < f i * deg s i + deg s i

structure Counts (s : Nat) (x y f : Pile) : Prop where
  balance : ∀ i, x i + incoming f i = y i + f i * deg s i
  least : ∀ g, feasible s x g → ∀ i, f i ≤ g i

theorem incOne (f : Pile) (i j : Site) :
    incoming (f + stack j 1) i = incoming f i + edge j i := by
  have e : edge j i = edge i j := by cases i <;> cases j <;> rfl
  rw [e]
  cases j <;> simp [incoming,wt,stack,Nat.mul_add] <;> omega

theorem move {i} (l : legal s x i) (f : Pile) (j : Site) :
    x j + incoming (f + stack i 1) j =
      fire s x i j + incoming f j +
        (if j = i then deg s i else 0) := by
  rw [incOne]
  unfold legal at l
  by_cases e : j = i
  · subst j
    have z : edge i i = 0 := by cases i <;> rfl
    simp [fire,z]
    omega
  simp [fire,e]
  omega

theorem prodOne (f : Pile) (i j : Site) :
    (f + stack i 1) j * deg s j =
    f j * deg s j + (if j = i then deg s i else 0) := by
  by_cases e : j = i <;> simp [stack,e,Nat.add_mul]

theorem Path.counts (h : Path s x y) : ∃ f, Counts s x y f := by
  induction h with
  | done =>
    refine ⟨fun _ => 0,fun i => ?_,fun _ _ _ => Nat.zero_le _⟩
    simp [incoming,wt]
  | @step u v i l _ ih =>
    obtain ⟨f,bal,least⟩ := ih
    refine ⟨f + stack i 1,fun j => ?_,?_⟩
    · rw [move l, bal, prodOne, Nat.add_assoc]
    intro g hg j
    have pos : 0 < g i := by
      have hi := hg i
      unfold legal at l
      by_cases e : g i = 0
      · rw [e,Nat.zero_mul] at hi
        omega
      omega
    let k := fun t => g t - stack i 1 t
    have eq : g = k + stack i 1 := by
      funext t
      by_cases e : t = i <;> simp [k,stack,e] <;> omega
    have fk : feasible s (fire s u i) k := by
      intro t
      have ht := hg t
      rw [eq, move l, prodOne] at ht
      omega
    rw [eq,add_at,add_at]
    exact Nat.add_le_add_right (least k fk j) _

def one : Pile := fun _ => 1

theorem shifted (u : Pile) (i : Site) :
    (x + loss s) i + incoming (u + one) i = x i + incoming u i + deg s i := by
  simp only [add_at, incoming, wt, deg, one, Nat.mul_add, Nat.mul_one]
  omega

theorem vanish (hs : 1 ≤ s) (ht : transient s x) :
    ∃ f z, Counts s (x+loss s) z f ∧ stable s z ∧ ∃ i, f i = 0 := by
  obtain ⟨y,h,t,no⟩ := ht
  obtain ⟨u,hu⟩ := h.counts
  obtain ⟨z,k,tz⟩ := normal hs (x+loss s)
  obtain ⟨f,hf⟩ := k.counts
  refine ⟨f,z,hf,tz,?_⟩
  apply Classical.byContradiction
  intro all
  let g := fun i => f i - 1
  have e : f = g + one := by
    funext i
    have pos : f i ≠ 0 := fun h0 => all ⟨i,h0⟩
    simp [g,one]
    omega
  have gz (i : Site) : x i + incoming g i = z i + g i * deg s i := by
    have h0 := hf.balance i
    rw [e, shifted, add_at, one, Nat.add_mul, Nat.one_mul] at h0
    omega
  have ge : feasible s x g := by
    intro i
    rw [gz]
    have := tz i
    omega
  have le : feasible s (x + loss s) (u + one) := by
    intro i
    rw [shifted,hu.balance,add_at,one,Nat.add_mul,Nat.one_mul]
    have := t i
    omega
  have same : g = u := by
    funext i
    have lo := hu.least g ge i
    have hi := hf.least _ le i
    rw [e,add_at,add_at] at hi
    omega
  have zy : z = y := by
    funext i
    have hi := gz i
    rw [same,hu.balance] at hi
    omega
  subst z
  exact no (burns hs t ((h.lift (loss s)).cancel k tz))

-- If any outer site fired at least three times, all sites fired.
-- A site with count zero has received strictly less than its internal degree.
theorem small (f : Pile) (zero : ∃ i, f i = 0)
    (cap : ∀ i, f i = 0 → incoming f i < wt (edge i)) :
    f p ≤ 2 ∧ f q ≤ 2 ∧ f r ≤ 2 := by
  have ha := cap a
  have hb := cap b
  have hc := cap c
  have hp := cap p
  have hq := cap q
  have hr := cap r
  simp [incoming,wt,edge,row] at ha hb hc hp hq hr
  obtain ⟨i,hi⟩ := zero
  cases i <;> omega

theorem globalUpper (hs : 1 ≤ s) (ht : transient s x) : wt x ≤ 6*s+42 := by
  obtain ⟨f,z,h,t,zero⟩ := vanish hs ht
  have cap (i : Site) (e : f i = 0) : incoming f i < wt (edge i) := by
    have eq := h.balance i
    have sz := t i
    rw [e,Nat.zero_mul,add_at] at eq
    unfold deg at sz
    omega
  obtain ⟨hp,hq,hr⟩ := small f zero cap
  have ep := Nat.mul_le_mul_right s hp
  have eq := Nat.mul_le_mul_right s hq
  have er := Nat.mul_le_mul_right s hr
  have lim (i : Site) : x i + loss s i + incoming f i < deg s i + f i * deg s i := by
    rw [← add_at, h.balance]
    exact Nat.add_lt_add_right (t i) _
  have A := lim a
  have B := lim b
  have C := lim c
  have P := lim p
  have Q := lim q
  have R := lim r
  simp [deg,incoming,wt,edge,row,loss,Nat.mul_add] at A B C P Q R
  unfold wt
  omega

def GlobalMax (s T : Nat) :=
  (∃ x, transient s x ∧ wt x = T) ∧ ∀ x, transient s x → wt x ≤ T

def LocalMax (s L : Nat) :=
  (∃ i, transient s (stack i L)) ∧ ∀ i n, transient s (stack i n) → n ≤ L

theorem exactClasses (s : Nat) (hs : 1 ≤ s) :
    GlobalMax s (6*s+42) ∧ LocalMax s (2*s+26) := by
  refine ⟨⟨⟨mix s,mixed hs,?_⟩,fun _ => globalUpper hs⟩,⟨p,localLower hs⟩,localUpper hs⟩
  simp [mix,wt,row]
  omega

end Delay
