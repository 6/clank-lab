import Std

/- The alternating-interval induction for Toronto P18.
   Times are bounded by D.n. Signs are reversed by Bool.not.
   The block parameters a and b are the level and initial record.
   First prove the induction from Local. At the end derive Local
   from Trails, UnitStep and Bands and deduce returnTogether. -/
namespace Return
set_option maxHeartbeats 1200000
set_option autoImplicit false

theorem first (P : Nat → Prop) {hi : Nat} (he : ∃ i ≤ hi, P i) :
    ∃ i ≤ hi, P i ∧ ∀ j < i, ¬ P j := by
  induction hi with
  | zero =>
    obtain ⟨i,h,p⟩ := he
    exact ⟨i,h,p,fun j hj => by omega⟩
  | succ n ih =>
    by_cases q : ∃ i ≤ n, P i
    · obtain ⟨i,h,p,hp⟩ := ih q
      exact ⟨i,by omega,p,hp⟩
    obtain ⟨i,h,p⟩ := he
    exact ⟨i,h,p,fun j hj pj => q ⟨j,by omega,pj⟩⟩

theorem last (P : Nat → Prop) {hi : Nat} (he : ∃ i ≤ hi, P i) :
    ∃ i ≤ hi, P i ∧ ∀ j, i < j → j ≤ hi → ¬ P j := by
  induction hi with
  | zero =>
    obtain ⟨i,h,p⟩ := he
    exact ⟨i,h,p,fun j hj h' => by omega⟩
  | succ n ih =>
    by_cases p : P (n+1)
    · exact ⟨n+1,by omega,p,fun j hj h' => by omega⟩
    obtain ⟨k,h,q⟩ := he
    have kn : k ≤ n := by
      apply Classical.byContradiction; intro hu
      exact p (by rwa [show n+1=k by omega])
    obtain ⟨i,l,r,s⟩ := ih ⟨k,kn,q⟩
    refine ⟨i,by omega,r,fun j hj h' => ?_⟩
    by_cases g : j = n+1
    · rwa [g]
    exact s j hj (by omega)

structure Data where
  n : Nat
  z : Bool → Nat → Int
  head : Bool → Nat → Bool → Int
  recd : Bool → Nat → Bool → Int
  ok : Bool → Nat → Bool → Prop

variable (D : Data) (s : Bool) (i j : Nat) (a b r : Int)
def Arc : Prop := i < j ∧ D.z s i = a ∧ D.z s j = a ∧
  ∀ t, i < t → t < j → D.z s t ≠ a
def Up : Prop := ∃ t, i < t ∧ t < j ∧ r ≤ D.z s t
def Match : Prop := D.recd s i false = D.recd s i true
def Both : Prop := ∀ e, D.ok s i e
def Same : Prop := D.ok s i false ↔ D.ok s i true
def AtRec : Prop := ∀ e, D.recd s i e = r

structure Block : Prop where
  len : i ≤ j
  bound : j ≤ D.n
  start : D.z s i = a
  stop : D.z s j = a
  base : a ≤ b
  hd : ∀ t, i ≤ t → t ≤ j → D.z s t = a → ∀ e, D.head s t e = b
  init : Both D s i
  small : AtRec D s i b
  ready : ∀ p q, i ≤ p → q ≤ j → Arc D s p q a → Up D s p q b →
    ∀ e, D.recd s p e = b → D.ok s p e

def Good : Prop :=
  (∀ t, i ≤ t → t ≤ j → D.z s t = a → Match D s t) ∧
  (∀ p q, i ≤ p → q ≤ j → Arc D s p q a →
    Up D s p q (D.recd s p false) → Same D s p)

structure UnitStep (d : Data) : Prop where
  neg : ∀ s t, d.z (!s) t = -d.z s t
  step : ∀ s t, t < d.n → d.z s (t+1) = d.z s t + 1 ∨ d.z s (t+1) = d.z s t - 1

/-- Local geometric inputs. Times and Boolean walk indices are explicit.
    The record and head fields refer to the level at the indicated time.
    'ok' means the path from the root stays above or at this level. -/
structure Local (d : Data) : Prop extends UnitStep d where
  lower : ∀ s t, t ≤ d.n → ∀ e, d.head s t e ≤ d.recd s t e
  change : ∀ s i j a, j ≤ d.n → Arc d s i j a → ∀ e,
    d.recd s i e ≠ d.recd s j e →
    d.ok s i e ∧ d.ok s j e ∧ Up d s i j (d.recd s i e) ∧ Up d s i j (d.recd s j e)
  keep : ∀ s i j a, j ≤ d.n → Arc d s i j a → Up d s i j a →
    ∀ e, d.ok s i e → d.ok s j e
  -- From an a-visit with record r strictly above its head, follow
  -- either time direction without revisiting a, up to any r.
  transfer : ∀ s i j a r, i ≤ d.n → j ≤ d.n → d.z s i = a → d.z s j = r →
    (∀ t, min i j < t → t < max i j → d.z s t ≠ a) →
    ∀ e, d.head s i e < r → d.recd s i e = r →
    d.head (!s) j e = -a ∧
    ((∀ t, min i j < t → t < max i j → d.z s t ≠ r) →
      (d.ok s i e → d.ok (!s) j e ∧ d.recd (!s) j e = -a) ∧
      (¬d.ok s i e → -a < d.recd (!s) j e))
  -- At the final depth comparison, a last simultaneous departure
  -- from the central a-class towards k rules out separated endpoints.
  separate : ∀ s p q t a k, q ≤ t → t ≤ d.n → Arc d s p q a → Up d s p q k →
    Both d s p → (∀ e, d.recd s p e < k) → d.z s t = a → Both d s t →
    ∀ e, d.head s t e < k → d.recd s t e = k → d.recd s t (!e) < k →
    (∀ u, p < u → u ≤ t → d.z s u = a → k ≤ d.recd s u e) → False

variable {D s i j a b r}

theorem crossing (L : UnitStep D) {q t : Nat} (ht : t ≤ D.n)
    (htq : q < t) (hl : D.z s q < r) (hu : r ≤ D.z s t) :
    ∃ u, q < u ∧ u ≤ t ∧ D.z s u = r := by
  obtain ⟨u,ut,⟨qu,ur⟩,h⟩ := first (fun x => q < x ∧ r ≤ D.z s x)
    (hi := t) ⟨t,by omega,htq,hu⟩
  refine ⟨u,qu,ut,?_⟩
  have lo := h (u-1) (by omega)
  have z := L.step s (u-1) (by omega)
  rw [show u-1+1=u by omega] at z
  by_cases hn : u-1 = q
  · rw [hn] at z; omega
  omega

theorem reach (L : UnitStep D) {p q : Nat} (hq : q ≤ D.n)
    (arc : Arc D s p q a) (ar : a < r) (up : Up D s p q r) :
    ∃ u, p < u ∧ u < q ∧ D.z s u = r := by
  obtain ⟨t,pt,tq,h⟩ := up
  obtain ⟨u,pu,ut,ur⟩ := crossing L (by omega : t ≤ D.n) pt (by rw [arc.2.1]; omega) h
  exact ⟨u,pu,by omega,ur⟩

theorem nextArc {p t : Nat} (hp : D.z s p = a) (ht : D.z s t = a) (pt : p < t) :
    ∃ q, q ≤ t ∧ Arc D s p q a := by
  obtain ⟨q,qt,⟨pq,qa⟩,h⟩ := first (fun x => p < x ∧ D.z s x = a)
    (hi := t) ⟨t,by omega,pt,ht⟩
  exact ⟨q,qt,pq,hp,qa,fun x xp xq xh => h x xq ⟨xp,xh⟩⟩

theorem prevArc {p t : Nat} (hp : D.z s p = a) (ht : D.z s t = a) (pt : p < t) :
    ∃ q, p ≤ q ∧ Arc D s q t a := by
  obtain ⟨q,qt,⟨pq,qa,q'⟩,h⟩ := last (fun x => p ≤ x ∧ D.z s x = a ∧ x < t)
    (hi := t) ⟨p,by omega,by omega,hp,pt⟩
  exact ⟨q,pq,q',qa,ht,fun x xp xq xh => h x xp (by omega) ⟨by omega,xh,xq⟩⟩

theorem matchValue {e : Bool} (m : Match D s i) : D.recd s i e = D.recd s i false := by
  cases e
  · rfl
  · exact m.symm

theorem status {e : Bool} (h : Same D s i) (eok : D.ok s i e) : Both D s i := by
  cases e <;> intro f <;> cases f <;> first | exact eok | exact h.mp eok | exact h.mpr eok

theorem bothAfter (L : Local D) {p q : Nat} (hq : q ≤ D.n)
    (arc : Arc D s p q a) (m : Match D s p)
    (same : Up D s p q (D.recd s p false) → Same D s p)
    (lower : a ≤ D.recd s p false) {e : Bool}
    (h : D.recd s p e ≠ D.recd s q e) :
    Both D s q ∧ Up D s p q (D.recd s q e) := by
  obtain ⟨pe,_,up,up'⟩ := L.change s p q a hq arc e h
  rw [matchValue m] at up
  have qa : Up D s p q a := by
    obtain ⟨u,pu,uq,r⟩ := up
    exact ⟨u,pu,uq,by omega⟩
  exact ⟨fun f => L.keep s p q a hq arc qa f (status (same up) pe f), up'⟩

/-- No failure of matching can come first if all mixed excursions
    reaching the shared record have been excluded up through that step. -/
theorem matchStep (L : Local D) (B : Block D s i j a b)
    {p t : Nat} (ip : i ≤ p) (tj : t ≤ j) (arc : Arc D s p t a)
    (bef : ∀ u, i ≤ u → u < t → D.z s u = a → Match D s u)
    (prior : ∀ u v, i ≤ u → v ≤ t → Arc D s u v a →
      Up D s u v (D.recd s u false) → Same D s u) : Match D s t := by
  have pt := arc.1
  have tn := Nat.le_trans tj B.bound
  have m := bef p ip pt arc.2.1
  apply Classical.byContradiction
  intro fail
  unfold Match at fail
  have both : Both D s t := by
    have lb := L.lower s p (by omega) false
    rw [B.hd p ip (by omega) arc.2.1 false] at lb
    have ba := B.base
    by_cases h : D.recd s p false = D.recd s t false
    · have h' : D.recd s p true ≠ D.recd s t true := by
        unfold Match at m; omega
      exact (bothAfter L tn arc m (prior p t ip (by omega) arc) (by omega) h').1
    exact (bothAfter L tn arc m (prior p t ip (by omega) arc) (by omega) h).1
  have ex : ∃ e, D.recd s t (!e) < D.recd s t e := by
    by_cases h : D.recd s t true < D.recd s t false
    · exact ⟨false,h⟩
    exact ⟨true,show D.recd s t false < D.recd s t true by omega⟩
  obtain ⟨e,ne⟩ := ex
  let k := D.recd s t e
  have bk : b < k := by
    have h := L.lower s t tn (!e)
    rw [B.hd t (by omega) tj arc.2.2.1 (!e)] at h
    unfold k; omega
  obtain ⟨u,ut,⟨iu,ua,below⟩,final⟩ := last
    (fun x => i ≤ x ∧ D.z s x = a ∧ D.recd s x e < k)
    (hi := t) ⟨i,by omega,Nat.le_refl _,B.start,by rw [B.small e];exact bk⟩
  have lt : u < t := by
    change D.recd s u e < D.recd s t e at below
    by_cases h : u=t
    · rw [h] at below; omega
    omega
  have gone : ∀ x, u < x → x ≤ t → D.z s x = a → k ≤ D.recd s x e := by
    intro x ux xt xa
    have f := final x ux xt
    exact Int.le_of_not_gt (fun h => f ⟨by omega,xa,h⟩)
  obtain ⟨v,vt,uv⟩ := nextArc ua arc.2.2.1 lt
  have high := gone v uv.1 vt uv.2.2.1
  obtain ⟨ok,_,_,reached⟩ := L.change s u v a (by omega) uv e (by omega)
  have up : Up D s u v k := by
    obtain ⟨w,lw,wh,high'⟩ := reached
    exact ⟨w,lw,wh,by omega⟩
  have old := bef u iu lt ua
  have low : ∀ f, D.recd s u f < k := by
    intro f
    rwa [matchValue (e:=f) old, ← matchValue (e:=e) old]
  have start : Both D s u := by
    refine status (prior u v iu vt uv ?_) ok
    obtain ⟨x,ux,xv,h⟩ := up
    have h' := low false
    exact ⟨x,ux,xv,by omega⟩
  exact L.separate s u v t a k vt tn uv up start low arc.2.2.1 both e
    (by rw [B.hd t (by omega) tj arc.2.2.1 e];exact bk) rfl ne gone

theorem oppositeBlock (L : Local D) (B : Block D s i j a b)
    {x y p q l u : Nat} (ix : i ≤ x) (xy : Arc D s x y a)
    (yp : y ≤ p) (pq : Arc D s p q a) (qj : q ≤ j)
    (br : b < r) (run : ∀ v, y ≤ v → v ≤ p → D.z s v = a → AtRec D s v r)
    (start : Both D s y)
    (xl : x < l) (ly : l < y) (lr : D.z s l = r)
    (pu : p < u) (uq : u < q) (ur : D.z s u = r)
    (left : ∀ v, l < v → v < y → D.z s v ≠ r)
    (_right : ∀ v, p < v → v < u → D.z s v ≠ r) :
    Block D (!s) l u (-r) (-a) := by
  have jn := B.bound
  have ar := Int.lt_of_le_of_lt B.base br
  have ya := xy.2.2.1
  have pa := pq.2.1
  have inner : ∀ t, l ≤ t → t ≤ u → D.z s t = a → y ≤ t ∧ t ≤ p := by
    intro t lt tu ta
    constructor
    · apply Classical.byContradiction; intro h
      exact xy.2.2.2 t (by omega) (by omega) ta
    apply Classical.byContradiction; intro h
    exact pq.2.2.2 t (by omega) (by omega) ta
  have move : ∀ v t, l ≤ v → v ≤ u → D.z s v = a →
      l ≤ t → t ≤ u → D.z s t = r →
      (∀ z, min v t < z → z < max v t → D.z s z ≠ a) →
      ∀ e, D.head (!s) t e = -a ∧
      ((∀ z, min v t < z → z < max v t → D.z s z ≠ r) →
       (D.ok s v e → D.ok (!s) t e ∧ D.recd (!s) t e = -a) ∧
       (¬ D.ok s v e → -a < D.recd (!s) t e)) := by
    intro v t lv vu va lt tu tr nv e
    obtain ⟨yv,vp⟩ := inner v lv vu va
    exact L.transfer s v t a r (by omega) (by omega) va tr nv e
      (by rw [B.hd v (by omega) (by omega) va e];exact br) (run v yv vp va e)
  have ini : ∀ e, D.ok (!s) l e ∧ D.recd (!s) l e = -a := by
    intro e
    have h := move y l (by omega) (by omega) ya (by omega) (by omega) lr
      (fun z g k => xy.2.2.2 z (by omega) (by omega)) e
    exact (h.2 (fun z g k => left z (by omega) (by omega))).1 (start e)
  refine ⟨by omega,by omega,by rw [L.neg,lr],by rw [L.neg,ur],by omega,
    ?_,fun e => (ini e).1,fun e => (ini e).2,?_⟩
  · intro t lt tu h e
    rw [L.neg] at h
    have tr : D.z s t = r := by omega
    by_cases hy : t ≤ y
    · exact (move y t (by omega) (by omega) ya lt tu tr
        (fun z g k => xy.2.2.2 z (by omega) (by omega)) e).1
    obtain ⟨v,vt,⟨yv,va⟩,hv⟩ := last (fun w => y ≤ w ∧ D.z s w = a)
      (hi:=t) ⟨y,by omega,by omega,ya⟩
    exact (move v t (by omega) (by omega) va lt tu tr
      (fun z g k hh => hv z (by omega) (by omega) ⟨by omega,hh⟩) e).1
  intro c d lc du arc up e he
  obtain ⟨t,ct,td,h⟩ := reach L.toUnitStep (by omega : d ≤ D.n) arc (by omega : -r < -a) up
  rw [L.neg] at h
  have ca := arc.2.1
  rw [L.neg] at ca
  have ta : D.z s t = a := by omega
  obtain ⟨v,vt,⟨cv,va⟩,hv⟩ := first (fun w => c < w ∧ D.z s w = a)
    (hi:=t) ⟨t,by omega,ct,ta⟩
  have hh := (move v c (by omega) (by omega) va lc (by omega) (by omega)
    (fun z g k hz => hv z (by omega) ⟨by omega,hz⟩) e).2
    (fun z g k hz => arc.2.2.2 z (by omega) (by omega) (by rw [L.neg,hz]))
  by_cases ok : D.ok s v e
  · exact (hh.1 ok).1
  have hgt := hh.2 ok
  omega

theorem mixedStep (L : Local D) (B : Block D s i j a b)
    (ind : ∀ (sign : Bool) (l u : Nat) (lo hi : Int), u-l < j-i →
      Block D sign l u lo hi → Good D sign l u lo)
    {p q : Nat} (ip : i ≤ p) (qj : q ≤ j) (pq : Arc D s p q a)
    (bef : ∀ u, i ≤ u → u < q → D.z s u = a → Match D s u)
    (prior : ∀ u v, i ≤ u → v < q → Arc D s u v a →
      Up D s u v (D.recd s u false) → Same D s u)
    (up : Up D s p q (D.recd s p false)) : Same D s p := by
  let r := D.recd s p false
  have jn := B.bound
  have pa := pq.2.1
  have lt := pq.1
  have mr : AtRec D s p r := fun _ => matchValue (bef p ip lt pa)
  have rb : b ≤ r := by
    have h := L.lower s p (by omega) false
    rw [B.hd p ip (by omega) pa] at h
    exact h
  by_cases eq : b = r
  · have both : Both D s p := by
      exact fun e => B.ready p q ip qj pq (by rwa [eq]) e ((mr e).trans eq.symm)
    exact ⟨fun _ => both true,fun _ => both false⟩
  have br : b < r := by omega
  have ar := Int.lt_of_le_of_lt B.base br
  obtain ⟨x,xp,⟨ix,xa,nxr⟩,hx⟩ := last
    (fun w => i ≤ w ∧ D.z s w = a ∧ D.recd s w false ≠ r)
    (hi:=p) ⟨i,ip,by omega,B.start,by rw [B.small false];exact eq⟩
  have xp' : x < p := by
    by_cases h : x = p
    · exact False.elim (nxr (by rw [h]))
    omega
  obtain ⟨y,yp,xy⟩ := nextArc xa pa xp'
  have xlt := xy.1
  have run : ∀ t, y ≤ t → t ≤ p → D.z s t = a → AtRec D s t r := by
    intro t yt tp ta e
    have ne := hx t (by omega) tp
    have et : D.recd s t false = r := Classical.byContradiction fun hn =>
      ne ⟨by omega,ta,hn⟩
    exact (matchValue (bef t (by omega) (by omega) ta)).trans et
  have yr := run y (by omega) yp xy.2.2.1 false
  have neq : D.recd s x false ≠ D.recd s y false := by rw [yr];exact nxr
  have low := L.lower s x (by omega) false
  rw [B.hd x ix (by omega) xa] at low
  obtain ⟨start,more⟩ := bothAfter L (by omega) xy (bef x ix (by omega) xa)
    (prior x y ix (by omega) xy) (Int.le_trans B.base low) neq
  rw [yr] at more
  obtain ⟨w,xw,wy,wr⟩ := reach L.toUnitStep (by omega) xy ar more
  obtain ⟨l,ly,⟨xl,ly',lr⟩,left⟩ := last (fun z => x < z ∧ z < y ∧ D.z s z = r)
    (hi:=y) ⟨w,by omega,xw,wy,wr⟩
  obtain ⟨t,pt,tq,tr⟩ := reach L.toUnitStep (by omega) pq ar up
  obtain ⟨u,ut,⟨pu,ur⟩,right⟩ := first (fun z => p < z ∧ D.z s z = r)
    (hi:=t) ⟨t,by omega,pt,tr⟩
  have lastL : ∀ v, l < v → v < y → D.z s v ≠ r := fun v lv vy vr =>
    left v lv (by omega) ⟨by omega,vy,vr⟩
  have firstU : ∀ v, p < v → v < u → D.z s v ≠ r := fun v pv vu vr =>
    right v vu ⟨pv,vr⟩
  have child := oppositeBlock L B ix xy yp pq qj br run start xl ly' lr pu
    (by omega) ur lastL firstU
  have endmatch := (ind (!s) l u (-r) (-a) (by omega) child).1 u (by omega)
    (by omega) child.stop
  have move := fun e => (L.transfer s p u a r (by omega) (by omega) pa ur
    (fun z g k => pq.2.2.2 z (by omega) (by omega)) e
    (by rw [B.hd p ip (by omega) pa];exact br) (mr e)).2
      (fun z g k => firstU z (by omega) (by omega))
  unfold Match at endmatch
  constructor
  · intro hf
    apply Classical.byContradiction; intro nt
    have h := ((move false).1 hf).2
    have h' := (move true).2 nt
    omega
  intro ht
  apply Classical.byContradiction; intro nf
  have h := ((move true).1 ht).2
  have h' := (move false).2 nf
  omega

theorem blockInduction (L : Local D) (B : Block D s i j a b) : Good D s i j a := by
  suffices claim : ∀ n, ∀ (s : Bool) (i j : Nat) (a b : Int), j-i = n →
      Block D s i j a b → Good D s i j a by
    exact claim (j-i) s i j a b rfl B
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro sign x y lo hi hn bloc
    have descend : ∀ (s : Bool) (i j : Nat) (a b : Int), j-i < y-x →
        Block D s i j a b → Good D s i j a :=
      fun s i j a b lt B => ih (j-i) (by omega) s i j a b rfl B
    have iterate : ∀ t ≤ y,
        (x ≤ t → D.z sign t = lo → Match D sign t) ∧
        (∀ p, x ≤ p → Arc D sign p t lo →
          Up D sign p t (D.recd sign p false) → Same D sign p) := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t prev =>
        intro ty
        have bef : ∀ w, x ≤ w → w < t → D.z sign w = lo → Match D sign w :=
          fun w wx wt => (prev w wt (by omega)).1 wx
        have prior : ∀ p q, x ≤ p → q < t → Arc D sign p q lo →
            Up D sign p q (D.recd sign p false) → Same D sign p :=
          fun p q xp qt => (prev q qt (by omega)).2 p xp
        have here : ∀ p, x ≤ p → Arc D sign p t lo →
            Up D sign p t (D.recd sign p false) → Same D sign p :=
          fun p xp arc => mixedStep L bloc descend xp ty arc bef prior
        refine ⟨?_,here⟩
        intro xt tz
        by_cases eq : x = t
        · rw [←eq]
          exact (bloc.small false).trans (bloc.small true).symm
        obtain ⟨p,xp,pt⟩ := prevArc bloc.start tz (by omega)
        apply matchStep L bloc xp ty pt bef
        intro u v xu vt
        by_cases eq : v=t
        · rw [eq]; exact here u xu
        exact prior u v xu (by omega)
    exact ⟨fun t h h' => (iterate t h').1 h,fun p q h h' => (iterate q h').2 p h⟩

/-- If the root is at the initial level, and a return is detected
    by the record taking the base value, then returns coincide. -/
theorem simultaneous (L : Local D)
    (h0 : D.z s 0 = a) (hn : D.z s D.n = a)
    (root : ∀ t, t ≤ D.n → D.z s t = a → ∀ e, D.head s t e = a)
    (start : Both D s 0) (init : AtRec D s 0 a)
    (back : ∀ t, t ≤ D.n → D.z s t = a → ∀ e, D.recd s t e = a → D.ok s t e) :
    D.recd s D.n false = a ↔ D.recd s D.n true = a := by
  have B : Block D s 0 D.n a a :=
    ⟨by omega,by omega,h0,hn,by omega,fun t _ h => root t h,start,init,
     fun p q _ qn arc _ => back p (Nat.le_trans (Nat.le_of_lt arc.1) qn) arc.2.1⟩
  have m := (blockInduction L B).1 D.n (by omega) (by omega) hn
  unfold Match at m
  rw [m]

#print axioms blockInduction
#print axioms simultaneous
end Return

/- Local check of the transfer across levels. Paths from the starting
   vertex have values X and Y and lengths n and m in edges. The two
   time positions have levels a and r. Both representations below
   use the original heights, including for the descending sign. -/
namespace Transfer
set_option maxHeartbeats 900000
set_option autoImplicit false

structure UpRecord (X : Nat → Int) (n : Nat) (a r h : Int) (inside : Prop) where
  f : Nat
  g : Nat
  w : Nat
  wl : w ≤ f
  headHit : X w = h
  endX : X n = a
  fl : f ≤ n
  gl : g ≤ n
  first : X f = a
  pre : ∀ d, d < f → a < X d
  maxHead : ∀ d, d ≤ f → X d ≤ h
  hit : X g = r
  valid : ∀ d, d ≤ g → a ≤ X d
  maxRec : ∀ d, d ≤ n → (∀ t, t ≤ d → a ≤ X t) → X d ≤ r
  inn : inside ↔ ∀ d, d ≤ n → a ≤ X d

structure DownRecord (Y : Nat → Int) (m : Nat) (r lo h : Int) (inside : Prop) where
  f : Nat
  g : Nat
  w : Nat
  fl : f ≤ m
  gl : g ≤ m
  wl : w ≤ f
  first : Y f = r
  pre : ∀ d, d < f → Y d < r
  minHead : ∀ d, d ≤ f → h ≤ Y d
  headHit : Y w = h
  hit : Y g = lo
  valid : ∀ d, d ≤ g → Y d ≤ r
  minRec : ∀ d, d ≤ m → (∀ t, t ≤ d → Y t ≤ r) → lo ≤ Y d
  inn : inside ↔ ∀ d, d ≤ m → Y d ≤ r

/- c is the depth of the last common ancestor. Both suffixes lie on
   the walk segment, which goes from a to r without revisiting a.
   Thus the suffix of X never sees a before its endpoint. If the
   segment avoids r internally (tight), the suffixes also stay ≤ r. -/
structure Fork (X Y : Nat → Int) (n m : Nat) (a r : Int) (tight : Prop) where
  c : Nat
  cn : c ≤ n
  cm : c ≤ m
  common : ∀ d, d ≤ c → X d = Y d
  sx : ∀ d, c ≤ d → d < n → a < X d
  sy : ∀ d, c ≤ d → d ≤ m → a ≤ Y d
  ty' : tight → ∀ d, c ≤ d → d ≤ m → Y d ≤ r

variable {X Y : Nat → Int} {n m : Nat} {a r h lo h' : Int} {ix iy tight : Prop}

theorem transfer (U : UpRecord X n a r h ix) (V : DownRecord Y m r lo h' iy)
    (W : Fork X Y n m a r tight) (hr : h < r) :
    h' = a ∧ (tight → (ix → iy ∧ lo = a) ∧ (¬ ix → lo < a)) := by
  have fg : U.f < U.g := by
    apply Classical.byContradiction; intro bad
    have h := U.maxHead U.g (by omega)
    rw [U.hit] at h; omega
  have gn := U.gl
  have fm := V.fl
  have cn := W.cn
  have cm := W.cm
  have fc : U.f < W.c := by
    apply Classical.byContradiction; intro bad
    have h := W.sx U.f (by omega) (by omega)
    rw [U.first] at h; omega
  have uf : U.f < V.f := by
    apply Classical.byContradiction; intro bad
    have h := U.maxHead V.f (by omega)
    rw [W.common V.f (by omega), V.first] at h; omega
  have yf : Y U.f = a := by rw [← W.common U.f (by omega), U.first]
  have low : ∀ d, d ≤ V.f → a ≤ Y d := by
    intro d ld
    by_cases cd : W.c ≤ d
    · exact W.sy d cd (by omega)
    rw [←W.common d (by omega)]
    apply U.valid
    apply Classical.byContradiction; intro bad
    have h := V.pre U.g (by omega)
    rw [←W.common U.g (by omega),U.hit] at h; omega
  have head : h' = a := by
    have h1 := V.minHead U.f (by omega)
    have h2 := low V.w V.wl
    rw [V.headHit] at h2
    omega
  refine ⟨head,fun ht => ⟨?_,?_⟩⟩
  · intro inside
    have all := U.inn.mp inside
    have up : ∀ d, d ≤ m → Y d ≤ r := by
      intro d dm
      by_cases cd : W.c ≤ d
      · exact W.ty' ht d cd dm
      rw [←W.common d (by omega)]
      exact U.maxRec d (by omega) (fun t td => all t (by omega))
    refine ⟨V.inn.mpr up,?_⟩
    have la := V.minRec U.f (by omega) fun t td => up t (by omega)
    have gc := V.gl
    have ag : a ≤ Y V.g := by
      by_cases cd : W.c ≤ V.g
      · exact W.sy V.g cd gc
      rw [←W.common V.g (by omega)]
      exact all V.g (by omega)
    rw [V.hit] at ag
    omega
  intro outside
  obtain ⟨q,qn,loq⟩ : ∃ q, q ≤ n ∧ X q < a := by
    apply Classical.byContradiction; intro neg
    exact outside (U.inn.mpr fun d dn => Int.le_of_not_gt (fun l => neg ⟨d,dn,l⟩))
  have qc : q < W.c := by
    apply Classical.byContradiction; intro bad
    by_cases eq : q = n
    · rw [eq,U.endX] at loq; omega
    have h := W.sx q (by omega) (by omega)
    omega
  have ex : ∃ k, k ≤ q ∧ X k < a ∧ ∀ t, t < k → a ≤ X t := by
    suffices rising : ∀ n, (∃ i, i ≤ n ∧ X i < a) →
        ∃ k, k ≤ n ∧ X k < a ∧ ∀ t, t < k → a ≤ X t by
      exact rising q ⟨q,by omega,loq⟩
    intro z
    induction z with
    | zero =>
      rintro ⟨t,h,l⟩
      exact ⟨t,h,l,fun s st => by omega⟩
    | succ z ih =>
      rintro ⟨t,h,l⟩
      by_cases e : ∃ i, i ≤ z ∧ X i < a
      · obtain ⟨k,h1,h2,h3⟩ := ih e
        exact ⟨k,by omega,h2,h3⟩
      exact ⟨t,h,l,fun s st => Int.le_of_not_gt (fun lt => e ⟨s,by omega,lt⟩)⟩
  obtain ⟨k,kq,bad,good⟩ := ex
  have ll := V.minRec k (by omega) (by
    intro t tk
    rw [← W.common t (by omega)]
    by_cases eq : t=k
    · rw [eq]; have ax := U.maxHead U.f (by omega); rw [U.first] at ax; omega
    exact U.maxRec t (by omega) (fun w wt => good w (by omega)))
  rw [← W.common k (by omega)] at ll; omega

#print axioms transfer
end Transfer

/- The same-level case. The two suffixes from the last common
   ancestor lie on an excursion. A height above a on either suffix
   forces the excursion to be positive and to reach that height. -/
namespace Transfer
set_option autoImplicit false
variable {X Y : Nat → Int} {n m : Nat} {a r h r' h' : Int} {ix iy : Prop}
  {up : Int → Prop}

structure SameLevel (X Y : Nat → Int) (n m : Nat) (a : Int) (up : Int → Prop) where
  c : Nat
  cn : c ≤ n
  cm : c ≤ m
  common : ∀ d, d ≤ c → X d = Y d
  sx : up a → ∀ d, c ≤ d → d ≤ n → a ≤ X d
  sy : up a → ∀ d, c ≤ d → d ≤ m → a ≤ Y d
  wx : ∀ d, c ≤ d → d ≤ n → a < X d → up (X d)
  wy : ∀ d, c ≤ d → d ≤ m → a < Y d → up (Y d)

theorem keep (U : UpRecord X n a r h ix) (V : UpRecord Y m a r' h' iy)
    (W : SameLevel X Y n m a up) (pos : up a) (i : ix) : iy := by
  apply V.inn.mpr
  intro d dm
  by_cases h : W.c ≤ d
  · exact W.sy pos d h dm
  rw [←W.common d (by omega)]
  exact U.inn.mp i d (Nat.le_trans (by omega) W.cn)

theorem higher (U : UpRecord X n a r h ix) (V : UpRecord Y m a r' h' iy)
    (W : SameLevel X Y n m a up) (down : ∀ x y, x ≤ y → up y → up x)
    (lt : r' < r) : ix ∧ iy ∧ up r ∧ up r' := by
  have gc : W.c < U.g := by
    apply Classical.byContradiction
    intro bad
    have v := V.maxRec U.g (Nat.le_trans (by omega) W.cm) (by
      intro t tg
      rw [←W.common t (by omega)]
      exact U.valid t tg)
    rw [←W.common U.g (by omega),U.hit] at v
    omega
  have le := V.valid V.g (Nat.le_refl _)
  rw [V.hit] at le
  have go := W.wx U.g (by omega) U.gl (by rw [U.hit]; omega)
  rw [U.hit] at go
  have pos := down a r (by omega) go
  have i : ix := by
    apply U.inn.mpr
    intro d dn
    by_cases cd : W.c ≤ d
    · exact W.sx pos d cd dn
    exact U.valid d (by omega)
  exact ⟨i,keep U V W pos i,go,down r' r (by omega) go⟩

theorem change (U : UpRecord X n a r h ix) (V : UpRecord Y m a r' h' iy)
    (W : SameLevel X Y n m a up) (down : ∀ x y, x ≤ y → up y → up x)
    (ne : r ≠ r') : ix ∧ iy ∧ up r ∧ up r' := by
  by_cases h : r' < r
  · exact higher U V W down h
  have rev : SameLevel Y X m n a up :=
    ⟨W.c,W.cm,W.cn,fun d h => (W.common d h).symm,W.sy,W.sx,W.wy,W.wx⟩
  obtain ⟨i,j,x,y⟩ := higher V U rev down (by omega)
  exact ⟨j,i,y,x⟩

#print axioms keep
#print axioms change
end Transfer

namespace Return
open Transfer
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {D : Data} {s : Bool} {i j t : Nat} {a k : Int} {e : Bool}

def Avoid (D : Data) (s : Bool) (i j : Nat) (a : Int) : Prop :=
  ∀ u, min i j < u → u < max i j → D.z s u ≠ a

theorem oneSide (S : UnitStep D) (hi : i ≤ D.n) (hj : j ≤ D.n)
    (no : Avoid D s i j a)
    (hit : ∃ w, min i j ≤ w ∧ w ≤ max i j ∧ a < D.z s w)
    (lt : min i j ≤ t) (gt : t ≤ max i j) : a ≤ D.z s t := by
  obtain ⟨w,wl,wr,hw⟩ := hit
  apply Classical.byContradiction; intro h
  by_cases tw : t < w
  · obtain ⟨u,tu,uw,ua⟩ := crossing S (by omega : w ≤ D.n) tw
      (by omega : D.z s t < a) (by omega)
    have uw' : u ≠ w := by intro eq; rw [eq] at ua; omega
    exact no u (by omega) (by omega) ua
  have negw := S.neg s w
  have negt := S.neg s t
  have wt : w < t := by
    by_cases x : w = t
    · rw [x] at hw
      omega
    omega
  obtain ⟨u,wu,ut,ua⟩ := crossing S (by omega : t ≤ D.n) wt
    (by omega : D.z (!s) w < -a) (by omega)
  rw [S.neg] at ua
  have ut' : u ≠ t := by intro eq; rw [eq] at ua; omega
  exact no u (by omega) (by omega) (by omega)

/-- Height traces of the paths from the starting vertex. In 'split'
    take c to be the distance to the last common ancestor. Every point
    of each suffix lies on the walk between i and j. A point strictly
    before an endpoint on its own path must be seen at a different time. -/
structure Trails (D : Data) : Type where
  len : Nat → Bool → Nat
  path : Bool → Nat → Bool → Nat → Int
  start : ∀ s i e, path s i e 0 = D.z s 0
  neg : ∀ s i e d, path (!s) i e d = -path s i e d
  skip : ∀ s i, i ≤ D.n → D.z s 0 < D.z s i → ∀ e,
    D.head s i e = D.z s i ∧ D.recd s i e = D.z s i ∧ ¬D.ok s i e
  recs : ∀ s i, i ≤ D.n → D.z s i ≤ D.z s 0 → ∀ e,
    UpRecord (path s i e) (len i e) (D.z s i) (D.recd s i e) (D.head s i e) (D.ok s i e)
  split : ∀ s i j, i ≤ D.n → j ≤ D.n → ∀ e, ∃ c, c ≤ len i e ∧ c ≤ len j e ∧
    (∀ d, d ≤ c → path s i e d = path s j e d) ∧
    (∀ d, c ≤ d → d ≤ len i e → ∃ w, min i j ≤ w ∧ w ≤ max i j ∧
      path s i e d = D.z s w ∧ (d < len i e → w ≠ i)) ∧
    (∀ d, c ≤ d → d ≤ len j e → ∃ w, min i j ≤ w ∧ w ≤ max i j ∧
      path s j e d = D.z s w ∧ (d < len j e → w ≠ j))

theorem levelBounds (T : Trails D) (hi : i ≤ D.n) (s e : Bool) :
    D.z s i ≤ D.head s i e ∧ D.head s i e ≤ D.recd s i e ∧
    D.z s 0 ≤ D.head s i e := by
  by_cases u : D.z s i ≤ D.z s 0
  · let A := T.recs s i hi u e
    have l := A.maxHead 0 (by omega)
    rw [T.start] at l
    have h := A.maxRec A.w (Nat.le_trans A.wl A.fl) (by
      intro d dw
      have wf := A.wl
      by_cases eq : d=A.f
      · rw [eq,A.first]; omega
      exact Int.le_of_lt (A.pre d (by omega)))
    rw [A.headHit] at h
    omega
  obtain ⟨h,r,_⟩ := T.skip s i hi (by omega) e
  omega

theorem sameArc (T : Trails D) (S : UnitStep D) (hj : j ≤ D.n) (A : Arc D s i j a)
    (e : Bool) : Nonempty (SameLevel (T.path s i e) (T.path s j e)
        (T.len i e) (T.len j e) a (Up D s i j)) := by
  obtain ⟨ij,ia,ja,no⟩ := A
  obtain ⟨c,ci,cj,common,x,y⟩ := T.split s i j (by omega) hj e
  have pos : Up D s i j a → ∀ t, min i j ≤ t → t ≤ max i j → a ≤ D.z s t := by
    rintro ⟨w,l,r,h⟩ t lt gt
    exact oneSide S (by omega) hj (fun v xv vy => no v (by omega) (by omega))
      ⟨w,by omega,by omega,by have := no w l r; omega⟩ lt gt
  have attained : ∀ t, min i j ≤ t → t ≤ max i j → a < D.z s t → Up D s i j (D.z s t) := by
    intro t l r h
    have li : t ≠ i := by intro eq; rw [eq] at h; omega
    have rj : t ≠ j := by intro eq; rw [eq] at h; omega
    exact ⟨t,by omega,by omega,by omega⟩
  refine ⟨c,ci,cj,common,?_,?_,?_,?_⟩
  · intro p d l r
    obtain ⟨w,wl,wr,h,_⟩ := x d l r
    rw [h]; exact pos p w wl wr
  · intro p d l r
    obtain ⟨w,wl,wr,h,_⟩ := y d l r
    rw [h]; exact pos p w wl wr
  · intro d l r
    obtain ⟨w,wl,wr,h,_⟩ := x d l r
    rw [h]; exact attained w wl wr
  · intro d l r
    obtain ⟨w,wl,wr,h,_⟩ := y d l r
    rw [h]; exact attained w wl wr

theorem crossArc (T : Trails D) (S : UnitStep D) (hi : i ≤ D.n) (hj : j ≤ D.n)
    (ia : D.z s i = a) (jk : D.z s j = k) (ak : a < k)
    (no : Avoid D s i j a) (e : Bool) :
    Nonempty (Fork (T.path s i e) (T.path s j e) (T.len i e) (T.len j e)
      a k (Avoid D s i j k)) := by
  obtain ⟨c,ci,cj,common,x,y⟩ := T.split s i j hi hj e
  have low : ∀ t, min i j ≤ t → t ≤ max i j → a ≤ D.z s t :=
    fun t lt gt => oneSide S hi hj no ⟨j,by omega,by omega,by omega⟩ lt gt
  refine ⟨c,ci,cj,common,?_,?_,?_⟩
  · intro d l r
    obtain ⟨w,wl,wr,h,ne⟩ := x d l (by omega)
    have hh := low w wl wr
    have ni := ne r
    by_cases wj : w = j
    · rw [wj,jk] at h
      omega
    have := no w (by omega) (by omega)
    omega
  · intro d l r
    obtain ⟨w,wl,wr,h,_⟩ := y d l r
    rw [h]; exact low w wl wr
  intro nk d l r
  obtain ⟨w,wl,wr,h,_⟩ := y d l r
  have n : Avoid D (!s) i j (-k) := by
    intro u lu gu
    rw [S.neg]
    have := nk u lu gu
    omega
  have up := oneSide S hi hj n ⟨i,by omega,by omega,by rw [S.neg]; omega⟩ wl wr
  rw [S.neg] at up
  omega

theorem reverseRecord (T : Trails D) (S : UnitStep D) (hj : j ≤ D.n)
    (jk : D.z s j = k) (rk : D.z s 0 ≤ k) (e : Bool) :
    Nonempty (DownRecord (T.path s j e) (T.len j e) k (-D.recd (!s) j e)
      (-D.head (!s) j e) (D.ok (!s) j e)) := by
  let U := T.recs (!s) j hj (by rw [S.neg,S.neg];omega) e
  have negj := S.neg s j
  refine ⟨U.f,U.g,U.w,U.fl,U.gl,U.wl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have f := U.first; rw [T.neg] at f; omega
  · intro d l; have f := U.pre d l; rw [T.neg] at f; omega
  · intro d l; have f := U.maxHead d l; rw [T.neg] at f; omega
  · have f := U.headHit; rw [T.neg] at f; omega
  · have f := U.hit; rw [T.neg] at f; omega
  · intro d l; have f := U.valid d l; rw [T.neg] at f; omega
  · intro d l hl
    have f := U.maxRec d l (fun t h => by rw [T.neg]; have := hl t h; omega)
    rw [T.neg] at f; omega
  rw [U.inn]; constructor <;> intro inn d l
  · have f := inn d l; rw [T.neg] at f; omega
  rw [T.neg]; have := inn d l; omega

theorem shifted (T : Trails D) (S : UnitStep D) (hi : i ≤ D.n) (hj : j ≤ D.n)
    (ia : D.z s i = a) (jk : D.z s j = k) (no : Avoid D s i j a)
    (head : D.head s i e < k) (recK : D.recd s i e = k) :
    D.head (!s) j e = -a ∧ (Avoid D s i j k →
      (D.ok s i e → D.ok (!s) j e ∧ D.recd (!s) j e = -a) ∧
      (¬D.ok s i e → -a < D.recd (!s) j e)) := by
  obtain ⟨h,_,h0⟩ := levelBounds T hi s e
  have good : D.z s i ≤ D.z s 0 := by
    apply Classical.byContradiction; intro high
    have := T.skip s i hi (by omega) e
    omega
  have U := T.recs s i hi good e
  rw [ia,recK] at U
  obtain ⟨V⟩ := reverseRecord T S hj jk (by omega) e
  obtain ⟨W⟩ := crossArc T S hi hj ia jk (by omega) no e
  obtain ⟨hd,trans⟩ := transfer U V W head
  refine ⟨by omega,fun tight => ⟨?_,?_⟩⟩
  · intro ok
    obtain ⟨ok',rec'⟩ := (trans tight).1 ok
    exact ⟨ok',by omega⟩
  intro nok; have := (trans tight).2 nok; omega

#print axioms shifted
end Return

namespace Return
open Transfer
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {D : Data} {s : Bool} {p q t u : Nat} {a k : Int} {e : Bool}

def Low (D : Data) (s : Bool) (a k : Int) (t : Nat) (e : Bool) : Prop :=
  D.z s t = a ∧ D.ok s t e ∧ D.recd s t e ≤ k

def Central (D : Data) (s : Bool) (a k : Int) (t : Nat) (e : Bool) : Prop :=
  D.z s t = a ∧ D.ok s t e ∧ D.recd s t e < k

/-- Put H's distance on the two extremes, with arbitrary values for
    unrelated positions. Only 'sync' concerns the two depths.
    'meets' says the simple path in T between the indicated positions
    visits a member of C. 'project' translates this into betweenness
    in H. 'cover' uses coverage by a walk within one arm. 'other'
    uses passage via the start vertex between different arms. -/
structure Band (D : Data) (s : Bool) (a k : Int) where
  V : Type
  dist : V → V → Nat
  o : V
  c : V
  atV : Nat → Bool → V
  high : Nat → Bool → Prop
  meets : Nat → Bool → Nat → Bool → Prop
  sym : ∀ x y, dist x y = dist y x
  tri : ∀ x y z, dist x z ≤ dist x y + dist y z
  four : ∀ w x y z, dist w x + dist y z ≤
    max (dist w y + dist x z) (dist w z + dist x y)
  center : ∀ t, t ≤ D.n → ∀ e, Low D s a k t e →
    (D.recd s t e < k → atV t e = c) ∧ (D.recd s t e = k → 0 < dist (atV t e) c)
  cross : ∀ p u, p < u → u ≤ D.n → D.z s u = k →
    Avoid D s p u a → Avoid D s p u k → ∀ e, Central D s a k p e →
    high u e ∧ dist c (atV u e) = 1
  sync : ∀ t, t ≤ D.n → ((∀ e, Low D s a k t e) ∨ (∀ e, high t e)) →
    ∀ e, dist o (atV t e) = dist o (atV t (!e))
  project : ∀ t u, u < t → t ≤ D.n → ∀ e f, Low D s a k t e → high u f →
    (dist (atV t e) (atV u f) = dist (atV t e) c + dist c (atV u f) ↔ meets t e u f)
  cover : ∀ t u, u < t → t ≤ D.n → ∀ e, meets t e u e →
    ∃ w, u ≤ w ∧ w ≤ t ∧ Central D s a k w e
  other : ∀ t u, 0 < u → u < t → t ≤ D.n → ∀ e,
    Low D s a k t e → D.head s t e < k → high u (!e) → meets t e u (!e)

/-- In a tree metric, C and X at equal depth and distinct determine
    a unique neighbour of C toward X. It has smaller depth than any
    other neighbour of C. Here E is toward X and F is not. -/
theorem direction (B : Band D s a k) (x y z : B.V)
    (xc : 0 < B.dist x B.c) (cy : B.dist B.c y = 1) (cz : B.dist B.c z = 1)
    (xe : B.dist x y ≠ B.dist x B.c + B.dist B.c y)
    (xf : B.dist x z = B.dist x B.c + B.dist B.c z)
    (ox : B.dist B.o x = B.dist B.o B.c) :
    B.dist B.o y < B.dist B.o z := by
  have f := B.four B.o B.c x z
  rw [B.sym B.c x] at f
  have g := B.four B.o y x B.c
  rw [B.sym y B.c,B.sym y x] at g
  have t := B.tri x B.c y
  omega

theorem separation (S : UnitStep D) (B : Band D s a k) (ak : a < k)
    (qt : q ≤ t) (tn : t ≤ D.n) (A : Arc D s p q a) (up : Up D s p q k)
    (hp : Both D s p) (small : ∀ f, D.recd s p f < k)
    (ta : D.z s t = a) (ht : Both D s t) (e : Bool) (head : D.head s t e < k)
    (hit : D.recd s t e = k) (miss : D.recd s t (!e) < k)
    (gone : ∀ w, p < w → w ≤ t → D.z s w = a → k ≤ D.recd s w e) : False := by
  obtain ⟨v,pv,vq,vk⟩ := reach S (by omega) A ak up
  obtain ⟨u,uv,⟨pu,uk⟩,no⟩ := first (fun i => p < i ∧ D.z s i = k)
    (hi:=v) ⟨v,by omega,pv,vk⟩
  have top : ∀ f, B.high u f ∧ B.dist B.c (B.atV u f) = 1 := by
    intro f
    exact B.cross p u pu (by omega) uk (fun w l r => A.2.2.2 w (by omega) (by omega))
      (fun w l r eq => no w (by omega) ⟨by omega,eq⟩) f ⟨A.2.1,hp f,small f⟩
  have low : ∀ f, Low D s a k t f := by
    intro f
    refine ⟨ta,ht f,?_⟩
    by_cases h : f=e
    · rw [h]; omega
    have h' : f = !e := by cases f <;> cases e <;> first | rfl | exact False.elim (h rfl)
    rw [h']; omega
  have xc := (B.center t tn e (low e)).2 hit
  have ox := B.sync t tn (.inl low) e
  rw [(B.center t tn (!e) (low (!e))).1 miss] at ox
  have away := (B.project t u (by omega) tn e (!e) (low e) (top (!e)).1).mpr
    (B.other t u (by omega) (by omega) tn e (low e) head (top (!e)).1)
  have toward : B.dist (B.atV t e) (B.atV u e) ≠ B.dist (B.atV t e) B.c +
      B.dist B.c (B.atV u e) := by
    intro eq
    have path := (B.project t u (by omega) tn e e (low e) (top e).1).mp eq
    obtain ⟨w,l,r,wa,_,lt⟩ := B.cover t u (by omega) tn e path
    have := gone w (by omega) r wa
    omega
  have lt := direction B _ _ _ xc (top e).2 (top (!e)).2 toward away ox
  have eq := B.sync u (by omega) (.inr fun f => (top f).1) e
  omega
#print axioms separation
end Return

namespace Return
open Transfer
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {D : Data} {s : Bool} {t : Nat} {e : Bool}

def Bands (D : Data) : Prop := ∀ s a k, a < k →
  (∃ p, p ≤ D.n ∧ ∀ e, Central D s a k p e) → Nonempty (Band D s a k)

def Separation (d : Data) : Prop := ∀ s p q t a k, q ≤ t → t ≤ d.n → Arc d s p q a → Up d s p q k →
    Both d s p → (∀ e, d.recd s p e < k) → d.z s t = a → Both d s t →
    ∀ e, d.head s t e < k → d.recd s t e = k → d.recd s t (!e) < k →
    (∀ u, p < u → u ≤ t → d.z s u = a → k ≤ d.recd s u e) → False

theorem withSeparation (T : Trails D) (S : UnitStep D) (cut : Separation D) : Local D := by
  refine ⟨S,fun s i hi e => (levelBounds T hi s e).2.1,?_,?_,?_,?_⟩
  · intro s i j a hj A e ne
    have ij := A.1
    have ia := A.2.1
    have ja := A.2.2.1
    have hi : i ≤ D.n := by omega
    have le : a ≤ D.z s 0 := by
      apply Classical.byContradiction; intro bad
      have := (T.skip s i hi (by omega) e).2.1
      have := (T.skip s j hj (by omega) e).2.1
      omega
    have U := T.recs s i hi (by omega) e
    have V := T.recs s j hj (by omega) e
    rw [ia] at U; rw [ja] at V
    obtain ⟨W⟩ := sameArc T S hj A e
    apply change U V W _ ne
    rintro x y xy ⟨w,l,r,h⟩
    exact ⟨w,l,r,by omega⟩
  · intro s i j a hj A pos e ok
    have ij := A.1
    have ia := A.2.1
    have ja := A.2.2.1
    have hi : i ≤ D.n := by omega
    have le : a ≤ D.z s 0 := by
      apply Classical.byContradiction; intro bad
      exact (T.skip s i hi (by omega) e).2.2 ok
    have U := T.recs s i hi (by omega) e
    have V := T.recs s j hj (by omega) e
    rw [ia] at U; rw [ja] at V
    obtain ⟨W⟩ := sameArc T S hj A e
    exact keep U V W pos ok
  · intro s i j a k hi hj ia jk no e head hit
    exact shifted T S hi hj ia jk no head hit
  exact cut

theorem ofTrails (T : Trails D) (S : UnitStep D) (bands : Bands D) : Local D := by
  apply withSeparation T S
  intro s p q t a k qt tn A up hp small ta ht e head hit miss gone
  have ak : a < k := by
    have := (levelBounds T tn s e).1
    omega
  obtain ⟨B⟩ := bands s a k ak
    ⟨p,Nat.le_trans (Nat.le_of_lt A.1) (Nat.le_trans qt tn),fun f => ⟨A.2.1,hp f,small f⟩⟩
  exact separation S B ak qt tn A up hp small ta ht e head hit miss gone

theorem baseLevel (T : Trails D) (s : Bool) (ht : t ≤ D.n)
    (ta : D.z s t = D.z s 0)
    (up : 0 < T.len t e → T.path s t e 1 = D.z s 0 + 1) :
    D.head s t e = D.z s 0 ∧ (D.recd s t e = D.z s 0 ↔ T.len t e = 0) ∧
    (T.len t e = 0 → D.ok s t e) := by
  let U := T.recs s t ht (by omega) e
  have f : U.f = 0 := by
    apply Classical.byContradiction; intro h
    have p := U.pre 0 (by omega); rw [T.start] at p; omega
  have hh := U.headHit
  have wl := U.wl
  rw [show U.w = 0 by omega,T.start] at hh
  refine ⟨hh.symm,⟨?_,?_⟩,?_⟩
  · intro rec0
    apply Classical.byContradiction; intro h
    have v := up (by omega)
    have l := U.maxRec 1 (by omega) (by
      intro d le
      by_cases eq : d = 0
      · rw [eq,T.start]; omega
      rw [show d = 1 by omega]; omega)
    omega
  · intro n
    have g := U.gl
    have h := U.hit
    rw [show U.g = 0 by omega,T.start] at h; omega
  intro n
  apply U.inn.mpr
  intro d l
  rw [show d = 0 by omega,T.start]; omega

/-- A zero geodesic length means a return to the common start.
    Hypotheses are the two signed height profiles of rooted paths,
    unit time steps, and band class data with the depth comparison.
    The paths from the start to noninitial positions rise at index 1. -/
theorem returnLocal (T : Trails D) (L : Local D)
    (start : ∀ e, T.len 0 e = 0) (lastLevel : D.z s D.n = D.z s 0)
    (up : ∀ t, t ≤ D.n → ∀ e, 0 < T.len t e → T.path s t e 1 = D.z s 0 + 1) :
    T.len D.n false = 0 ↔ T.len D.n true = 0 := by
  have m := simultaneous L rfl lastLevel
    (fun t h ht e => (baseLevel T s h ht (up t h e)).1)
    (fun e => (baseLevel T s (Nat.zero_le _) rfl (up 0 (Nat.zero_le _) e)).2.2 (start e))
    (fun e => (baseLevel T s (Nat.zero_le _) rfl (up 0 (Nat.zero_le _) e)).2.1.mpr (start e))
    (fun t h ht e h' => by
      obtain ⟨_,eq,ok⟩ := baseLevel T s h ht (up t h e)
      exact ok (eq.mp h'))
  have f := fun e => (baseLevel T s (Nat.le_refl D.n) lastLevel (up D.n (Nat.le_refl _) e)).2.1
  exact (f false).symm.trans (m.trans (f true))

/-- A zero geodesic length means a return to the common start.
    Hypotheses are the two signed height profiles of rooted paths,
    unit time steps, and band class data with the depth comparison.
    The paths from the start to noninitial positions rise at index 1. -/
theorem returnTogether (T : Trails D) (S : UnitStep D) (bands : Bands D)
    (start : ∀ e, T.len 0 e = 0) (lastLevel : D.z s D.n = D.z s 0)
    (up : ∀ t, t ≤ D.n → ∀ e, 0 < T.len t e → T.path s t e 1 = D.z s 0 + 1) :
    T.len D.n false = 0 ↔ T.len D.n true = 0 := by
  exact returnLocal T (ofTrails T S bands) start lastLevel up

#print axioms returnTogether
end Return


namespace Return.Graph
open Transfer
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A rooted tree given by paths indexed by distance from the root.
    Heights are separate from these distances. Only the prefixes up
    to and including the endpoint are constrained. -/
structure Tree where
  V : Type
  v : V
  len : V → Nat
  anc : V → Nat → V
  ht : V → Int
  root : ∀ x, anc x 0 = v
  tip : ∀ x, anc x (len x) = x
  idx : ∀ x d, d ≤ len x → len (anc x d) = d
  pref : ∀ x d j, j ≤ d → d ≤ len x → anc (anc x d) j = anc x j
  unit : ∀ x d, d < len x →
    ht (anc x (d+1)) = ht (anc x d) + 1 ∨ ht (anc x (d+1)) = ht (anc x d) - 1

variable (G : Tree)
def Down (x y : G.V) := G.len y = G.len x + 1 ∧ G.anc y (G.len x) = x
def Edge (x y : G.V) := Down G x y ∨ Down G y x

inductive Con (P : G.V → Prop) (x : G.V) : G.V → Prop
  | start : P x → Con P x x
  | push {y z} : Con P x y → Edge G y z → P z → Con P x z
variable {G} {x y z : G.V} {P Q : G.V → Prop} {d c : Nat}

theorem Edge.sym (e : Edge G x y) : Edge G y x := Or.symm e

theorem next (G : Tree) (x : G.V) {d : Nat} (h : d < G.len x) :
    Edge G (G.anc x d) (G.anc x (d+1)) := by
  left
  rw [Down, G.idx x d (by omega), G.idx x (d+1) h, G.pref x _ _ (by omega) h]
  exact ⟨rfl,rfl⟩

theorem Down.tick (e : Down G x y) : G.ht y = G.ht x + 1 ∨ G.ht y = G.ht x - 1 := by
  have a := G.unit y (G.len x) (by have := e.1; omega)
  rwa [← e.1,G.tip,e.2] at a

theorem Edge.tick (e : Edge G x y) : G.ht y = G.ht x + 1 ∨ G.ht y = G.ht x - 1 := by
  rcases e with e|e
  · exact e.tick
  have := e.tick
  omega

theorem Con.beg (A : Con G P x y) : P x := by
  induction A with
  | start h => exact h
  | push _ _ _ ih => exact ih

theorem Con.fin (A : Con G P x y) : P y := by cases A <;> assumption

theorem Con.cat (A : Con G P x y) (B : Con G P y z) : Con G P x z := by
  induction B with
  | start => exact A
  | push _ e h ih => exact .push ih e h

theorem Con.rev (A : Con G P x y) : Con G P y x := by
  induction A with
  | start h => exact .start h
  | push a e h ih => exact (.push (.start h) e.sym a.fin : Con _ P _ _).cat ih

theorem Con.mono (A : Con G P x y) (f : ∀ u, P u → Q u) : Con G Q x y := by
  induction A with
  | start h => exact .start (f _ h)
  | push _ e h ih => exact .push ih e (f _ h)

theorem Con.invar (A : Con G P x y) (init : Q x)
    (step : ∀ i j, P i → Q i → Edge G i j → P j → Q j) : Q y := by
  induction A with
  | start => exact init
  | push a e h ih => exact step _ _ a.fin ih e h

theorem Down.carry (e : Down G x y) (l : d ≤ G.len x) :
    d ≤ G.len y ∧ G.anc y d = G.anc x d := by
  have := e.1
  exact ⟨by omega,(G.pref y (G.len x) d l (by omega)).symm.trans (by rw [e.2])⟩

/-- A walk leaving the subtree of the child at d+1 meets its parent. -/
theorem cut (A : Con G P x y) (dx : d < G.len x)
    (div : d < G.len y → G.anc x (d+1) ≠ G.anc y (d+1)) : P (G.anc x d) := by
  apply Classical.byContradiction
  intro bad
  have goal := A.invar (Q:=fun w => d < G.len w ∧ G.anc w (d+1) = G.anc x (d+1))
    ⟨dx,rfl⟩ (by
      intro u w _ hu e hw
      obtain ⟨lt,eq⟩ := hu
      rcases e with e|e
      · have f := e.carry (d:=d+1) lt
        exact ⟨f.1,f.2.trans eq⟩
      have l := e.1
      by_cases k : d < G.len w
      · exact ⟨k,(e.carry (d:=d+1) k).2.symm.trans eq⟩
      have a := G.pref x (d+1) d (by omega) dx
      rw [← eq,G.pref u _ _ (by omega) lt] at a
      have b : G.anc u d = w := by rw [show d = G.len w by omega, e.2]
      exact False.elim (bad (by rw [← a,b]; exact hw)))
  exact div goal.1 goal.2.symm

def ForkAt (G : Tree) (x y : G.V) (c : Nat) : Prop :=
  c ≤ G.len x ∧ c ≤ G.len y ∧ G.anc x c = G.anc y c ∧
    ∀ d, c < d → d ≤ G.len x → d ≤ G.len y → G.anc x d ≠ G.anc y d

theorem fork (G : Tree) (x y : G.V) : ∃ c, ForkAt G x y c := by
  obtain ⟨c,l,h,m⟩ := last (fun d => G.anc x d = G.anc y d)
    (hi:=min (G.len x) (G.len y)) ⟨0, by omega, by rw [G.root,G.root]⟩
  exact ⟨c, by omega, by omega,h,fun d cd dx dy => m d cd (by omega)⟩

theorem ForkAt.sym (f : ForkAt G x y c) : ForkAt G y x c :=
  ⟨f.2.1,f.1,f.2.2.1.symm,fun d a b l h => f.2.2.2 d a l b h.symm⟩

theorem ForkAt.pre (f : ForkAt G x y c) (h : d ≤ c) : G.anc x d = G.anc y d := by
  rw [← G.pref x c d h f.1,f.2.2.1,G.pref y c d h f.2.1]

theorem ForkAt.cover (f : ForkAt G x y c) (A : Con G P x y)
    (cd : c ≤ d) (dx : d ≤ G.len x) : P (G.anc x d) := by
  by_cases h : d = G.len x
  · rw [h,G.tip]; exact A.beg
  exact cut A (by omega) (fun dy => f.2.2.2 (d+1) (by omega) (by omega) dy)

theorem interval (h : c ≤ d) (dx : d ≤ G.len x)
    (ok : ∀ i, c ≤ i → i ≤ d → P (G.anc x i)) :
    Con G P (G.anc x c) (G.anc x d) := by
  induction d with
  | zero =>
    have eq : c = 0 := by omega
    rw [eq]; exact .start (ok 0 h (by omega))
  | succ d ih =>
    by_cases eq : c = d+1
    · rw [eq]; exact .start (ok _ h (by omega))
    exact .push (ih (by omega) (by omega) (fun i l r => ok i l (by omega)))
      (next G x dx) (ok _ h (by omega))

theorem seg (G : Tree) (P : G.V → Prop) (x : G.V) (c : Nat) (cx : c ≤ G.len x)
    (h : ∀ d, c ≤ d → d ≤ G.len x → P (G.anc x d)) :
    Con G P (G.anc x c) x := by
  have a := interval cx (Nat.le_refl _) h
  rwa [G.tip] at a

theorem Con.inter (A : Con G P x y) (B : Con G Q x y) :
    Con G (fun w => P w ∧ Q w) x y := by
  obtain ⟨c,f⟩ := fork G x y
  have l := seg G (fun w => P w ∧ Q w) x c f.1
    (fun _ a b => ⟨f.cover A a b,f.cover B a b⟩)
  have r := seg G (fun w => P w ∧ Q w) y c f.2.1
    (fun _ a b => ⟨f.sym.cover A.rev a b,f.sym.cover B.rev a b⟩)
  rw [f.2.2.1] at l
  exact l.rev.cat r

theorem Tree.zero (G : Tree) : G.len G.v = 0 := by
  have a := G.idx G.v 0 (by omega)
  rwa [G.root] at a

theorem Con.all (A : Con G P G.v x) (dx : d ≤ G.len x) : P (G.anc x d) := by
  have f : ForkAt G x G.v 0 :=
    ⟨by omega,by omega,by rw [G.root,G.root],fun i hi _ li => by rw [G.zero] at li; omega⟩
  exact f.cover A.rev (by omega) dx

end Return.Graph

namespace Return.Graph
open Transfer
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {G : Tree}

def height (G : Tree) (s : Bool) (x : G.V) := if s then G.ht x else - G.ht x

theorem heightNeg (G : Tree) (s : Bool) (x : G.V) :
    height G (!s) x = - height G s x := by cases s <;> simp [height]

theorem heightStep {x y : G.V} (e : Edge G x y) (s : Bool) :
    height G s y = height G s x + 1 ∨ height G s y = height G s x - 1 := by
  have := e.tick
  cases s <;> simp only [height, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A pair truncated at a possible first return. Neither walk returns
    during the open interval. At the last time only the level is fixed. -/
structure Pair (G : Tree) where
  n : Nat
  pt : Nat → Bool → G.V
  pos : 0 < n
  beginAt : ∀ e, pt 0 e = G.v
  step : ∀ i, i < n → ∀ e, Edge G (pt i e) (pt (i+1) e)
  different : pt 1 true ≠ pt 1 false
  away : ∀ i, 0 < i → i < n → ∀ e, pt i e ≠ G.v
  sync : ∀ i, i ≤ n → ∀ e, G.ht (pt i e) = G.ht (pt i false)
  close : G.ht (pt n false) = G.ht G.v

variable (W : Pair G) {i j t : Nat} {x y : G.V} {P : G.V → Prop}
theorem Pair.aligned (s : Bool) (hi : i ≤ W.n) (e : Bool) :
    height G s (W.pt i e) = height G s (W.pt i false) := by
  simp only [height,W.sync i hi e]

theorem Pair.segment (e : Bool) (ij : i ≤ j) (hj : j ≤ W.n)
    (h : ∀ t, i ≤ t → t ≤ j → P (W.pt t e)) : Con G P (W.pt i e) (W.pt j e) := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact .start (h 0 ij (by omega))
  | succ j ih =>
    by_cases k : i = j+1
    · rw [k]; exact .start (h _ ij (by omega))
    exact .push (ih (by omega) (by omega) (fun t a b => h _ a (by omega)))
      (W.step j hj e) (h _ ij (by omega))

theorem Pair.range (e : Bool) (hi : i ≤ W.n) (hj : j ≤ W.n) :
    Con G (fun x => ∃ u, min i j ≤ u ∧ u ≤ max i j ∧ W.pt u e = x) (W.pt i e) (W.pt j e) := by
  rcases Nat.le_total i j with l|l
  · exact W.segment e l hj (fun t a b => ⟨t,by omega,by omega,rfl⟩)
  exact (W.segment e l hi (P:=fun x => ∃ u, min i j ≤ u ∧ u ≤ max i j ∧ W.pt u e = x)
    (fun t a b => ⟨t,by omega,by omega,rfl⟩)).rev

theorem Tree.isRoot (x : G.V) : G.len x = 0 ↔ x = G.v := by
  refine ⟨fun l => ?_,by rintro rfl; exact G.zero⟩
  have h := G.tip x
  rw [l,G.root] at h
  exact h.symm

theorem Pair.firstAnc (e : Bool) (it : 0 < t) (tn : t ≤ W.n) (h : W.pt t e ≠ G.v) :
    G.anc (W.pt t e) 1 = W.pt 1 e := by
  have one : G.len (W.pt 1 e) = 1 := by
    have k := W.step 0 W.pos e
    rw [W.beginAt] at k
    rcases k with k|k <;> have a := k.1 <;> rw [G.zero] at a <;> omega
  have A := W.segment e (i:=1) it tn (P:=fun x => x ≠ G.v) (by
    intro u l r
    by_cases a : u=t
    · rw [a]; exact h
    exact W.away u l (by omega) e)
  obtain ⟨c,f⟩ := fork G (W.pt t e) (W.pt 1 e)
  have pos : 1 ≤ c := by
    apply Classical.byContradiction; intro neg
    have k := f.cover A.rev (Nat.le_refl _) f.1
    rw [show c = 0 by omega,G.root] at k
    exact k rfl
  have a := G.tip (W.pt 1 e)
  rw [one] at a
  exact (f.pre pos).trans a

theorem Pair.opposite (e : Bool) (it : 0 < i) (jn : j ≤ W.n) (ji : i < j)
    (A : Con G P (W.pt j e) (W.pt i (!e))) :
    ∀ d, d ≤ G.len (W.pt j e) → P (G.anc (W.pt j e) d) := by
  intro d dx
  by_cases root : W.pt j e = G.v
  · rw [root] at A dx ⊢
    rw [G.zero] at dx
    rw [show d=0 by omega,G.root]
    exact A.beg
  obtain ⟨c,f⟩ := fork G (W.pt j e) (W.pt i (!e))
  have z : c = 0 := by
    apply Classical.byContradiction; intro bad
    have t := f.pre (d:=1) (by omega)
    rw [W.firstAnc e (by omega) jn root,
      W.firstAnc (!e) it (by omega) (W.away i it (by omega) (!e))] at t
    cases e
    · exact W.different t.symm
    · exact W.different t
  exact f.cover A (by omega) dx

/-- Finite maxima along a prefix, also allowing a cut before the first
    vertex below a level. -/
theorem attains (X : Nat → Int) (P : Nat → Prop) (n : Nat) (ok : P 0) :
    ∃ w, w ≤ n ∧ P w ∧ ∀ d, d ≤ n → P d → X d ≤ X w := by
  induction n with
  | zero =>
    exact ⟨0,by omega,ok,by intro d h _; rw [show d=0 by omega]; omega⟩
  | succ n ih =>
    obtain ⟨w,l,p,H⟩ := ih
    by_cases k : P (n+1) ∧ X w < X (n+1)
    · refine ⟨n+1,by omega,k.1,?_⟩
      intro d hd pd
      by_cases eq : d = n+1
      · rw [eq]; omega
      have := H d (by omega) pd
      omega
    refine ⟨w,by omega,p,?_⟩
    intro d hd pd
    by_cases eq : d = n+1
    · subst d; exact Int.le_of_not_gt (fun h => k ⟨pd,h⟩)
    exact H d (by omega) pd

theorem recordExists (X : Nat → Int) (n : Nat) (a : Int) (ini : a ≤ X 0) (fin : X n = a)
    (st : ∀ d, d < n → X (d+1) = X d + 1 ∨ X (d+1) = X d - 1) :
    ∃ r h, Nonempty (UpRecord X n a r h (∀ d, d ≤ n → a ≤ X d)) := by
  obtain ⟨f,fl,hf,m⟩ := first (fun t => X t ≤ a) (hi:=n) ⟨n,by omega,by omega⟩
  have eq : X f = a := by
    by_cases k : f = 0
    · subst f; omega
    have := m (f-1) (by omega)
    have p := st (f-1) (by omega)
    rw [show f-1+1=f by omega] at p
    omega
  obtain ⟨g,gl,p,mg⟩ := attains X (fun i => ∀ t, t ≤ i → a ≤ X t) n (by
    intro t l; rw [show t=0 by omega]; exact ini)
  obtain ⟨w,wl,_,mw⟩ := attains X (fun _ => True) f trivial
  exact ⟨X g,X w,⟨⟨f,g,w,wl,rfl,fin,fl,gl,eq,by intro d l; have := m d l; omega,
    fun d l => mw d l trivial,rfl,p,mg,Iff.rfl⟩⟩⟩

end Return.Graph

namespace Return.Graph
open Transfer
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {G : Tree}

def trace (G : Tree) (s : Bool) (x : G.V) (d : Nat) := height G s (G.anc x d)

structure From (W : Pair G) (D : Data) (T : Trails D) : Prop where
  size : D.n = W.n
  level : ∀ s i, i ≤ W.n → ∀ e, D.z s i = height G s (W.pt i e)
  len : ∀ i e, T.len i e = G.len (W.pt i e)
  path : ∀ s i e d, T.path s i e d = trace G s (W.pt i e) d

variable (W : Pair G)

theorem Pair.suffix (e : Bool) {i j c d : Nat} (hi : i ≤ W.n) (hj : j ≤ W.n)
    (f : ForkAt G (W.pt i e) (W.pt j e) c) (cd : c ≤ d) (dx : d ≤ G.len (W.pt i e)) :
    ∃ u, min i j ≤ u ∧ u ≤ max i j ∧ G.anc (W.pt i e) d = W.pt u e ∧
      (d < G.len (W.pt i e) → u ≠ i) := by
  obtain ⟨u,l,r,hit⟩ := f.cover (W.range e hi hj) cd dx
  refine ⟨u,l,r,hit.symm,?_⟩
  intro lt k
  subst u
  have le := G.idx (W.pt i e) d dx
  rw [← hit] at le
  omega

theorem Pair.build : ∃ (D : Data) (T : Trails D), From W D T ∧ UnitStep D := by
  let z := fun s i => height G s (W.pt i false)
  let X := fun s i e => trace G s (W.pt i e)
  let l := fun i e => G.len (W.pt i e)
  let I := fun s i e => ∀ d, d ≤ l i e → z s i ≤ X s i e d
  have ex : ∀ s i e, ∃ r h,
      (i ≤ W.n → z s 0 < z s i → h = z s i ∧ r = z s i ∧ ¬ I s i e) ∧
      (i ≤ W.n → z s i ≤ z s 0 → Nonempty (UpRecord (X s i e) (l i e) (z s i) r h (I s i e))) := by
    intro s i e
    have a : X s i e 0 = z s 0 := by simp only [X,trace,G.root,z,W.beginAt]
    by_cases k : i ≤ W.n ∧ z s i ≤ z s 0
    · obtain ⟨r,h,U⟩ := recordExists (X s i e) (l i e) (z s i) (by rw [a]; exact k.2)
        (by simp only [X,l,trace,G.tip,z]; exact W.aligned s k.1 e)
        (fun d lt => heightStep (next G (W.pt i e) lt) s)
      exact ⟨r,h,by intro _ bad; have := k.2; omega,fun _ _ => U⟩
    refine ⟨z s i,z s i,?_,fun hi q => False.elim (k ⟨hi,q⟩)⟩
    intro _ lt
    exact ⟨rfl,rfl,fun h => by have := h 0 (by omega); omega⟩
  let r := fun s i e => Classical.choose (ex s i e)
  let aux := fun s i e => Classical.choose_spec (ex s i e)
  let h := fun s i e => Classical.choose (aux s i e)
  have spec := fun s i e => Classical.choose_spec (aux s i e)
  let D : Data := ⟨W.n,z,h,r,I⟩
  have st : UnitStep D := ⟨fun s i => heightNeg _ _ _,
    fun s i hi => heightStep (W.step i hi false) s⟩
  have casesplit : ∀ s i j, i ≤ W.n → j ≤ W.n → ∀ e, ∃ c, c ≤ l i e ∧ c ≤ l j e ∧
      (∀ d, d ≤ c → X s i e d = X s j e d) ∧
      (∀ d, c ≤ d → d ≤ l i e → ∃ w, min i j ≤ w ∧ w ≤ max i j ∧
        X s i e d = z s w ∧ (d < l i e → w ≠ i)) ∧
      (∀ d, c ≤ d → d ≤ l j e → ∃ w, min i j ≤ w ∧ w ≤ max i j ∧
        X s j e d = z s w ∧ (d < l j e → w ≠ j)) := by
    intro s i j hi hj e
    obtain ⟨c,f⟩ := fork G (W.pt i e) (W.pt j e)
    refine ⟨c,f.1,f.2.1,fun d h => congrArg (height G s) (f.pre h),?_,?_⟩
    · intro d cd dx
      obtain ⟨w,a,b,eq,neg⟩ := W.suffix e hi hj f cd dx
      exact ⟨w,a,b,(congrArg (height G s) eq).trans (W.aligned s (by omega) e),neg⟩
    · intro d cd dx
      obtain ⟨w,a,b,eq,neg⟩ := W.suffix e hj hi f.sym cd dx
      exact ⟨w,by omega,by omega,(congrArg (height G s) eq).trans (W.aligned s (by omega) e),neg⟩
  let T : Trails D :=
    ⟨l,X,by intro s i e; simp only [D,X,trace,G.root,z,W.beginAt],
      fun s i e d => heightNeg _ _ _,fun s i hi a e => (spec s i e).1 hi a,
      fun s i hi a e => Classical.choice ((spec s i e).2 hi a),casesplit⟩
  exact ⟨D,T,⟨rfl,fun s i hi e => (W.aligned s hi e).symm,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,st⟩

variable {W} {D : Data} {T : Trails D}

theorem From.rising (L : From W D T) :
    ∃ s, ∀ t, t ≤ D.n → ∀ e, 0 < T.len t e → T.path s t e 1 = D.z s 0 + 1 := by
  have ste := W.step 0 W.pos false
  rw [W.beginAt] at ste
  have up : ∃ s, height G s (W.pt 1 false) = height G s G.v + 1 := by
    rcases ste.tick with a|a
    · exact ⟨true,a⟩
    exact ⟨false,by simp only [height,Bool.false_eq_true, ↓reduceIte]; change G.ht (W.pt 1 false) = G.ht G.v - 1 at a; omega⟩
  obtain ⟨s,h⟩ := up
  refine ⟨s,?_⟩
  intro t tn e l
  rw [L.size] at tn
  rw [L.len] at l
  have ne : W.pt t e ≠ G.v := by intro eq; rw [eq,G.zero] at l; omega
  have p : 0 < t := by
    apply Classical.byContradiction; intro bad
    exact ne (by rw [show t = 0 by omega, W.beginAt])
  rw [L.path,trace,W.firstAnc e p tn ne,W.aligned s W.pos e,h,L.level s 0 (by omega) e,W.beginAt]

end Return.Graph


namespace Return.Graph
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {G : Tree}
structure Strip (G : Tree) where
  s : Bool
  a : Int
  k : Int
  lt : a < k

variable (B : Strip G)
def Strip.ins (x : G.V) : Prop := B.a ≤ height G B.s x ∧ height G B.s x ≤ B.k
def Strip.endAt (b : Bool) (x : G.V) : Prop := height G B.s x = if b then B.k else B.a
def Strip.clear (b : Bool) (x : G.V) : Prop := B.ins x ∧ ¬ B.endAt (!b) x
def Strip.block (b : Bool) (y x : G.V) : Prop := B.endAt b x ∧ Con G (B.clear b) y x

/-- Two colours. Interior vertices admit either, bottom only false,
    top only true. Count colour changes along a walk from o. -/
inductive Paint (o : G.V) : Nat → Bool → G.V → Prop
  | start {b} : B.clear b o → Paint o 0 b o
  | stay {n b x y} : Paint o n b x → Edge G x y → B.clear b y → Paint o n b y
  | flip {n b x y} : Paint o n b x → Edge G x y → B.clear (!b) y → Paint o (n+1) (!b) y

def Best (o : G.V) (n : Nat) (b : Bool) (x : G.V) :=
  Paint B o n b x ∧ ∀ m, Paint B o m b x → n ≤ m

/-- Equal minimum costs for simultaneous extreme visits in the
    component containing v. A single root serves every time in a strip. -/
def Matched (W : Pair G) : Prop := ∀ B : Strip G,
  (∀ b, ∃ x, B.endAt b x ∧ Con G B.ins G.v x) →
  ∃ o, ∀ i, i ≤ W.n → ∀ b,
    (∀ e, B.endAt b (W.pt i e) ∧ Con G B.ins G.v (W.pt i e)) →
    ∃ n, ∀ e, Best B o n b (W.pt i e)

variable {B} {o x y z : G.V} {b c : Bool} {m n : Nat}

theorem Paint.good (p : Paint B o n b x) : B.clear b x := by cases p <;> assumption

theorem Paint.extend (p : Paint B o n b x) (h : Con G (B.clear b) x y) :
    Paint B o n b y := by
  induction h with
  | start => exact p
  | push _ e a ih => exact .stay ih e a

/-- A walk with at most m changes, ending in another colour in the tie
    case, cannot visit a class whose minimum cost is m. -/
theorem Paint.avoids (p : Paint B o n b x) (minY : Best B o m c y)
    (lo : n ≤ m) (eq : n = m → b ≠ c) :
    Con G (fun t => B.ins t ∧ ¬ B.block c y t) o x := by
  have key : ∀ i d t, Paint B o i d t → i ≤ m → (i = m → d ≠ c) →
      B.ins t ∧ ¬ B.block c y t := by
    intro i d t a im ec
    refine ⟨a.good.1,?_⟩
    rintro ⟨endc,con⟩
    have dc : d=c := by
      by_cases h : d=c
      · exact h
      have l : (!d)=c := by cases d <;> cases c <;> first | rfl | exact False.elim (h rfl)
      exact False.elim (a.good.2 (by rw [l]; exact endc))
    subst d
    have mi := minY.2 i (a.extend con.rev)
    exact ec (by omega) rfl
  induction p with
  | start h => exact .start (key _ _ _ (.start h) lo eq)
  | stay a e h ih => exact .push (ih lo eq) e (key _ _ _ (.stay a e h) lo eq)
  | flip a e h ih => exact .push (ih (by omega) (by intro; omega)) e (key _ _ _ (.flip a e h) lo eq)

theorem Best.avoidPair (X : Best B o n b x) (Y : Best B o n b y) (Z : Best B o m c z)
    (bc : b ≠ c) (nm : n ≤ m) :
    Con G (fun t => B.ins t ∧ ¬ B.block c z t) x y :=
  (X.1.avoids Z nm (fun _ => bc)).rev.cat (Y.1.avoids Z nm (fun _ => bc))

end Return.Graph

namespace Return.Graph
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {G : Tree} (B : Strip G)

def Strip.core (x : G.V) := Con G (B.clear false) G.v x
def Strip.center (x : G.V) := B.endAt false x ∧ B.core x
def Strip.gate (x : G.V) := B.endAt true x ∧ ∃ u, B.core u ∧ Edge G u x
def Strip.outside (E x : G.V) := Con G (fun t => ¬ B.center t) E x ∧ ¬ B.core x

variable {B} {x y z E F X Y o : G.V} {m n : Nat}

theorem Strip.core.ins (h : B.core x) : Con G B.ins G.v x :=
  (show Con _ _ _ _ from h).mono (fun _ a => a.1)

theorem Strip.core.extend (h : B.core x) (e : Edge G x y) (i : B.ins y) (l : ¬ B.endAt true y) :
    B.core y := Con.push h e ⟨i,l⟩

theorem Strip.core.within (h : B.core x) : Con G B.core G.v x := by
  have a : Con G (B.clear false) G.v x := h
  induction a with
  | start b => exact .start (.start b)
  | push f e b ih => exact .push (ih f) e (.push f e b)

theorem Strip.center.block (h : B.center x) (k : B.center y) : B.block false x y :=
  ⟨k.1,Con.cat (Con.rev h.2) k.2⟩

theorem Strip.gate.ins (h : B.gate x) : Con G B.ins G.v x := by
  obtain ⟨k,u,c,e⟩ := h
  change height G B.s x = B.k at k
  exact .push c.ins e (by rw [Strip.ins,k]; exact ⟨Int.le_of_lt B.lt,Int.le_refl _⟩)

/-- Any two exits of the central component connected without visiting
    its bottom vertices lie in the same top class. -/
theorem sameExit (e : B.gate E) (f : B.gate F)
    (a : Con G (fun t => ¬ B.center t) E F) : B.block true E F := by
  have be := e.ins.fin
  have bf := f.ins.fin
  obtain ⟨he,u,cu,ue⟩ := e
  obtain ⟨hf,w,cw,wf⟩ := f
  let P := fun t => B.core t ∨ t = E ∨ t = F
  have first : Con G P G.v E :=
    .push (cu.within.mono (fun _ i => .inl i)) ue (.inr (.inl rfl))
  have second : Con G P G.v F :=
    .push (cw.within.mono (fun _ i => .inl i)) wf (.inr (.inr rfl))
  refine ⟨hf,(a.inter (first.rev.cat second)).mono ?_⟩
  intro t h
  obtain ⟨neg,c|l|r⟩ := h
  · exact ⟨c.ins.fin,fun k => neg ⟨k,c⟩⟩
  · subst t
    refine ⟨be,?_⟩
    change height G B.s E = B.k at he
    change height G B.s E ≠ B.a
    have := B.lt
    omega
  · subst t
    refine ⟨bf,?_⟩
    change height G B.s F = B.k at hf
    change height G B.s F ≠ B.a
    have := B.lt
    omega

/-- Reachability from E away from the central bottom vertices, while
    outside the central component, persists along edges avoiding E's class. -/
theorem cannotEnter (gate : B.gate E) (A : B.outside E X) (Yc : B.core Y)
    (D : Con G (fun t => B.ins t ∧ ¬ B.block true E t) X Y) : False := by
  have k := D.invar (Q:=B.outside E) A (by
    intro x y cx h e _
    have ny : ¬ B.core y := by
      intro cy
      have high : B.endAt true x := by
        apply Classical.byContradiction; intro bad
        exact h.2 (cy.extend e.sym cx.1 bad)
      exact cx.2 (sameExit gate ⟨high,y,cy,e.sym⟩ h.1)
    exact ⟨.push h.1 e (fun a => ny a.2),ny⟩)
  exact k.2 Yc

theorem costConflict (e : B.gate E) (a : B.outside E X) (yc : B.center Y)
    (sep : Con G (fun t => ¬ B.center t) X F → False)
    (lowX : Best B o n false X) (lowY : Best B o n false Y)
    (highE : Best B o m true E) (highF : Best B o m true F) : False := by
  rcases Nat.le_total n m with h|h
  · exact cannotEnter e a yc.2 (lowX.avoidPair lowY highE (by decide) h)
  have ef := highE.avoidPair highF lowY (by decide) h
  exact sep (a.1.rev.cat (ef.mono (fun _ k c => k.2 (yc.block c))))

end Return.Graph

namespace Return.Graph
open Transfer
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {G : Tree} {B : Strip G} {W : Pair G} {D : Data} {T : Trails D}
variable (L : From W D T) {s e : Bool} {i j p u t : Nat}
include L

noncomputable def From.actual (L : From W D T) (hi : i ≤ D.n) (e : Bool) (le : D.z s i ≤ D.z s 0) :
    UpRecord (trace G s (W.pt i e)) (G.len (W.pt i e)) (D.z s i)
      (D.recd s i e) (D.head s i e) (D.ok s i e) := by
  have a := T.recs s i hi le e
  have eq : T.path s i e = trace G s (W.pt i e) := funext (L.path s i e)
  rw [eq,L.len] at a
  exact a

omit L in
theorem insideLevel (T : Trails D) (hi : i ≤ D.n) (e : Bool) (ok : D.ok s i e) :
    D.z s i ≤ D.z s 0 := by
  apply Classical.byContradiction; intro bad
  exact (T.skip s i hi (by omega) e).2.2 ok

theorem From.low (hi : i ≤ D.n) (ia : D.z B.s i = B.a) (ok : D.ok B.s i e)
    (le : D.recd B.s i e ≤ B.k) :
    B.endAt false (W.pt i e) ∧ Con G B.ins G.v (W.pt i e) ∧
      (D.recd B.s i e < B.k → B.center (W.pt i e)) := by
  have wi : i ≤ W.n := L.size ▸ hi
  have a : B.endAt false (W.pt i e) := (L.level B.s i wi e).symm.trans ia
  let U := L.actual hi e (insideLevel T hi e ok)
  have bounds : ∀ d, d ≤ G.len (W.pt i e) → B.ins (G.anc (W.pt i e) d) ∧
      height G B.s (G.anc (W.pt i e) d) ≤ D.recd B.s i e := by
    intro d l
    have mn := U.inn.mp ok d l
    have mx := U.maxRec d l (fun j h => U.inn.mp ok j (by omega))
    simp only [trace] at mn mx
    unfold Strip.ins
    omega
  have A := seg G B.ins (W.pt i e) 0 (by omega) (fun d _ l => (bounds d l).1)
  rw [G.root] at A
  refine ⟨a,A,fun lt => ⟨a,?_⟩⟩
  have c := seg G (B.clear false) (W.pt i e) 0 (by omega) (by
    intro d _ l
    have v := bounds d l
    exact ⟨v.1,show height G B.s (G.anc (W.pt i e) d) ≠ B.k from by omega⟩)
  rw [G.root] at c
  exact c

theorem From.inCenter (hi : i ≤ D.n) (cen : B.center (W.pt i e)) :
    D.z B.s i = B.a ∧ D.recd B.s i e < B.k := by
  have wi : i ≤ W.n := L.size ▸ hi
  have ia : D.z B.s i = B.a := (L.level B.s i wi e).trans cen.1
  have a : Con G (B.clear false) G.v (W.pt i e) := cen.2
  have le : D.z B.s i ≤ D.z B.s 0 := by
    rw [ia,L.level B.s 0 (by omega) e,W.beginAt]
    exact a.beg.1.1
  let U := L.actual hi e le
  have bound := a.all U.gl
  have h := U.hit
  unfold trace at h
  have k : height G B.s (G.anc (W.pt i e) U.g) ≠ B.k := bound.2
  have l := bound.1.2
  exact ⟨ia,by omega⟩

theorem From.through (ui : 0 < u) (ut : u < t) (tn : t ≤ D.n)
    (ta : D.z B.s t = B.a) (ok : D.ok B.s t e) (hd : D.head B.s t e < B.k) :
    Con G (fun w => ¬ B.center w) (W.pt t e) (W.pt u (!e)) → False := by
  intro conn
  have wn : t ≤ W.n := L.size ▸ tn
  let U := L.actual tn e (insideLevel T tn e ok)
  have notC := W.opposite e ui wn ut conn U.f U.fl
  have f := U.first
  unfold trace at f
  refine notC ⟨f.trans ta,?_⟩
  have p := interval (G:=G) (x:=W.pt t e) (P:=B.clear false) (c:=0) (by omega) U.fl (by
    intro d _ l
    have lo : D.z B.s t ≤ trace G B.s (W.pt t e) d := by
      by_cases eq : d=U.f
      · rw [eq,U.first]; omega
      exact Int.le_of_lt (U.pre d (by omega))
    have hi := U.maxHead d l
    simp only [trace] at lo hi
    refine ⟨⟨by omega,by omega⟩,?_⟩
    change height G B.s (G.anc (W.pt t e) d) ≠ B.k
    omega)
  rw [G.root] at p
  exact p

theorem From.exit (S : UnitStep D) (pu : p < u) (un : u ≤ D.n)
    (pa : D.z B.s p = B.a) (uk : D.z B.s u = B.k)
    (aa : Avoid D B.s p u B.a) (ak : Avoid D B.s p u B.k)
    (c : B.center (W.pt p e)) : B.gate (W.pt u e) := by
  have pn : p ≤ D.n := by omega
  have wn : u ≤ W.n := L.size ▸ un
  have t := B.lt
  have below : Avoid D (!B.s) p u (-B.k) := by
    intro w a b
    rw [S.neg]
    have := ak w a b
    omega
  have sc : Con G (B.clear false) (W.pt p e) (W.pt (u-1) e) := by
    apply W.segment e (by omega) (by omega)
    intro w l r
    have mn := oneSide S pn un aa ⟨u,by omega,by omega,by omega⟩ (t:=w) (by omega) (by omega)
    have mx := oneSide S pn un below
      ⟨p,by omega,by omega,by rw [S.neg]; omega⟩ (t:=w) (by omega) (by omega)
    rw [S.neg] at mx
    have ne : D.z B.s w ≠ B.k := by
      by_cases eq : w=p
      · subst w; omega
      exact ak w (by omega) (by omega)
    have eq := L.level B.s w (by omega) e
    exact ⟨⟨by omega,by omega⟩,show height G B.s (W.pt w e) ≠ B.k from by omega⟩
  have adj := W.step (u-1) (by omega) e
  rw [show u-1+1=u by omega] at adj
  exact ⟨(L.level B.s u wn e).symm.trans uk,_,Con.cat c.2 sc,adj⟩

end Return.Graph

namespace Return.Graph
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {G : Tree} {W : Pair G} {D : Data} {T : Trails D}

/-- The final separation test uses no supplied geodesic, quotient
    graph, class metric, designated first contacts or cut data. -/
theorem From.separate (L : From W D T) (S : UnitStep D) (M : Matched W) : Separation D := by
  intro s p q t a k qt tn A up hp small ta ht e head hit miss gone
  have ak : a < k := by
    have := (levelBounds T tn s e).1
    omega
  let B : Strip G := ⟨s,a,k,ak⟩
  have low : ∀ f, B.endAt false (W.pt t f) ∧ Con G B.ins G.v (W.pt t f) := by
    intro f
    have le : D.recd s t f ≤ k := by
      by_cases h : f=e
      · rw [h]; omega
      have h' : f = !e := by cases f <;> cases e <;> first | rfl | exact False.elim (h rfl)
      rw [h']; omega
    have h := L.low (B:=B) tn ta (ht f) le
    exact ⟨h.1,h.2.1⟩
  have yc := (L.low (B:=B) tn ta (ht (!e)) (Int.le_of_lt miss)).2.2 miss
  obtain ⟨v,pv,vq,vk⟩ := reach S (by omega) A ak up
  obtain ⟨u,uv,⟨pu,uk⟩,no⟩ := first (fun i => p < i ∧ D.z s i = k)
    (hi:=v) ⟨v,by omega,pv,vk⟩
  have gates : ∀ f, B.gate (W.pt u f) := by
    intro f
    have c := (L.low (B:=B) (by omega : p ≤ D.n) A.2.1 (hp f) (Int.le_of_lt (small f))).2.2 (small f)
    exact L.exit (B:=B) S pu (by omega) A.2.1 uk (fun w l r => A.2.2.2 w (by omega) (by omega))
      (fun w l r eq => no w (by omega) ⟨by omega,eq⟩) c
  have tw : t ≤ W.n := L.size ▸ tn
  have out : B.outside (W.pt u e) (W.pt t e) := by
    constructor
    · apply W.segment e (by omega) tw
      intro w l r cen
      obtain ⟨wa,sm⟩ := L.inCenter (by omega : w ≤ D.n) cen
      have ge := gone w (by omega) r wa
      change D.recd s w e < k at sm
      omega
    intro c
    have sm := (L.inCenter (B:=B) tn (e:=e) ⟨(low e).1,c⟩).2
    change D.recd s t e < k at sm
    omega
  obtain ⟨o,rank⟩ := M B (by
    intro b
    cases b
    · exact ⟨_,low e⟩
    exact ⟨_,(gates e).1,(gates e).ins⟩)
  obtain ⟨n,lower⟩ := rank t tw false low
  obtain ⟨m,upper⟩ := rank u (by omega) true (fun f => ⟨(gates f).1,(gates f).ins⟩)
  exact costConflict (gates e) out yc (L.through (B:=B) (by omega) (by omega) tn ta (ht e) head)
    (lower e) (lower (!e)) (upper e) (upper (!e))

/-- The return theorem on a rooted tree. The walks have the same
    heights, start together into distinct arms and never revisit the
    root before the last time. Assume matching minimum colour-change
    counts in each strip. If either walk returns, so does the other. -/
theorem together (W : Pair G) (M : Matched W) :
    W.pt W.n false = G.v ↔ W.pt W.n true = G.v := by
  obtain ⟨D,T,L,S⟩ := W.build
  obtain ⟨s,h⟩ := L.rising
  have init : ∀ e, T.len 0 e = 0 := by intro e; rw [L.len,W.beginAt,G.zero]
  have lastLevel : D.z s D.n = D.z s 0 := by
    rw [L.size,L.level s W.n (by omega) false,L.level s 0 (by omega) false,W.beginAt]
    simp only [height,W.close]
  have r := returnLocal T (withSeparation T S (L.separate S M)) init lastLevel h
  rwa [L.size,L.len,L.len,Tree.isRoot,Tree.isRoot] at r

#print axioms together
end Return.Graph
