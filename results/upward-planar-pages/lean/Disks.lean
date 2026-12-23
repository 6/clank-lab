import Std

/- Disks built by changes of boundary path.
   Indices count vertices INCLUDING the two end vertices.
   A face has two paths with disjoint interiors. Pad leaves a prefix
   and suffix unchanged. Surround places an inner strip between a and b,
   then applies an outer strip to the four vertices A,a,b,B. -/
namespace Upward

inductive Disk : Nat → Nat → Type where
  | face (i j : Nat) : Disk (i+2) (j+2)
  | pad (a : Nat) {m n : Nat} (d : Disk m n) (b : Nat) : Disk (a+m+b) (a+n+b)
  | glue {m n k : Nat} (d : Disk m n) (e : Disk n k) : Disk m k
  | flip {m n : Nat} (d : Disk m n) : Disk n m
  | surround {m : Nat} (d : Disk m 2) (e : Disk 4 2) : Disk (m+2) 2

abbrev SetV := Nat → Prop
abbrev Path := List Nat

structure Layout (p : Nat) where
  E : Nat → Nat → Prop
  page : Nat → Nat → Fin p
  up : ∀ {a b}, E a b → a < b
  legal : ∀ {a b c d}, E a c → E b d → a < b → b < c → c < d →
    page a c ≠ page b d

variable {p m n k : Nat} (g : Layout p)

def Chain : Path → Prop
  | a :: b :: tail => g.E a b ∧ Chain (b :: tail)
  | _ => True

structure Side (U : SetV) (n : Nat) (l : Path) : Prop where
  len : l.length = n
  path : Chain g l
  mem : ∀ x ∈ l, U x

/-- Necessary conditions on a layout of a disk. U contains its vertices.
We relax freshness except where the argument needs it. -/
def Fits : {m n : Nat} → Disk m n → Path → Path → SetV → Prop
  | m, n, d, l, r, U => Side g U m l ∧ Side g U n r ∧
    match d with
    | .face _ _ => ∃ a b i j, l = a :: i ++ [b] ∧ r = a :: j ++ [b]
    | .pad a d b => ∃ i j v w : Path, i.length = a ∧ j.length = b ∧
        l = i ++ v ++ j ∧ r = i ++ w ++ j ∧ Fits d v w U
    | .glue d e => ∃ v, Fits d l v U ∧ Fits e v r U
    | .flip d => Fits d r l U
    | .surround d e => ∃ A a b B mid, ∃ V W : SetV,
        l = A :: mid ++ [B] ∧ r = [A,B] ∧
        Fits d mid [a,b] V ∧ Fits e [A,a,b,B] r W ∧
        (∀ x, V x → U x) ∧ (∀ x, W x → U x) ∧
        (∀ x, V x → W x → x = a ∨ x = b)

def Claim := ∀ p : Nat, ∃ n, ∃ d : Disk n 2,
  ¬ ∃ (g : Layout p) (l r : Path) (U : SetV), Fits g d l r U


def Rich (k L S H R : Nat) : Prop :=
  ∃ colors : List (Fin p), colors.Nodup ∧ k < colors.length ∧
    ∀ c ∈ colors, ∃ a b, L ≤ a ∧ a ≤ S ∧ H ≤ b ∧ b ≤ R ∧ g.E a b ∧ g.page a b = c

def Bundle (p k n : Nat) (d : Disk (n+n+4) 2) : Prop :=
  ∀ (g : Layout p) l r U, Fits g d l r U →
    ∃ A B S H, ∃ ts hs : Path, l = A :: ts ++ [S,H] ++ hs ++ [B] ∧
      ts.length = n ∧ hs.length = n ∧ r = [A,B] ∧ Rich g k A S H B

def Built (p k : Nat) := ∃ n, ∃ d : Disk (n+n+4) 2, Bundle p k n d

structure Inputs : Prop where
  start : ∀ p, Built p 0
  step : ∀ p k, Built p k → Built p (k+1)
  cap : ∀ p (g : Layout p) L S H R, ¬ Rich g p L S H R

theorem main_of_inputs (h : Inputs) : Claim := by
  intro p
  have all : ∀ k, Built p k := by
    intro k
    induction k with
    | zero => exact h.start p
    | succ k ih => exact h.step p k ih
  obtain ⟨n,d,hd⟩ := all p
  refine ⟨_,d,?_⟩
  rintro ⟨g,l,r,U,hl⟩
  obtain ⟨A,B,S,H,_,_,_,_,_,_,many⟩ := hd g l r U hl
  exact h.cap p g A S H B many


variable {g}
theorem allFin (c : Fin p) : c ∈ List.finRange p := by
  apply List.mem_iff_get.mpr
  exact ⟨⟨c.val, by simp⟩, by simp [List.get_eq_getElem]⟩

theorem countFilters {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).length + (xs.filter (fun x => !(f x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h] <;> omega

theorem monoSub {α β : Type} [DecidableEq β] (f : α → β) (d : Nat)
    (palette : List β) (xs : List α) (covers : ∀ x ∈ xs, f x ∈ palette)
    (many : d * palette.length < xs.length) :
    ∃ ys : List α, ys.Sublist xs ∧ d < ys.length ∧ ∃ c, ∀ y ∈ ys, f y = c := by
  induction palette generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at many
    | cons x xs => exact absurd (covers x (by simp)) (by simp)
  | cons c cs ih =>
    let pred := fun x => decide (f x = c)
    by_cases h : d < (xs.filter pred).length
    · refine ⟨_, List.filter_sublist, h, c, ?_⟩
      intro y hy
      exact of_decide_eq_true (List.mem_filter.mp hy).2
    have hc := countFilters pred xs
    rw [List.length_cons, Nat.mul_succ] at many
    obtain ⟨ys,s,k,t⟩ := ih (xs.filter fun x => !(pred x)) (by
      intro x hx
      simp [pred] at hx
      exact (List.mem_cons.mp (covers x hx.1)).resolve_left hx.2) (by omega)
    exact ⟨ys, s.trans List.filter_sublist, k, t⟩

theorem cap (p : Nat) (g : Layout p) (L S H R : Nat) : ¬ Rich g p L S H R := by
  rintro ⟨cs,nd,more,_⟩
  obtain ⟨ys,sub,len,c,all⟩ := monoSub id 1 (List.finRange p) cs
    (fun x _ => allFin x) (by simpa)
  have hn := nd.sublist sub
  match ys with
  | [] | [_] => simp at len
  | x::y::zs =>
    have hx : x = c := all x (by simp)
    have hy : y = c := all y (by simp)
    simp [hx,hy] at hn

theorem start (p : Nat) : Built p 0 := by
  refine ⟨0,.face 2 0,?_⟩
  intro g l r U h
  rw [Fits] at h
  obtain ⟨hl,hr,a,b,i,j,rfl,rfl⟩ := h
  have hi : i.length = 2 := by have := hl.len; simp at this; omega
  have hj : j = [] := by have := hr.len; simp at this; simpa using this
  subst j
  match i with
  | [s,t] =>
    refine ⟨a,b,s,t,[],[],rfl,rfl,rfl,rfl,[g.page a b],by simp,by simp,?_⟩
    intro c hc
    simp at hc
    have e := hl.path
    simp [Chain] at e
    exact ⟨a,b, Nat.le_refl _, Nat.le_of_lt (g.up e.1),
      Nat.le_of_lt (g.up e.2.2), Nat.le_refl _, hr.path.1, hc.symm⟩
  | [] | [_] | _::_::_::_ => simp at hi

variable {i j l r : Path} {U : SetV} {a b t : Nat} {d : Disk m n}

def splice {h : Nat} (d : Disk m n) (e : Disk k h)
    (he : n = k := by omega) : Disk m h := .glue d (he.symm ▸ e)

theorem Fits.cut {h : Nat} {e : Disk k h} {he : n = k}
    (f : Fits g (splice d e he) l r U) :
    ∃ v, Fits g d l v U ∧ Fits g e v r U := by
  subst k
  unfold splice at f
  rw [Fits] at f
  exact f.2.2

theorem Fits.sides (h : Fits g d l r U) : Side g U m l ∧ Side g U n r := by
  rw [Fits.eq_def] at h
  exact ⟨h.1,h.2.1⟩

theorem Fits.unpad (h : Fits g (.pad a d b) l r U)
    (i v j : Path) (hl : l = i ++ v ++ j := by simp [*])
    (hi : i.length = a := by simp [*] <;> omega)
    (hj : j.length = b := by simp [*] <;> omega) :
    ∃ w, r = i ++ w ++ j ∧ Fits g d v w U := by
  rw [Fits] at h
  obtain ⟨_,_,ip,jp,vp,wp,hip,hjp,e,rfl,f⟩ := h
  rw [hl] at e
  have he := congrArg List.length e
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨rfl,hv⟩ := List.append_inj e (by omega)
  simp only [List.length_append] at he
  obtain ⟨rfl,rfl⟩ := List.append_inj hv (by omega)
  exact ⟨_,rfl,f⟩

theorem ends {x y : Nat} (he : a :: i ++ [b] = x :: j ++ [y]) :
    a = x ∧ b = y ∧ i = j := by
  simp only [List.cons_append,List.cons.injEq] at he
  have H := congrArg List.length he.2
  simp at H
  obtain ⟨rfl,e⟩ := List.append_inj he.2 H
  exact ⟨he.1,by simpa using e,rfl⟩

theorem Fits.face {s z : Nat} (f : Fits g (.face s z) l r U)
    (x y : Nat) (v : Path) (hl : l = x :: v ++ [y] := by simp [*]) :
    ∃ w : Path, r = x :: w ++ [y] ∧ w.length = z := by
  rw [Fits] at f
  obtain ⟨_,hr,c,e,i,j,hi,rfl⟩ := f
  obtain ⟨rfl,rfl,_⟩ := ends (hi.symm.trans hl)
  have := hr.len
  simp at this
  exact ⟨_,rfl,by omega⟩

theorem pathGap {xs ys : Path} (h : Chain g (a :: xs ++ b :: ys)) :
    a < b ∧ Chain g (b :: ys) := by
  induction xs generalizing a with
  | nil => exact ⟨g.up h.1,h.2⟩
  | cons x xs ih =>
    obtain ⟨lt,tail⟩ := ih h.2
    exact ⟨Nat.lt_trans (g.up h.1) lt,tail⟩

theorem two {xs : Path} (h : xs.length = 2) : ∃ x y, xs = [x,y] := by
  match xs with
  | [x,y] => exact ⟨x,y,rfl⟩
  | [] | [_] | _::_::_::_ => simp at h

theorem split2 {xs : Path} (h : xs.length = n+2) :
    ∃ x y, ∃ ys : Path, xs = x :: ys ++ [y] ∧ ys.length = n := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    have he : (xs.drop n).length = 1 := by simp at h; simp; omega
    have : ∃ y, xs.drop n = [y] := by
      generalize xs.drop n = w at *
      match w with
      | [y] => exact ⟨y,rfl⟩
      | [] | _::_::_ => simp at he
    obtain ⟨y,hy⟩ := this
    refine ⟨x,y,xs.take n,?_,?_⟩
    · rw [← hy,List.cons_append,List.take_append_drop]
    · simp at h; simp; omega

theorem Fits.reduce {s : Nat} (f : Fits g (.pad a (.face s 0) b) l r U)
    (i : Path) (x : Nat) (v : Path) (y : Nat) (j : Path)
    (hl : l = i ++ (x :: v ++ [y]) ++ j := by simp [*])
    (hi : i.length = a := by simp [*] <;> omega)
    (hj : j.length = b := by simp [*] <;> omega) :
    r = i ++ [x,y] ++ j ∧ g.E x y := by
  obtain ⟨w,rfl,fw⟩ := f.unpad i (x :: v ++ [y]) j hl hi hj
  obtain ⟨u,rfl,hu⟩ := fw.face x y v rfl
  have : u = [] := by simpa using hu
  subst u
  exact ⟨rfl,fw.sides.2.path.1⟩

theorem Fits.insert {s : Nat} (f : Fits g (.pad a (.face 0 s) b) l r U)
    (i : Path) (x y : Nat) (j : Path)
    (hl : l = i ++ [x,y] ++ j := by simp [*])
    (hi : i.length = a := by simp [*] <;> omega)
    (hj : j.length = b := by simp [*] <;> omega) :
    ∃ vs : Path, vs.length = s ∧ r = i ++ (x :: vs ++ [y]) ++ j := by
  obtain ⟨w,rfl,fw⟩ := f.unpad i [x,y] j hl hi hj
  obtain ⟨u,rfl,hu⟩ := fw.face x y [] rfl
  exact ⟨_,hu,rfl⟩

theorem Fits.front {s : Nat} (f : Fits g (.pad 0 (.face 0 (s+2)) b) l r U)
    (x : Nat) (xs : Path) (hl : l = x :: xs) (h : xs.length = b+1) :
    ∃ D d, ∃ ds : Path, ds.length = s ∧ r = x :: D :: ds ++ d :: xs := by
  cases xs with
  | nil => simp at h
  | cons y ys =>
    obtain ⟨z,hz,rfl⟩ := f.insert [] x y ys hl rfl (by simpa using h)
    obtain ⟨D,d,ds,rfl,he⟩ := split2 hz
    exact ⟨D,d,ds,he,by simp⟩

theorem Fits.back {s : Nat} (f : Fits g (.pad a (.face 0 (s+2)) 0) l r U)
    (xs : Path) (y : Nat) (hl : l = xs ++ [y]) (h : xs.length = a+1) :
    ∃ W w, ∃ ws : Path, ws.length = s ∧ r = xs ++ W :: ws ++ [w,y] := by
  obtain ⟨x,v,hv,hx⟩ : ∃ x, ∃ v : Path, xs = v ++ [x] ∧ v.length = a := by
    obtain ⟨_,x,v,e,hv⟩ := split2 (n := a) (xs := 0::xs) (by simp [h])
    exact ⟨x,v,(List.cons.inj e).2,hv⟩
  subst xs
  obtain ⟨z,hz,rfl⟩ := f.insert v x y [] (by simp [hl]) hx rfl
  obtain ⟨W,w,ws,rfl,he⟩ := split2 hz
  exact ⟨W,w,ws,he,by simp⟩

def wing (i j : Nat) (d : Disk (n+n+4) 2) : Disk (2+(i+j+1)) 2 :=
  splice (.pad 0 (.face 0 (n+2)) (i+j+1))
  (splice (.pad (i+j+n+3) (.face 0 (n+2)) 0)
  (splice (.pad (n+2) (.face i 0) (j+n+3))
  (splice (.pad (n+3) (.face j 0) (n+2))
  (splice (.pad (n+2) (.face 1 0) (n+2))
  (splice (.pad 1 d 1) (.face 2 0))))))



theorem Bundle.use {d : Disk (n+n+4) 2} (h : Bundle p k n d)
    (f : Fits g d l r U) (D t W w : Nat) (ds ws : Path)
    (hl : l = D :: ds ++ [t,W] ++ ws ++ [w])
    (hd : ds.length = n) :
    r = [D,w] ∧ Rich g k D t W w := by
  obtain ⟨A,B,S,H,ts,hs,h1,h2,_,rfl,h4⟩ := h g l r U f
  obtain ⟨rfl,rfl,h5⟩ := ends (i := ts ++ [S,H] ++ hs) (j := ds ++ [t,W] ++ ws)
    (a := A) (b := B) (x := D) (y := w) (by simpa using h1.symm.trans hl)
  simp only [List.append_assoc] at h5
  have hh := List.append_inj_right h5 (h2.trans hd.symm)
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at hh
  rw [← hh.1,← hh.2.1]
  exact ⟨rfl,h4⟩

theorem pathTake (xs : Path) {ys : Path} (h : Chain g (a :: xs ++ b :: ys)) :
    Chain g (a :: xs ++ [b]) := by
  induction xs generalizing a with
  | nil => exact ⟨h.1,trivial⟩
  | cons x xs ih => exact ⟨h.1,ih h.2⟩

theorem wingSpec {d : Disk (n+n+4) 2} (h : Bundle p k n d)
    (f : Fits g (wing a b d) l r U) (A u B : Nat) (i j : Path)
    (hl : l = A :: i ++ u :: j ++ [B]) (hi : i.length = a) (hj : j.length = b) :
    r = [A,B] ∧ g.E A B ∧
    ∃ D t W w, Rich g k D t W w ∧ A < D ∧ D < t ∧
      Chain g (t :: i ++ [u]) ∧ Chain g (u :: j ++ [W]) ∧
      W < w ∧ w < B ∧ g.E t u ∧ g.E u W := by
  unfold wing at f
  obtain ⟨_,f1,ff⟩ := f.cut
  obtain ⟨_,f2,ff⟩ := ff.cut
  obtain ⟨_,f3,ff⟩ := ff.cut
  obtain ⟨_,f4,ff⟩ := ff.cut
  obtain ⟨_,f5,ff⟩ := ff.cut
  obtain ⟨_,f6,f7⟩ := ff.cut
  obtain ⟨D,t,ds,hd,rfl⟩ := f1.front A (i ++ u::j ++ [B]) (by simp [hl])
    (by simp [hi,hj]; omega)
  obtain ⟨W,w,ws,hw,rfl⟩ := f2.back (A :: D :: ds ++ t :: i ++ u :: j) B
    (by simp) (by simp [hd,hi,hj]; omega)
  obtain ⟨rfl,etu⟩ := f3.reduce (A :: D :: ds) t i u (j ++ W::ws ++ [w,B])
    (by simp) (by simp [hd]) (by simp [hj,hw]; omega)
  obtain ⟨rfl,euw⟩ := f4.reduce (A :: D :: ds ++ [t]) u j W (ws ++ [w,B])
    (by simp) (by simp [hd]) (by simp [hw])
  obtain ⟨rfl,_⟩ := f5.reduce (A :: D :: ds) t [u] W (ws ++ [w,B])
    (by simp) (by simp [hd]) (by simp [hw])
  obtain ⟨v,rfl,fv⟩ := f6.unpad [A] (D :: ds ++ [t,W] ++ ws ++ [w]) [B]
    (by simp) rfl rfl
  obtain ⟨rfl,rich⟩ := h.use fv D t W w ds ws rfl hd
  obtain ⟨q,rfl,hq⟩ := f7.face A B [D,w] rfl
  have : q = [] := by simpa using hq
  subst q
  have c := f2.sides.2.path
  simp only [List.cons_append,List.append_assoc] at c
  have g1 := g.up c.1
  have g2 := pathGap (xs := ds) c.2
  have g3 := pathGap (xs := i) g2.2
  have g4 := pathGap (xs := j) g3.2
  have g5 := pathGap (xs := ws) g4.2
  exact ⟨rfl, f7.sides.2.path.1, D,t,W,w,rich,g1,g2.1,
    pathTake i g2.2, pathTake j g3.2, g5.1,g.up g5.2.1,etu,euw⟩

structure Sector (g : Layout p) (k : Nat) where
  A : Nat
  D : Nat
  t : Nat
  a : Nat
  L : Nat
  s : Nat
  u : Nat
  W : Nat
  w : Nat
  x : Nat
  Z : Nat
  z : Nat
  v : Nat
  y : Nat
  Y : Nat
  b : Nat
  h : Nat
  H : Nat
  B : Nat
  order : A < D ∧ D < t ∧ t < a ∧ a < L ∧ L < s ∧ s < u ∧
    u < W ∧ W < w ∧ w < x ∧ x < Z ∧ Z < z ∧ z < v ∧ v < y ∧
    y < Y ∧ Y < b ∧ b < h ∧ h < H ∧ H < B
  ax : g.E A x
  xb : g.E x B
  tu : g.E t u
  ux : g.E u x
  xv : g.E x v
  vh : g.E v h
  ab : g.E a b
  left : Rich g k D t W w
  middle : Rich g k L s y Y
  right : Rich g k Z z h H

def sector (d : Disk (n+n+4) 2) : Disk 4 2 :=
  splice (.pad 1 (.face 0 2) 1)
  (splice (.pad 2 (.flip d) 2)
  (splice (.pad (n+3) (.face 0 3) (n+3))
  (splice (.pad 0 (wing (n+3) 0 d) (n+5))
  (splice (.pad 1 (wing 0 (n+3) d) 0) (.face 1 0)))))

def InU (U : SetV) (q : Sector g k) := U q.u ∧ U q.x ∧ U q.v

theorem sectorSpec {d : Disk (n+n+4) 2} (h : Bundle p k n d)
    {A B : Nat} (f : Fits g (sector d) [A,a,b,B] r U) :
    ∃ q : Sector g k, q.A = A ∧ q.a = a ∧ q.b = b ∧ q.B = B ∧ InU U q := by
  unfold sector at f
  obtain ⟨_,f1,ff⟩ := f.cut
  obtain ⟨_,f2,ff⟩ := ff.cut
  obtain ⟨_,f3,ff⟩ := ff.cut
  obtain ⟨_,f4,ff⟩ := ff.cut
  obtain ⟨_,f5,_⟩ := ff.cut
  obtain ⟨pair,hlen,rfl⟩ := f1.insert [A] a b [B] rfl rfl rfl
  obtain ⟨L,Y,rfl⟩ := two hlen
  obtain ⟨l,rfl,hf⟩ := f2.unpad [A,a] [L,Y] [b,B] rfl rfl rfl
  rw [Fits] at hf
  obtain ⟨L',Y',s,y,ls,ys,rfl,hl,hy,he,rich⟩ := h g _ _ _ hf.2.2
  simp at he
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨xs,hxs,rfl⟩ := f3.insert (A::a::L::ls) s y (ys ++ [Y,b,B])
    (by simp) (by simp [hl]) (by simp [hy])
  obtain ⟨u,x,v,rfl⟩ : ∃ u x v, xs = [u,x,v] := by
    match xs with
    | [u,x,v] => exact ⟨u,x,v,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hxs
  obtain ⟨p1,rfl,w1⟩ := f4.unpad [] (A::a::L::ls ++ [s,u,x])
    (v::y::ys ++ [Y,b,B]) (by simp) rfl (by simp [hy])
  obtain ⟨rfl,ax,D,t,W,w,left,g1,g2,c1,c2,g8,g9,tu,uw⟩ :=
    wingSpec h w1 A u x (a::L::ls ++ [s]) [] (by simp) (by simp [hl]) rfl
  obtain ⟨p2,rfl,w2⟩ := f5.unpad [A] (x::v::y::ys ++ [Y,b,B]) [] (by simp) rfl rfl
  obtain ⟨rfl,xb,Z,z,H,K,right,g10,g11,c3,c4,g17,g18,zv,vh⟩ :=
    wingSpec h w2 x v B [] (y::ys ++ [Y,b]) (by simp) rfl (by simp [hy])
  simp only [List.cons_append,List.append_assoc,List.nil_append] at c1 c4
  have g5 := pathGap (xs := ls) c1.2.2
  have g14 := pathGap (xs := ys) c4.2
  have cc := f3.sides.2.path
  simp only [List.cons_append,List.append_assoc,List.nil_append] at cc
  have g6 := (pathGap (xs := ls) cc.2.2).2.2
  refine ⟨⟨A,D,t,a,L,s,u,W,w,x,Z,z,v,y,Y,b,H,K,B,
    ⟨g1,g2,g.up c1.1,g.up c1.2.1,g5.1,g.up g5.2.1,
    g.up uw,g8,g9,g10,g11,g.up zv,g.up c4.1,g14.1,g.up g14.2.1,
    g.up g14.2.2.1,g17,g18⟩,ax,xb,tu,g6.1,g6.2.1,vh,
    f1.sides.1.path.2.1,left,rich,right⟩,rfl,rfl,rfl,rfl,?_⟩
  exact ⟨f3.sides.2.mem u (by simp),f3.sides.2.mem x (by simp),
    f3.sides.2.mem v (by simp)⟩

variable {q q' : Sector g k}

def Inside (L S H R : Nat) (q : Sector g k) :=
  L ≤ q.A ∧ q.a ≤ S ∧ H ≤ q.b ∧ q.B ≤ R

def Outer (q q' : Sector g k) :=
  q.a < q'.A ∧ q'.B < q.b ∧ q.u ≠ q'.u ∧ q.x ≠ q'.x ∧ q.v ≠ q'.v

theorem Sector.basic (q : Sector g k) :
    q.A < q.t ∧ q.t < q.a ∧ q.a < q.u ∧ q.u < q.x ∧
    q.x < q.v ∧ q.v < q.b ∧ q.b < q.h ∧ q.h < q.B := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := q.order
  omega

def nest (d : Disk (n+n+4) 2) : (m : Nat) → Disk (m*2+m*2+4) 2
  | 0 => .face 2 0
  | m+1 => by
    rw [show (m+1)*2+(m+1)*2+4 = m*2+m*2+4+2+2 by omega]
    exact .surround (.surround (nest d m) (.face 2 0)) (sector d)

theorem unnest {d : Disk (n+n+4) 2}
    (f : Fits g (nest d (m+1)) l r U) :
    Fits g (.surround (.surround (nest d m) (.face 2 0)) (sector d)) l r U := by
  rw [nest] at f
  have castBack : ∀ {i j : Nat} {d : Disk j 2} (he : i = j) {e : Disk i 2 = Disk j 2},
      Fits g (e.mpr d) l r U → Fits g d l r U := by
    intro i j dd he e h
    subst i
    exact h
  exact castBack (by omega) f

theorem nested {d : Disk (n+n+4) 2} (h : Bundle p k n d)
    (f : Fits g (nest d m) l r U) :
    ∃ A B S H, ∃ ts hs : Path, l = A :: ts ++ [S,H] ++ hs ++ [B] ∧
      ts.length = m*2 ∧ hs.length = m*2 ∧ r = [A,B] ∧ S < H ∧
      ∃ qs : List (Sector g k), qs.length = m ∧ qs.Pairwise Outer ∧
        ∀ q ∈ qs, Inside A S H B q ∧ InU U q := by
  induction m generalizing l r U with
  | zero =>
    rw [nest,Fits] at f
    obtain ⟨hl,hr,A,B,i,j,rfl,rfl⟩ := f
    obtain ⟨S,H,rfl⟩ := two (xs := i) (by have := hl.len; simp at this; omega)
    have : j = [] := by have := hr.len; simp at this; simpa using this
    subst j
    exact ⟨A,B,S,H,[],[],rfl,rfl,rfl,rfl,g.up hl.path.2.1,[],rfl,.nil,by simp⟩
  | succ m ih =>
    have fo := unnest f
    rw [Fits] at fo
    obtain ⟨_,_,A,a,b,B,mid,V,W,rfl,rfl,fi,fs,hv,hw,sep⟩ := fo
    obtain ⟨q,rfl,rfl,rfl,rfl,mem⟩ := sectorSpec h fs
    rw [Fits] at fi
    obtain ⟨_,_,A,C,D,B,inner,V',W',rfl,he,fn,fb,hv',_,_⟩ := fi
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨C',D',S,H,ts,hs,rfl,ht,hh,he,sh,qs,hq,pair,inside⟩ := ih fn
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    have aa := g.up fb.sides.1.path.1
    have bb := g.up fb.sides.1.path.2.2.1
    have cc := fn.sides.1.path
    simp only [List.cons_append,List.append_assoc,List.nil_append] at cc
    have cs := pathGap (xs := ts) cc
    have hd := pathGap (xs := hs) cs.2.2
    refine ⟨q.A,q.B,S,H,q.a::C::ts,hs ++ [D,q.b],by simp,by simp [ht]; omega,
      by simp [hh]; omega,rfl,sh,q::qs,by simp [hq],List.pairwise_cons.mpr ⟨?_,pair⟩,?_⟩
    · intro t mt
      obtain ⟨⟨_,_,_,_⟩,tu,tx,tv⟩ := inside t mt
      obtain ⟨qu,qx,qv⟩ := mem
      have dis : ∀ x y, W x → V' y → q.a < x → x < q.b → x ≠ y := by
        intro x y wx vy _ _ eq
        subst y
        have := sep x (hv' x vy) wx
        omega
      obtain ⟨_,_,_,_,_,_,_,_⟩ := q.basic
      exact ⟨by omega,by omega,dis _ _ qu tu (by omega) (by omega),
        dis _ _ qx tx (by omega) (by omega),dis _ _ qv tv (by omega) (by omega)⟩
    · intro t mt
      rcases List.mem_cons.mp mt with rfl|mt
      · obtain ⟨mu,mx,mv⟩ := mem
        exact ⟨⟨by omega,by omega,by omega,by omega⟩,hw _ mu,hw _ mx,hw _ mv⟩
      · obtain ⟨⟨_,_,_,_⟩,tu,tx,tv⟩ := inside t mt
        obtain ⟨_,_,_,_,_,_,_,_⟩ := q.basic
        exact ⟨⟨by omega,by omega,by omega,by omega⟩,
          hv _ (hv' _ tu),hv _ (hv' _ tx),hv _ (hv' _ tv)⟩

abbrev Record6 (p : Nat) := Fin p × Fin p × Fin p × Fin p × Fin p × Fin p

def record (q : Sector g k) : Record6 p :=
  (g.page q.A q.x, g.page q.x q.B, g.page q.t q.u, g.page q.u q.x,
    g.page q.x q.v, g.page q.v q.h)

def crossProd {α β : Type} (s : List α) (t : List β) :=
  s.flatMap fun a => t.map fun b => (a,b)

theorem prodMem {α β : Type} {x : α} {y : β} {s : List α} {t : List β}
    (h : x ∈ s) (e : y ∈ t) : (x,y) ∈ crossProd s t :=
  List.mem_flatMap.mpr ⟨x,h,List.mem_map.mpr ⟨y,e,rfl⟩⟩

def palette (p : Nat) : List (Record6 p) :=
  let t := List.finRange p
  crossProd t (crossProd t (crossProd t (crossProd t (crossProd t t))))

theorem covers (q : Sector g k) : record q ∈ palette p :=
  prodMem (allFin _) (prodMem (allFin _) (prodMem (allFin _)
    (prodMem (allFin _) (prodMem (allFin _) (allFin _)))))

theorem escape {P M Q P' M' Q' : Nat}
    (a : g.E P M) (b : g.E M Q) (a' : g.E P' M') (b' : g.E M' Q')
    (left : P < P') (right : Q' < Q) (dif : M ≠ M')
    (f : g.page P M = g.page P' M') (s : g.page M Q = g.page M' Q') :
    M ≤ P' ∨ Q' ≤ M := by
  by_cases h : M < M'
  · by_cases h1 : P' < M
    · exact False.elim (g.legal a a' left h1 h f)
    · omega
  · by_cases h2 : M < Q'
    · exact False.elim (g.legal b' b (by omega) h2 right s.symm)
    · omega

theorem outerEscape (o : Outer q q') (e : record q = record q') :
    q.x ≤ q'.A ∨ q'.B ≤ q.x := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := q.basic
  obtain ⟨_,_,_,dx,_⟩ := o
  simp [record] at e
  exact escape q.ax q.xb q'.ax q'.xb (by omega) (by omega) dx e.1 e.2.1

theorem addPage {L S H R L' S' H' R' : Nat}
    (rich : Rich g k L' S' H' R') (e : g.E a b)
    (f : L ≤ a ∧ a ≤ S ∧ H ≤ b ∧ b ≤ R)
    (narrow : L ≤ L' ∧ S' ≤ S ∧ H ≤ H' ∧ R' ≤ R)
    (cut : (a < L' ∧ S' < b ∧ b < H') ∨ (S' < a ∧ a < H' ∧ R' < b)) :
    Rich g (k+1) L S H R := by
  obtain ⟨xs,nd,len,real⟩ := rich
  obtain ⟨_,_,_,_⟩ := narrow
  refine ⟨g.page a b :: xs, List.nodup_cons.mpr ⟨?_,nd⟩,
    by simp; omega,?_⟩
  · intro hc
    obtain ⟨u,v,_,_,_,_,edge,eq⟩ := real _ hc
    rcases cut with ⟨_,_,_⟩|⟨_,_,_⟩
    · exact g.legal e edge (by omega) (by omega) (by omega) eq.symm
    · exact g.legal edge e (by omega) (by omega) (by omega) eq
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨a,b,f.1,f.2.1,f.2.2.1,f.2.2.2,e,rfl⟩
    · obtain ⟨u,v,_,_,_,_,edge,eq⟩ := real c hc
      exact ⟨u,v,by omega,by omega,by omega,by omega,edge,eq⟩

variable {L S H R : Nat}

theorem force (sh : S < H) (o : Outer q q') (e : record q = record q')
    (iq : Inside L S H R q) (iq' : Inside L S H R q')
    (same : (q.x < S ∧ q'.x < S) ∨ (H < q.x ∧ H < q'.x)) :
    Rich g (k+1) L S H R := by
  have first := outerEscape o e
  simp [record] at e
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := q.order
  obtain ⟨_,_,_,_,_,_,_,_⟩ := q'.basic
  obtain ⟨_,_,_,_⟩ := iq
  obtain ⟨_,_,_,_⟩ := iq'
  obtain ⟨_,_,du,_,dv⟩ := o
  obtain ⟨_,_,eu,ex,ev,eh⟩ := e
  rcases same with ⟨_,_⟩|⟨_,_⟩
  · have h := escape q.xv q.vh q'.xv q'.vh (by omega) (by omega) dv ev eh
    rcases h with h|h
    · apply addPage q.right q.ab <;> omega
    · apply addPage q.middle q.xb <;> omega
  · have h := escape q.tu q.ux q'.tu q'.ux (by omega) (by omega) du eu ex
    rcases h with h|h
    · apply addPage q.middle q.ax <;> omega
    · apply addPage q.left q.ab <;> omega

theorem four {q₁ q₂ q₃ q₄ : Sector g k} {qs : List (Sector g k)}
    (sh : S < H) (pa : (q₁::q₂::q₃::q₄::qs).Pairwise Outer)
    (each : ∀ q ∈ q₁::q₂::q₃::q₄::qs, Inside L S H R q)
    (eq : ∀ q ∈ q₁::q₂::q₃::q₄::qs, record q = record q₄) :
    Rich g (k+1) L S H R := by
  have i₁ := each q₁ (by simp)
  have i₂ := each q₂ (by simp)
  have i₃ := each q₃ (by simp)
  have i₄ := each q₄ (by simp)
  have e₁ := eq q₁ (by simp)
  have e₂ := eq q₂ (by simp)
  have e₃ := eq q₃ (by simp)
  simp only [List.pairwise_cons] at pa
  obtain ⟨o₁,o₂,o₃,_⟩ := pa
  have side : ∀ q : Sector g k, Outer q q₄ → record q = record q₄ →
      q.x < S ∨ H < q.x := by
    intro q ho he
    have := outerEscape ho he
    obtain ⟨_,_,_,_⟩ := i₄
    obtain ⟨_,_,_,_,_,_,_,_⟩ := q₄.basic
    omega
  have s₁ := side q₁ (o₁ q₄ (by simp)) e₁
  have s₂ := side q₂ (o₂ q₄ (by simp)) e₂
  have s₃ := side q₃ (o₃ q₄ (by simp)) e₃
  by_cases same : (q₁.x < S ∧ q₂.x < S) ∨ (H < q₁.x ∧ H < q₂.x)
  · exact force sh (o₁ q₂ (by simp)) (e₁.trans e₂.symm) i₁ i₂ same
  by_cases other : (q₁.x < S ∧ q₃.x < S) ∨ (H < q₁.x ∧ H < q₃.x)
  · exact force sh (o₁ q₃ (by simp)) (e₁.trans e₃.symm) i₁ i₃ other
  exact force sh (o₂ q₃ (by simp)) (e₂.trans e₃.symm) i₂ i₃ (by omega)

theorem step (p k : Nat) : Built p k → Built p (k+1) := by
  rintro ⟨n,d,h⟩
  let m := 3 * (palette p).length + 1
  refine ⟨m*2, nest d m, ?_⟩
  intro g l r U f
  obtain ⟨A,B,S,H,ts,hs,hl,ht,hh,hr,sh,qs,hq,pair,inside⟩ := nested h f
  refine ⟨A,B,S,H,ts,hs,hl,ht,hh,hr,?_⟩
  obtain ⟨ys,sub,len,c,all⟩ := monoSub record 3 (palette p) qs
    (fun q _ => covers q) (by rw [hq]; exact Nat.lt_succ_self _)
  match ys with
  | q₁::q₂::q₃::q₄::qs' =>
    exact four sh (pair.sublist sub) (fun q hq => (inside q (sub.subset hq)).1)
      (fun q hq => (all q hq).trans (all q₄ (by simp)).symm)
  | [] | [_] | [_,_] | [_,_,_] => simp at len

theorem unbounded : Claim := main_of_inputs ⟨start,step,cap⟩

end Upward
