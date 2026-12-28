-- The coloring search: programs only.

namespace SubcubicPacking.Search
set_option autoImplicit false

/-! ### The Alon–Tarsi test -/

/-- The exponent of variable `v` in a monomial packed in base eight. -/
def dig (k v : Nat) : Nat := (k >>> (3*v)) % 8

abbrev Pol := List (Nat × Int)

/-- Multiply by `s` times the variable `v`, dropping monomials that reach the bound `c`. -/
def shift (p : Pol) (v c : Nat) (s : Int) : Pol :=
  p.filterMap fun (k,a) => if dig k v + 1 < c then some (k + 1 <<< (3*v),s*a) else none

/-- Merge two polynomials whose monomials are in increasing order, in at most the given number of steps. -/
def mergeIn : Nat → Pol → Pol → Pol
  | 0,p,q => p ++ q
  | _+1,[],q => q
  | _+1,p,[] => p
  | n+1,(k,a)::p,(l,b)::q =>
    if Nat.blt k l then (k,a) :: mergeIn n p ((l,b)::q)
    else if Nat.blt l k then (l,b) :: mergeIn n ((k,a)::p) q
    else if a+b = 0 then mergeIn n p q else (k,a+b) :: mergeIn n p q
def merge (p q : Pol) : Pol := mergeIn (p.length+q.length+1) p q

/-- Multiply by `x_u - x_v` for each `v` in the list. -/
def edges (cap : Nat → Nat) (u : Nat) : List Nat → Pol → Pol
  | [],p => p
  | v::l,p => match p with
    | [] => []
    | p => edges cap u l (merge (shift p u (cap u) 1) (shift p v (cap v) (-1)))

def top (p : Pol) (u : Nat) : Nat := p.foldl (fun m x => max m (dig x.1 u)) 0

/-- Process the vertices in order. After its last edge a vertex keeps only its highest exponent. -/
def run (adj : Nat → Nat → Bool) (cap : Nat → Nat) : List Nat → Pol → Pol
  | [],p => p
  | u::l,p => match edges cap u (l.filter (adj u)) p with
    | [] => []
    | q => let m := top q u; run adj cap l (q.filter fun x => dig x.1 u == m)

def tot : Pol → Nat → Int
  | [],_ => 0
  | (l,a)::p,k => (if l = k then a else 0) + tot p k

def nodupB : List Nat → Bool
  | [] => true
  | a::l => !l.contains a && nodupB l

def alonTarsi (adj : Nat → Nat → Bool) (cap : Nat → Nat) (l : List Nat) : Bool :=
  nodupB l && l.all (fun v => Nat.blt 0 (cap v) && Nat.blt (cap v) 8) &&
  match run adj cap l [(0,1)] with
  | [] => false
  | (k,a)::p => tot ((k,a)::p) k != 0

/-! ### Search states -/

inductive Ty | T | L | X | A | B | C | F
  deriving DecidableEq, Repr, Inhabited
open Ty

def Ty.e : Ty → Nat | T => 1 | L => 2 | X => 2 | A => 2 | B => 1 | C => 0 | F => 3
def Ty.z : Ty → Nat | T => 1 | L => 0 | X => 0 | A => 1 | B => 2 | C => 3 | F => 0
def Ty.p : Ty → Nat | T => 1 | L => 1 | X => 2 | _ => 0
def Ty.isP : Ty → Bool | T => true | L => true | X => true | _ => false
def Ty.ix : Ty → Nat | T => 0 | L => 1 | X => 2 | A => 3 | B => 4 | C => 5 | F => 6
/-- Degree in the graph of `P`-edges (`false`) or of `E`-vertices (`true`). -/
def Ty.deg (t : Ty) (r : Bool) : Nat := if r then t.e else t.p

structure St where
  ty : List Ty := []
  pa : List (Nat × Nat) := []
  es : List (Nat × Nat) := []
  tm : List (Nat × Nat × Nat) := []
  em : List ((Nat × Nat) × Nat × Nat) := []
  zs : List (Nat × Nat × Nat) := []
  deriving Inhabited, DecidableEq

namespace St
def len (s : St) : Nat := s.ty.length
def t (s : St) (i : Nat) : Ty := s.ty.getD i C
def rel (s : St) (r : Bool) : List (Nat × Nat) := if r then s.es else s.pa
def has (l : List (Nat × Nat)) (i j : Nat) : Bool :=
  l.any fun (a,b) => (a == i && b == j) || (a == j && b == i)
def nbrs (l : List (Nat × Nat)) (i : Nat) : List Nat :=
  l.filterMap fun (a,b) => if a == i then some b else if b == i then some a else none
def isX (s : St) (i : Nat) : Bool := s.t i == X
/-- A common neighbor of type `X`. -/
def common (s : St) (i j : Nat) : Bool := (nbrs s.pa i).any fun u => s.isX u && has s.pa j u

/-- Conditions on two owners sharing a target. -/
def okE (s : St) (i j : Nat) : Bool :=
  let a := s.t i; let b := s.t j
  (!(a.isP && b.isP) || (a == L && b == L) ||
    (if has s.pa i j then a == X || b == X else (a == L || b == L) && s.common i j)) &&
  !(b == B && (a == T || a == X || a == B)) && !(a == B && (b == T || b == X))

def okNew (r : Bool) (a b : Ty) : Bool := !r || !(b == B && (a == T || a == X || a == B)) && !(a == B && (b == T || b == X))

/-- No triangle or square of `P`-edges through `q`. -/
def okP (s : St) (q : Nat) : Bool :=
  let n := nbrs s.pa q
  n.all fun j => (nbrs s.pa j).all fun u => u == q || (!n.contains u && (nbrs s.pa u).all fun k => k == j || !n.contains k)

def counts (n : Ty → Nat) (s : St) (ts : List Ty) : Bool := ts.all fun t => Nat.ble (s.ty.count t) (n t)
end St
open St

/-- Subsets of size `k`, in order. -/
def subs : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,a::l => (subs k l).map (a :: ·) ++ subs (k+1) l

def newTypes (r : Bool) : List Ty := if r then [A,B,F] else [T,L,X]

/-- Weakly increasing lists of `k` new types. -/
def multi (r : Bool) (a : Ty) : Nat → Nat → List (List Ty)
  | 0,_ => [[]]
  | k+1,m => (newTypes r).flatMap fun t => if Nat.ble m t.ix && okNew r a t then (multi r a k t.ix).map (t :: ·) else []

def add (s : St) (r : Bool) (q : Nat) (J : List Nat) (ts : List Ty) : St :=
  let new := (J ++ List.range' s.len ts.length).map fun j => (q,j)
  if r then { s with ty := s.ty ++ ts, es := s.es ++ new } else { s with ty := s.ty ++ ts, pa := s.pa ++ new }

def cand (s : St) (r : Bool) (q : Nat) : List Nat :=
  (List.range' (q+1) (s.len-(q+1))).filter fun j =>
    Nat.blt (nbrs (s.rel r) j).length ((s.t j).deg r) && !has (s.rel r) q j && (!r || okE s q j)

/-- All ways to complete the neighborhood of the site `q`. -/
def allKids (s : St) (r : Bool) (q : Nat) (f : St → Bool) : Bool :=
  let k := (s.t q).deg r - (nbrs (s.rel r) q).length
  let c := cand s r q
  (List.range (k+1)).all fun m => (subs m c).all fun J => (multi r (s.t q) (k-m) 0).all fun ts => f (add s r q J ts)

/-- Complete the neighborhoods in one of the two graphs. -/
def phase (n : Ty → Nat) (r : Bool) (next : St → Bool) : Nat → St → Nat → Bool
  | 0,_,_ => false
  | f+1,s,q =>
    if Nat.blt q s.len then
      allKids s r q fun c => !(counts n c (newTypes r)) || (!r && !okP c q) || phase n r next f c (q+1)
    else match (if r then [A,B,F,C] else [T,L,X]).find? fun t => Nat.blt (s.ty.count t) (n t) with
      | some t => phase n r next f { s with ty := s.ty ++ [t] } q
      | none => next s

/-! ### Comparisons written for evaluation by the kernel -/
def any {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a::l => bif f a then true else any f l
def nth {α : Type} (d : α) : List α → Nat → α
  | [],_ => d
  | a::l,n => bif Nat.beq n 0 then a else nth d l (n-1)
def cnt {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | a::l => bif f a then cnt f l + 1 else cnt f l

def Ty.isT : Ty → Bool | T => true | _ => false
def Ty.isL : Ty → Bool | L => true | _ => false
def Ty.isX : Ty → Bool | X => true | _ => false
def Ty.isB : Ty → Bool | B => true | _ => false
def Ty.isC : Ty → Bool | C => true | _ => false
def Ty.isAT : Ty → Bool | A => true | T => true | _ => false
def Ty.isF : Ty → Bool | F => true | _ => false

def same (e f : Nat × Nat) : Bool := Nat.beq e.1 f.1 && Nat.beq e.2 f.2
/-- The pair `e` contains `i`. -/
def ends (e : Nat × Nat) (i : Nat) : Bool := bif Nat.beq e.1 i then true else Nat.beq e.2 i
def adj (l : List (Nat × Nat)) (i j : Nat) : Bool :=
  any (fun e => bif Nat.beq e.1 i then Nat.beq e.2 j else Nat.beq e.1 j && Nat.beq e.2 i) l
def nbs : List (Nat × Nat) → Nat → List Nat
  | [],_ => []
  | e::l,i => bif Nat.beq e.1 i then e.2 :: nbs l i else bif Nat.beq e.2 i then e.1 :: nbs l i else nbs l i

/-! ### Objects -/
inductive Ob (S : Type) | P (s : S) | E (s t : S) | Z (s t u : S)
  deriving DecidableEq, Repr, Inhabited

def Ob.sites {S : Type} : Ob S → List S
  | .P s => [s] | .E s t => [s,t] | .Z s t u => [s,t,u]

namespace St
def typ (s : St) (i : Nat) : Ty := nth C s.ty i
/-- The `E`-vertex `e` is adjacent to a `P`-vertex. -/
def mated (s : St) (e : Nat × Nat) : Bool := any (fun x => same x.2 e) s.tm
/-- Two sites have a common neighbor of type `X`. -/
def mid (s : St) (i j : Nat) : Bool := any (fun u => (s.typ u).isX && adj s.pa j u) (nbs s.pa i)

/-- The objects are numbered: `P`-vertices from 0, `E`-vertices from 32, `Z`-vertices from 64. -/
def obj (s : St) (c : Nat) : Ob Nat :=
  bif Nat.blt c 32 then .P c else bif Nat.blt c 64 then (let e := nth (99,99) s.es (c-32); .E e.1 e.2)
  else (let z := nth (99,99,99) s.zs (c-64); .Z z.1 z.2.1 z.2.2)
def okOb (s : St) : Ob Nat → Bool
  | .P i => (s.typ i).isP | .E a _ => Nat.blt a 32 | .Z a _ _ => Nat.blt a 32
/-- The object has degree six. -/
def high (s : St) : Ob Nat → Bool | .P i => (s.typ i).isX | .E a b => s.mated (a,b) | .Z _ _ _ => true
def nearPE (s : St) (i a b : Nat) : Bool :=
  bif Nat.beq a i then true else bif Nat.beq b i then true else
    any (fun x => same x.2 (a,b) && (bif Nat.beq x.1 i then true else adj s.pa i x.1)) s.tm
/-- Two objects are adjacent. -/
def near (s : St) : Ob Nat → Ob Nat → Bool
  | .P i,.P j => bif adj s.pa i j then true else any (adj s.pa j) (nbs s.pa i)
  | .P i,.E a b => s.nearPE i a b
  | .E a b,.P i => s.nearPE i a b
  | .E a b,.E c d => bif ends (c,d) a then true else bif ends (c,d) b then true else
      any (fun x => bif same x.1 (a,b) then same x.2 (c,d) else same x.1 (c,d) && same x.2 (a,b)) s.em
  | a,b => any (fun i => any (Nat.beq i) b.sites) a.sites
end St

/-! ### Reducible patterns -/

/-- For each object, whether its degree is six, and its adjacency to the later objects. -/
abbrev Pat := List (Bool × List Bool)

def Pat.adj (p : Pat) (u v : Nat) : Bool :=
  bif Nat.blt u v then (p.getD u default).2.getD (v-u-1) false
  else bif Nat.blt v u then (p.getD v default).2.getD (u-v-1) false else false
/-- The size of the smallest list that the object can have. -/
def Pat.cap (p : Pat) (v : Nat) : Nat :=
  ((List.range p.length).filter (p.adj v)).length - (bif (p.getD v default).1 then 1 else 0)

/-- A vertex order for the polynomial test. The result is checked, so nothing is proved about it. -/
def order (adj : Nat → Nat → Bool) (cap : Nat → Nat) : Nat → List Nat → List Nat
  | 0,_ => []
  | _+1,[] => []
  | n+1,a::l =>
    let sc := fun v => 10*((a::l).filter (adj v)).length + cap v
    let u := (l.foldl (fun (b : Nat × Nat) v => let c := sc v; if c < b.2 then (v,c) else b) (a,sc a)).1
    u :: order adj cap n ((a::l).filter (· != u))

/-- There are objects, and they can be colored from all lists of the sizes `cap`. -/
def Pat.good (p : Pat) : Bool :=
  let c := (List.range p.length).map p.cap
  let o := order p.adj (fun v => c.getD v 0) p.length (List.range p.length)
  !Nat.beq p.length 0 && (List.range p.length).all (fun v => o.contains v) && alonTarsi p.adj (fun v => c.getD v 0) o

def bits : List Bool → Nat → Nat
  | [],n => n
  | b::l,n => bits l (bif b then 2*n+1 else 2*n)
/-- A number for a pattern, used only to find it in a search tree. -/
def Pat.key : Pat → Nat → Nat
  | [],n => n
  | (h,l)::p,n => Pat.key p (bits l (bif h then 2*n+1 else 2*n))
def eqBits : List Bool → List Bool → Bool
  | [],[] => true
  | a::l,b::m => (bif a then b else !b) && eqBits l m
  | _,_ => false
def Pat.eq : Pat → Pat → Bool
  | [],[] => true
  | (a,l)::p,(b,m)::q => (bif a then b else !b) && eqBits l m && Pat.eq p q
  | _,_ => false

/-- A search tree of patterns. -/
inductive Tree | leaf | node (l : Tree) (k : Nat) (p : Pat) (r : Tree)
def Tree.has : Tree → Nat → Pat → Bool
  | .leaf,_,_ => false
  | .node l k p r,x,q => bif Nat.beq x k then Pat.eq p q else bif Nat.blt x k then l.has x q else r.has x q
def Tree.good : Tree → Bool
  | .leaf => true
  | .node l _ p r => l.good && p.good && r.good

namespace St
def pattern (s : St) : List (Ob Nat) → Pat
  | [] => []
  | a::l => (s.high a,l.map (s.near a)) :: s.pattern l

def distinct : List Nat → Bool
  | [] => true
  | a::l => !any (Nat.beq a) l && distinct l

/-- The numbered objects form one of the patterns. -/
def reducible (P : Tree) (s : St) (R : List Nat) : Bool :=
  let O := R.map s.obj
  distinct R && O.all s.okOb && (let p := s.pattern O; P.has (Pat.key p 1) p)

/-! ### Adding an edge and its mate -/
def slot (s : St) (j : Nat) : Bool := Nat.blt (cnt (ends · j) s.es) (s.typ j).e
/-- The mate of the edge is not known. -/
def openE (s : St) (e : Nat × Nat) : Bool := !s.mated e && !any (fun x => bif same x.1 e then true else same x.2 e) s.em
/-- The site has a tight or loose owner, and the mate of its `P`-vertex is not known. -/
def openP (s : St) (i : Nat) : Bool := (match s.typ i with | T => true | L => true | _ => false) && !any (fun x => Nat.beq x.1 i) s.tm

/-- The number of edges the state needs in all. -/
def need (s : St) : Nat := s.es.length + cnt s.openE s.es + cnt s.openP (List.range s.len)

def sideOK (s : St) (u i j : Nat) : Bool :=
  let a := s.typ i; let b := s.typ j
  !Nat.beq i u && (!a.isB || b.isF) && (!(a.isT || a.isX) || b.isP || b.isF) && !adj s.pa u i &&
  (!((s.typ u).isT && a.isX) || s.mid i u)
def mateOK (s : St) (u : Nat) (e : Nat × Nat) : Bool :=
  s.sideOK u e.1 e.2 && s.sideOK u e.2 e.1 &&
  (let a := s.typ e.1; let b := s.typ e.2
   !(a.isP && b.isP) || (a.isL && b.isL) || (!a.isT && !b.isT && adj s.pa e.1 e.2))
/-- One more mated edge is possible at the site. -/
def roomM (s : St) (i : Nat) : Bool :=
  !((s.typ i).isT || (s.typ i).isX) || Nat.blt (cnt (fun x => ends x.2 i) s.tm) (cnt (fun u => (s.typ u).isX) (nbs s.pa i))
def edgeOK (s : St) (i j : Nat) : Bool :=
  let a := s.typ i; let b := s.typ j
  !(b.isB && (a.isT || a.isX || a.isB)) && !(a.isB && (b.isT || b.isX)) &&
  (!(a.isP && b.isP) || (a.isL && b.isL) ||
    (bif adj s.pa i j then a.isX || b.isX else (a.isL || b.isL) && s.mid i j))

/-- The ways to give the new edge `e` its mate, before the states `l`. The mate is a `P`-vertex in `us`, an edge in
`fs`, or, when `o` holds, an edge that comes later. -/
def withMate (s : St) (e : Nat × Nat) (o : Bool) (fs : List (Nat × Nat)) (us : List Nat) (l : List St) : List St :=
  let es := e :: s.es
  let ps := bif s.roomM e.1 && s.roomM e.2 then
    (us.filter fun u => s.mateOK u e).foldr (fun u l => { s with es := es, tm := (u,e.1,e.2) :: s.tm } :: l) l else l
  let qs := (fs.filter fun f => !ends e f.1 && !ends e f.2).foldr (fun f l => { s with es := es, em := (e,f) :: s.em } :: l) ps
  bif o then { s with es := es } :: qs else qs

/-- The ways to add an edge from the site `q` to a new site of type `t`, before the states `l`. -/
def withSite (n : Ty → Nat) (s : St) (q : Nat) (o : Bool) (fs : List (Nat × Nat)) (us : List Nat) (t : Ty) (l : List St) : List St :=
  bif Nat.blt (cnt (fun x => Nat.beq x.ix t.ix) s.ty) (n t) && !(t.isB && ((s.typ q).isT || (s.typ q).isX || (s.typ q).isB)) &&
      !((s.typ q).isB && (t.isT || t.isX)) then
    withMate { s with ty := s.ty ++ [t] } (q,s.len) o fs us l else l

/-- The ways to add an edge at the site `q`. There are `m` edges in all. -/
def grow (n : Ty → Nat) (m : Nat) (s : St) (q : Nat) : List St :=
  let o := Nat.ble (s.need + 2) m
  let fs := s.es.filter s.openE
  let us := (List.range s.len).filter s.openP
  ((List.range s.len).filter fun j => !Nat.beq j q && s.slot j && !adj s.es q j && s.edgeOK q j).foldr
    (fun j l => s.withMate (bif Nat.blt q j then (q,j) else (j,q)) o fs us l)
    (s.withSite n q o fs us A (s.withSite n q o fs us B (s.withSite n q o fs us F [])))

/-! ### Adding a vertex of type `Z` -/
def inZ (z : Nat × Nat × Nat) (i : Nat) : Bool := bif Nat.beq z.1 i then true else bif Nat.beq z.2.1 i then true else Nat.beq z.2.2 i
def roomZ (s : St) (i : Nat) : Bool := Nat.blt (cnt (inZ · i) s.zs) (s.typ i).z
def freeZ (s : St) (i j : Nat) : Bool := !adj s.es i j && !any (fun z => inZ z i && inZ z j) s.zs
/-- A vertex of type `Z` has at most one site of type `C`, and then one of type `A` or `T`. -/
def typesZ (a b c : Ty) : Bool :=
  match a.isC,b.isC,c.isC with
  | false,false,false => true
  | true,false,false => b.isAT || c.isAT
  | false,true,false => a.isAT || c.isAT
  | false,false,true => a.isAT || b.isAT
  | _,_,_ => false
/-- The ways to add a vertex of type `Z` at the site `k`. -/
def cut (s : St) (k : Nat) : List St :=
  (List.range s.len).flatMap fun j => bif !Nat.beq j k && s.roomZ j && s.freeZ j k then
    ((List.range j).filter fun i => !Nat.beq i k && s.roomZ i && s.freeZ i k && s.freeZ i j &&
      typesZ (s.typ i) (s.typ j) (s.typ k)).map fun i => { s with zs := (i,j,k) :: s.zs } else []
/-- Every site has been named. -/
def full (n : Ty → Nat) (s : St) : Bool := [A,B,C,F].all fun t => Nat.ble (n t) (cnt (fun x => Nat.beq x.ix t.ix) s.ty)
/-- A new site that is not known to be adjacent to another one. -/
def fresh (n : Ty → Nat) (s : St) (t : Ty) : Bool := Nat.blt (cnt (fun x => Nat.beq x.ix t.ix) s.ty) (n t)
end St

/-! ### Records of the search -/

/-- What to do with a list of states: the first one contains a reducible pattern, was treated elsewhere, or gets a new
edge, a new site or a new vertex of type `Z`. A list of objects is packed in one number. -/
inductive Cert
  | nil
  | red (R : Nat) (rest : Cert)
  | cite (i : Nat) (rest : Cert)
  | grow (q : Nat) (kids rest : Cert)
  | site (t : Ty) (kids rest : Cert)
  | cut (k : Nat) (kids rest : Cert)

def digits : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => bif Nat.beq x 0 then [] else (x % 128 - 1) :: digits n (x / 128)

/-- The record refutes every state in the list, given that the states `D` are refuted. -/
def check (n : Ty → Nat) (m : Nat) (P : Tree) (D : List St) : Cert → List St → Bool
  | .nil,l => match l with | [] => true | _::_ => false
  | .red R c,l => match l with | [] => false | s::l => s.reducible P (digits 12 R) && check n m P D c l
  | .cite i c,l => match l with | [] => false | s::l => decide (D[i]? = some s) && check n m P D c l
  | .grow q k c,l => match l with
    | [] => false
    | s::l => Nat.blt q s.len && s.slot q && s.zs.isEmpty && check n m P D k (s.grow n m q) && check n m P D c l
  | .site t k c,l => match l with
    | [] => false
    | s::l => s.fresh n t && s.zs.isEmpty && check n m P D k [{ s with ty := s.ty ++ [t] }] && check n m P D c l
  | .cut q k c,l => match l with
    | [] => false
    | s::l => Nat.blt q s.len && s.roomZ q && s.full n && check n m P D k (s.cut q) && check n m P D c l

/-- The numbers of owners of each type. -/
def types (r : List Nat) : Ty → Nat
  | T => r.getD 1 0 | L => r.getD 2 0 | X => r.getD 3 0 | A => r.getD 5 0 | B => r.getD 6 0 | C => r.getD 7 0
  | F => (2*r.getD 0 0 - (r.getD 1 0 + 2*r.getD 2 0 + 2*r.getD 3 0 + 2*r.getD 5 0 + r.getD 6 0)) / 3

/-- Every way to join the `P`-vertices is a state in the list. -/
def starts (n : Ty → Nat) (D : List St) : Bool :=
  phase n false (fun s => D.any fun d => decide (d = s)) (2*(n T + n L + n X + n A + n B + n C + n F)+2) {} 0

end SubcubicPacking.Search
