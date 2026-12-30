import Contacts

/-!
Local flype on a signed rotation system. Darts start at under-in and
are numbered counterclockwise. We use the small side only. The top
face selects the order of the boundary edges. Geometric input still
identifies a flype with a collar, including empty sides and choice of
the disk turned over. No assumption about a nonempty output being
isomorphic to the original diagram is needed.
-/
namespace Knot.Collar
open Maps

abbrev Side := List Nat
def darts := List.range 68
def around (v : Nat) := (List.range 4).map (4*v + ·)
def turn (d k : Nat) := 4*(d/4) + (d+k)%4

-- Constant tables for the kernel. Check the matching from position
-- cycles and constancy of face labels under the face permutation.
def pairs : List Nat :=
  [67,4,7,50,1,16,23,2,61,12,15,66,9,28,17,10,5,14,31,20,19,24,27,6,21,36,43,22,
   13,32,35,18,29,52,37,30,25,34,55,40,39,44,47,26,41,48,51,42,45,64,3,46,33,56,
   59,38,53,60,63,54,57,8,65,58,49,62,11,0]
def colors : List Nat :=
  [0,1,2,3,0,4,2,1,5,6,0,7,5,8,0,6,0,8,9,4,9,10,2,4,9,11,2,10,5,12,9,8,
   5,13,9,12,9,13,14,11,14,15,2,11,14,16,2,15,14,3,2,16,5,17,14,13,5,18,14,17,
   5,7,14,18,14,7,0,3]

def mate (d : Nat) := pairs[d]?.getD 68
def face (d : Nat) := colors[d]?.getD 19

def over (v : Nat) : Nat := if letter v > 0 then 3 else 1
def arcs := pos.flatMap fun (p : Pos) => (circuit (position p.val)).map fun (v,w) =>
  if p.val % 2 == 0 then (4*v+2, 4*w+over w)
  else (4*v+(over v+2)%4, 4*w)
def valid : Bool :=
  (arcs.all fun (a,b) => mate a == b && mate b == a) &&
  darts.all fun d =>
    (arcs.countP (fun e => e.1 == d || e.2 == d) == 1) &&
    mate d < 68 && mate (mate d) == d && face d == face (turn (mate d) 3)

structure Map where
  edge : Nat → Nat
  rot : Nat → Nat
  level : Nat → Nat

def original : Map := ⟨mate, (turn · 1), (· % 2)⟩

structure Frame where
  d : Nat
  a : Nat
  b : Nat
  deriving Repr

def inside (s : Side) (d : Nat) := s.contains (d/4)

def exits (v : Nat) (s : Side) :=
  (s.flatMap around).filter fun x =>
    mate x / 4 != v && !inside s (mate x)

/-- Overapproximation. The two ordinary intersections are edges from
the chosen side to its complement away from v. Their top and bottom
arcs must be in the faces of the corresponding pivot sectors. -/
def frames (v : Nat) (s : Side) : List Frame :=
  let exits := exits v s
  (around v).flatMap fun d =>
    if inside s (mate d) && inside s (mate (turn d 3)) &&
       !inside s (mate (turn d 1)) && !inside s (mate (turn d 2)) then
      exits.flatMap fun a => (exits.filterMap fun b =>
        if a != b && face d == face a && face (turn d 2) == face (mate b)
        then some ⟨d,a,b⟩ else none)
    else []

def join (u v : Nat) (f : Nat → Nat) (x : Nat) :=
  if x == u then v else if x == v then u else f x

/-- The collar rule, with both untwisted and twisted boundary strands.
The two levels switch exactly where the cyclic orders reverse. -/
def result (s : Side) (c : Frame) : Map :=
  let ur := c.d
  let ul := turn c.d 1
  let ll := turn c.d 2
  let lr := turn c.d 3
  let out := join (mate ul) (mate lr) mate
  let out := join (mate ll) (mate ur) out
  let out := join c.b ul out
  let out := join c.a ll out
  let out := join ur (mate c.a) out
  let out := join lr (mate c.b) out
  ⟨out, fun x => turn x (if inside s x then 3 else 1),
   fun x => if inside s x then 1 - x%2 else x%2⟩

def checkAt (f g : Nat → Nat) (post : Map) (x : Nat) : Bool :=
  f x < 68 && g x < 68 && g (f x) == x && f (g x) == x &&
  f (original.edge x) == post.edge (f x) &&
  f (original.rot x) == post.rot (f x) && original.level x == post.level (f x)

def Iso (post : Map) := ∃ f g, ∀ x < 68, checkAt f g post x = true

/-- Guess a bijection by cycling the vertices from v along the
short segment. No correctness assumption on these guesses. -/
def proposal (v : Nat) (s : Side) (back : Bool) (x : Nat) :=
  let line := v :: (if s.headD 0 < v then s.reverse else s)
  let line := if back then line.reverse else line
  let i := line.idxOf (x/4)
  let t := ((line.drop 1 ++ line.take 1)[i]?).getD (x/4)
  4*t + if s.contains (if back then x/4 else t) then 3 - x%4 else x%4

def certify (v : Nat) (s : Side) :=
  let f := proposal v s false
  let g := proposal v s true
  let cs := frames v s
  (exits v s).length == 2 && cs.length == 1 && cs.all fun c => darts.all (checkAt f g (result s c))

def subset (v : Nat) (f : Nat → Bool) (p : Bool) :=
  (vertices v).filter fun u => f u ^^ p

def chosen (v : Nat) (xs : Side) := (vertices v).filter xs.contains

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem matching : valid = true := by decide +kernel

theorem checked : ∀ v : Fin 17, (little v).all
    (fun xs => certify v (chosen v xs)) = true := by decide +kernel

theorem small (v : Fin 17) (f : Nat → Bool) (h : cut f (residual v) ≤ 2)
    (both : ¬ Constant (vertices v) f) :
    ∃ p, (exits v (subset v f p)).length = 2 ∧ ∀ c ∈ frames v (subset v f p), Iso (result (subset v f p) c) := by
  obtain ⟨xs,hxs,p,hp⟩ := cuts ⟨v.val,by omega⟩ f h
  change xs ∈ [] :: little v at hxs
  rcases List.mem_cons.mp hxs with h0|hx
  · subst xs
    exact (both ⟨p, fun u hu => by simpa using hp u hu⟩).elim
  have eq : subset v f p = chosen v xs := by
    apply List.filter_congr
    intro u hu
    rw [hp u hu]
    simp
  refine ⟨p, ?_⟩
  rw [eq]
  have ok : certify v (chosen v xs) = true := List.all_eq_true.mp (checked v) xs hx
  simp only [certify, Bool.and_eq_true] at ok
  refine ⟨by simpa using ok.1.1, ?_⟩
  intro c hc
  have pass := List.all_eq_true.mp ok.2 c hc
  exact ⟨proposal v (chosen v xs) false, proposal v (chosen v xs) true,
    fun x hx => List.all_eq_true.mp pass x (List.mem_range.mpr hx)⟩

end Knot.Collar
