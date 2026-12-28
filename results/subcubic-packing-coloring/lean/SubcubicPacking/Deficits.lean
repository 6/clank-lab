-- Degrees, losses and types in a set of minimum degree five.
import SubcubicPacking.Exchange

open Classical Exchange Exchange.Graph
noncomputable section
namespace Deficits
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {V : Type} {G : Graph V} {i : V → Int} {K : V → Prop}
variable {v w x y z a b c : V}

def ind (K : V → Prop) (x : V) := bit (K x)
def outside (i : V → Int) (K : V → Prop) (x : V) := bit (i x = 0 ∧ ¬K x)
def F (i : V → Int) (x : V) := 1 - i x
def cn (G : Graph V) (x y : V) := G.N (G.A y) x
def dup (G : Graph V) (x y : V) := bit (G.A x y = 1 ∧ cn G x y = 1)
-- Adjacency in the full square. The common neighbor is unrestricted.
def near (G : Graph V) (x y : V) :=
  x ≠ y ∧ (G.A x y = 1 ∨ ∃ a, G.A x a = 1 ∧ G.A y a = 1)
def deg (G : Graph V) (K : V → Prop) (x : V) :=
  S G.vs (fun y => bit (near G x y) * ind K y)

structure Core (G : Graph V) (i : V → Int) (K : V → Prop) : Prop where
  geo : G.Geometry
  val : G.Valid i
  opt : G.Leading i
  sub : ∀ x, K x → i x = 0
  minDeg : ∀ x, K x → 5 ≤ deg G K x

theorem zeroS (l : List V) : S l (fun _ => 0) = 0 := by
  simpa using times l (fun _ => 0) 0

theorem sumNN {f : V → Int} (l : List V) (h : ∀ a, 0 ≤ f a) : 0 ≤ S l f := by
  rw [← zeroS l]
  exact mono l _ _ h

theorem oneLe (G : Graph V) {f : V → Int} (h : ∀ a, 0 ≤ f a) (x : V) :
    f x ≤ S G.vs f := by
  have eq : S G.vs (fun y => δ x y * f y) = f x := G.point x f
  refine eq ▸ (show S G.vs (fun y => δ x y * f y) ≤ S G.vs f from ?_)
  apply mono
  intro y
  by_cases hy : y = x <;> simp [δ,bit,hy,h]

theorem nNN (geo : G.Geometry) {f : V → Int} (h : ∀ a, 0 ≤ f a) (x : V) :
    0 ≤ G.N f x := by
  obtain ⟨a,b,c,t⟩ := geo.three x
  rw [t.eval]
  have := h a
  have := h b
  have := h c
  omega

theorem nLower (geo : G.Geometry) {f : V → Int} (h : ∀ a, 0 ≤ f a)
    (xy : G.A x y = 1) : f y ≤ G.N f x := by
  obtain ⟨a,b,c,t⟩ := geo.three x
  rw [t.eval]
  have := h a
  have := h b
  have := h c
  rcases t.casesOf xy with rfl|rfl|rfl <;> omega

theorem nMono (G : Graph V) {f g : V → Int} (h : ∀ a, f a ≤ g a) (x : V) :
    G.N f x ≤ G.N g x := by
  apply mono
  intro y
  rcases G.binary x y with e|e <;> simp [e,h]

theorem nAdd (G : Graph V) (f g : V → Int) (x : V) :
    G.N (fun a => f a + g a) x = G.N f x + G.N g x := by
  simp only [N, Int.mul_add, plus]

theorem bnn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> decide
theorem bb (p : Prop) : bit p = 0 ∨ bit p = 1 := by unfold bit; split <;> simp
theorem ob (i : V → Int) (K : V → Prop) (a : V) : 0 ≤ outside i K a := bnn _
theorem ib (K : V → Prop) (a : V) : 0 ≤ ind K a := bnn _

theorem rotate (t : G.Triple x a b c) : G.Triple x b c a :=
  ⟨t.bc, t.ab.symm, t.ac.symm, t.xb,t.xc,t.xa, fun f => by rw [t.eval]; omega⟩

theorem flip (t : G.Triple x a b c) : G.Triple x a c b :=
  ⟨t.ac, t.ab, t.bc.symm, t.xa,t.xc,t.xb, fun f => by rw [t.eval]; omega⟩

theorem first (geo : G.Geometry) (xy : G.A x y = 1) : ∃ b c, G.Triple x y b c := by
  obtain ⟨a,b,c,t⟩ := geo.three x
  rcases t.casesOf xy with rfl|rfl|rfl
  · exact ⟨_,_,t⟩
  · exact ⟨_,_,rotate t⟩
  · exact ⟨_,_,rotate (rotate t)⟩

theorem two (geo : G.Geometry) (xy : G.A x y = 1) (xz : G.A x z = 1)
    (yz : y ≠ z) : ∃ c, G.Triple x y z c := by
  obtain ⟨b,c,t⟩ := first geo xy
  rcases t.casesOf xz with e|e|e
  · exact False.elim (yz e.symm)
  · subst z; exact ⟨_,t⟩
  · subst z; exact ⟨_,flip t⟩

theorem common (geo : G.Geometry) (ne : x ≠ y) :
    (cn G x y = 0 ∨ cn G x y = 1) ∧
    (cn G x y = 1 ↔ ∃ z, G.A x z = 1 ∧ G.A y z = 1) := by
  obtain ⟨a,b,c,t⟩ := geo.three x
  have ab := fun u v => t.ab (geo.square x y a b ne t.xa t.xb u v)
  have ac := fun u v => t.ac (geo.square x y a c ne t.xa t.xc u v)
  have bc := fun u v => t.bc (geo.square x y b c ne t.xb t.xc u v)
  have := G.binary y a
  have := G.binary y b
  have := G.binary y c
  have : ¬(G.A y a = 1 ∧ G.A y b = 1) := fun h => ab h.1 h.2
  have : ¬(G.A y a = 1 ∧ G.A y c = 1) := fun h => ac h.1 h.2
  have : ¬(G.A y b = 1 ∧ G.A y c = 1) := fun h => bc h.1 h.2
  unfold cn
  rw [t.eval]
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    by_cases ha : G.A y a = 1
    · exact ⟨a,t.xa,ha⟩
    by_cases hb : G.A y b = 1
    · exact ⟨b,t.xb,hb⟩
    exact ⟨c,t.xc,by omega⟩
  · rintro ⟨u,hx,hy⟩
    rcases t.casesOf hx with rfl|rfl|rfl <;> omega

theorem expand (geo : G.Geometry) (x y : V) :
    bit (near G x y) + dup G x y + 3 * δ x y = G.A x y + cn G x y := by
  by_cases ne : x = y
  · subst y
    have h : cn G x x = 3 := by
      obtain ⟨a,b,c,t⟩ := geo.three x
      unfold cn
      rw [t.eval,t.xa,t.xb,t.xc]
      decide
    simp [near,dup,δ,bit,h,G.diag]
  · obtain ⟨u,v⟩ := common geo ne
    simp only [near, ← v, dup, δ, bit]
    rcases G.binary x y with ha|ha <;> rcases u with hu|hu <;>
      simp [ha,hu,ne,Ne.symm ne]

theorem raw (geo : G.Geometry) (x : V) (f : V → Int) :
    S G.vs (fun y => bit (near G x y) * f y) +
    S G.vs (fun y => dup G x y * f y) + 3 * f x =
    G.N f x + G.N (G.N f) x := by
  have cnS : S G.vs (fun y => cn G x y * f y) = G.N (G.N f) x := by
    have h : ∀ y, cn G x y = G.N (G.A x) y := by
      intro y
      unfold cn N
      congr 1
      funext a
      rw [Int.mul_comm]
    simp only [h, Int.mul_comm _ (f _)]
    exact G.symmetric f (G.A x)
  have pt : S G.vs (fun y => δ x y * f y) = f x := G.point x f
  have eq := congrArg (fun g : V → Int => S G.vs (fun y => g y * f y))
    (funext (expand geo x))
  simp only [Int.add_mul,Int.mul_assoc,plus,times,pt,cnS] at eq
  exact eq

theorem fdeg (G : Graph V) (i : V → Int) (x : V) :
    G.N (F i) x = 3 - G.N i x := by
  simp [N,F,Int.mul_sub,minus,G.cubic]

theorem palette (val : G.Valid i) (x : V) :
    (i x = 1 ∧ G.paint i x = -1 ∧ G.N (F i) x = 3) ∨
    (i x = 0 ∧ 0 ≤ G.paint i x ∧ G.paint i x ≤ 2 ∧ G.N (F i) x = G.paint i x) := by
  have := val x
  rw [fdeg]
  unfold paint
  omega

theorem branch (geo : G.Geometry) (val : G.Valid i) (ix : i x = 0)
    (xy : G.A x y = 1) :
    F i y = E (G.paint i) y + P (G.paint i) y ∧
    F i y + G.N (F i) y + E (G.paint i) y = 3 := by
  have := palette val y
  have h := lower geo (flags val) (rev xy)
  rw [fdeg] at this ⊢
  unfold F E P bit
  omega

theorem full (geo : G.Geometry) (val : G.Valid i) (ix : i x = 0) :
    G.N (F i) x = G.b i x + G.nP i x ∧
    G.N (F i) x + G.N (G.N (F i)) x + G.b i x = 9 := by
  obtain ⟨a,b,c,t⟩ := geo.three x
  have := branch geo val ix t.xa
  have := branch geo val ix t.xb
  have := branch geo val ix t.xc
  simp only [Graph.b, nP, t.eval]
  omega

def lost (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) :=
  S G.vs (fun y => bit (near G x y) * outside i K y)
def ov (G : Graph V) (f : V → Int) (x : V) :=
  S G.vs (fun y => dup G x y * f y)
def via (G : Graph V) (i : V → Int) (K : V → Prop) (f : V → Int) (x : V) :=
  G.N (fun a => f a * G.N (outside i K) a) x

theorem splitF (h : Core G i K) (x : V) : F i x = ind K x + outside i K x := by
  have := flags h.val x
  by_cases k : K x
  · simp [F,ind,outside,bit,k,h.sub x k]
  · rcases this with e|e <;> simp [F,ind,outside,bit,k,e]

theorem total (geo : G.Geometry) (val : G.Valid i) (ix : i x = 0) :
    S G.vs (fun y => bit (near G x y) * F i y) + ov G (F i) x + G.b i x = 6 := by
  have e := raw geo x (F i)
  have := (full geo val ix).2
  have fx : F i x = 1 := by simp [F,ix]
  unfold ov
  omega

theorem budget (h : Core G i K) (k : K x) :
    deg G K x + lost G i K x + ov G (F i) x + G.b i x = 6 := by
  have e := total h.geo h.val (h.sub x k)
  simp only [splitF h,Int.mul_add,plus] at e
  simpa only [deg,lost,ov,splitF h,Int.mul_add,plus] using e

-- Separate missing direct steps, two-step walks via white and via F,
-- and repeated endpoints still in K. This charges disjoint losses.
theorem balance (h : Core G i K) (k : K x) :
    deg G K x + G.N (outside i K) x + via G i K i x + via G i K (F i) x +
      ov G (ind K) x + G.b i x = 6 := by
  have u := budget h k
  have s : ov G (F i) x = ov G (ind K) x + ov G (outside i K) x := by
    simp only [ov,splitF h,Int.mul_add,plus]
  have v : lost G i K x + ov G (outside i K) x =
      G.N (outside i K) x + G.N (G.N (outside i K)) x := by
    simpa [lost,ov,outside,bit,k] using raw h.geo x (outside i K)
  have p : via G i K i x + via G i K (F i) x = G.N (G.N (outside i K)) x := by
    unfold via
    rw [← nAdd]
    simp [F, Int.sub_mul]
    congr 1
    funext y
    omega
  omega

theorem bn (geo : G.Geometry) (i : V → Int) (x : V) : 0 ≤ G.b i x :=
  nNN geo (fun _ => bnn _) _
theorem fnn (val : G.Valid i) (x : V) : 0 ≤ F i x := by
  have := flags val x
  unfold F
  omega
theorem ovnn (G : Graph V) {f : V → Int} (hf : ∀ y, 0 ≤ f y) (x : V) : 0 ≤ ov G f x :=
  sumNN _ (fun y => Int.mul_nonneg (bnn _) (hf y))
theorem lnn (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) : 0 ≤ lost G i K x :=
  sumNN _ (fun y => Int.mul_nonneg (bnn _) (ob _ _ y))
theorem vnn (h : Core G i K) {f : V → Int} (hf : ∀ y, 0 ≤ f y) (x : V) :
    0 ≤ via G i K f x :=
  nNN h.geo (fun y => Int.mul_nonneg (hf y) (nNN h.geo (ob i K) y)) _
theorem inn (val : G.Valid i) (x : V) : 0 ≤ i x := by have := flags val x; omega

theorem small (h : Core G i K) (k : K x) :
    lost G i K x + ov G (F i) x + G.b i x ≤ 1 ∧
    G.b i x ≤ 1 ∧ G.N (outside i K) x + via G i K i x + via G i K (F i) x ≤ 1 := by
  have := budget h k
  have := balance h k
  have := h.minDeg x k
  have := bn h.geo i x
  have := ovnn G (fnn h.val) x
  have := ovnn G (ib K) x
  have := lnn G i K x
  omega

theorem keep (_h : Core G i K) (ix : i y = 0) (xy : near G x y)
    (no : lost G i K x = 0) : K y := by
  apply Classical.byContradiction
  intro miss
  have le := oneLe G (f := fun a => bit (near G x a) * outside i K a)
    (fun a => Int.mul_nonneg (bnn _) (ob _ _ a)) y
  change _ ≤ lost G i K x at le
  simp [no,bit,outside,ix,xy,miss] at le

theorem keepAll (h : Core G i K) (k : K x) (sat : 1 ≤ G.b i x + ov G (F i) x) :
    ∀ y, i y = 0 → near G x y → K y := by
  have := (small h k).1
  have := lnn G i K x
  exact fun _ iy nearxy => keep h iy nearxy (by omega)

theorem close (xy : G.A x y = 1) : near G x y := ⟨adjNe xy,Or.inl xy⟩

theorem pCore (h : Core G i K) (k : K x) (px : G.paint i x = 2) :
    G.b i x + G.nP i x = 2 ∧ 1 ≤ G.nP i x ∧ G.nP i x ≤ 2 := by
  have := (small h k).2.1
  have := (full h.geo h.val (h.sub x k)).1
  have := palette h.val x
  have := bn h.geo i x
  omega

theorem tKeep (h : Core G i K) (k : K x) (px : G.paint i x = 2)
    (tx : G.nP i x = 1) : ∀ y, i y = 0 → near G x y → K y := by
  have := pCore h k px
  have := ovnn G (fnn h.val) x
  exact keepAll h k (by omega)

theorem viaWhite (h : Core G i K) (k : K x) (iw : i w = 1) (wx : G.A w x = 1) :
    G.N (outside i K) w ≤ 1 := by
  have a := nLower h.geo (f := fun y => i y * G.N (outside i K) y)
    (fun y => Int.mul_nonneg (inn h.val y) (nNN h.geo (ob i K) y)) (rev wx)
  change i w * _ ≤ via G i K i x at a
  rw [iw,Int.one_mul] at a
  have := (small h k).2.2
  have := nNN h.geo (ob i K) x
  have := vnn h (fnn h.val) x
  omega

theorem dupOne (geo : G.Geometry) (xy : G.A x y = 1) (xz : G.A x z = 1)
    (yz : G.A y z = 1) : dup G x y = 1 := by
  have c := (common geo (adjNe xy)).2.mpr ⟨z,xz,yz⟩
  simp [dup,bit,xy,c]

theorem ovAt (G : Graph V) {f : V → Int} (hf : ∀ y, 0 ≤ f y)
    (d : dup G x y = 1) (fy : f y = 1) : 1 ≤ ov G f x := by
  have a := oneLe G (f := fun z => dup G x z * f z)
    (fun z => Int.mul_nonneg (bnn _) (hf z)) y
  rw [d,fy,Int.one_mul] at a
  exact a

theorem triangleF (geo : G.Geometry) (val : G.Valid i) (xy : G.A x y = 1)
    (xz : G.A x z = 1) (yz : G.A y z = 1) (iy : i y = 0) (iz : i z = 0) :
    2 ≤ ov G (F i) x := by
  have a := dupOne geo xy xz yz
  have b := dupOne geo xz xy (rev yz)
  have le : S G.vs (fun u => δ y u + δ z u) ≤ ov G (F i) x := by
    apply mono
    intro u
    by_cases e : u = y
    · subst u; simp [δ,bit,adjNe yz,a,F,iy]
    by_cases g : u = z
    · subst u; simp [δ,bit,e,b,F,iz]
    simp only [δ,bit,e,g,ite_false,Int.add_zero]
    exact Int.mul_nonneg (bnn _) (fnn val u)
  rw [plus,G.unit,G.unit] at le
  exact le

theorem noTriF (h : Core G i K) (k : K x) (xy : G.A x y = 1)
    (xz : G.A x z = 1) (yz : G.A y z = 1) (iy : i y = 0) (iz : i z = 0) : False := by
  have := triangleF h.geo h.val xy xz yz iy iz
  have := (small h k).1
  have := lnn G i K x
  have := bn h.geo i x
  omega

def J (G : Graph V) (K : V → Prop) (x : V) := K x ∧ ¬G.Clear x

theorem onTri (xy : G.A x y = 1) (xz : G.A x z = 1) (yz : G.A y z = 1) :
    ¬ G.Clear x := fun e => by have := e y z xy xz; omega

theorem triWitness (nc : ¬G.Clear x) :
    ∃ y z, G.A x y = 1 ∧ G.A x z = 1 ∧ G.A y z = 1 := by
  apply Classical.byContradiction
  intro no
  apply nc
  intro y z xy xz
  exact (G.binary y z).resolve_right (fun yz => no ⟨y,z,xy,xz,yz⟩)

theorem oriented (h : Core G i K) (j : J G K x) :
    ∃ w y, i w = 1 ∧ G.A w x = 1 ∧ G.A w y = 1 ∧ G.A x y = 1 := by
  obtain ⟨y,z,xy,xz,yz⟩ := triWitness j.2
  rcases flags h.val y with iy|iy
  · rcases flags h.val z with iz|iz
    · exact False.elim (noTriF h j.1 xy xz yz iy iz)
    · exact ⟨z,y,iz,rev xz,rev yz,xy⟩
  · exact ⟨y,z,iy,rev xy,yz,xz⟩

theorem triSide (h : Core G i K) (k : K x) (iw : i w = 1) (wx : G.A w x = 1)
    (wy : G.A w y = 1) (xy : G.A x y = 1) :
    J G K y ∧ 1 ≤ ov G (ind K) x ∧ G.b i x = 0 ∧
      (∀ z, i z = 0 → near G x z → K z) := by
  have iy := (whiteLeaf h.geo h.val iw wy).1
  have d := dupOne h.geo xy (rev wx) (rev wy)
  have a := ovAt G (fnn h.val) d (by simp [F,iy])
  have := bn h.geo i x
  have all := keepAll h k (by omega)
  have ky := all y iy (close xy)
  have := (small h k).1
  have := lnn G i K x
  exact ⟨⟨ky,onTri (rev xy) (rev wy) (rev wx)⟩,ovAt G (ib K) d
    (by simp [ind,bit,ky]),by omega,all⟩

theorem triP (h : Core G i K) (k : K x) (iw : i w = 1) (wx : G.A w x = 1)
    (wy : G.A w y = 1) (xy : G.A x y = 1) : G.paint i y = 2 := by
  have a := (triSide h k iw wx wy xy).2.2.1
  have u := nLower h.geo (f := E (G.paint i)) (fun _ => bnn _) xy
  change _ ≤ G.b i x at u
  have v := (branch h.geo h.val (h.sub x k) xy).1
  have iy := (whiteLeaf h.geo h.val iw wy).1
  unfold F E P bit at *
  omega

theorem jType (h : Core G i K) (j : J G K x) :
    G.paint i x = 2 ∧ G.nP i x = 2 ∧ 1 ≤ ov G (ind K) x ∧
    ∃ y, G.A x y = 1 ∧ G.paint i y = 2 ∧ J G K y := by
  obtain ⟨w,y,iw,wx,wy,xy⟩ := oriented h j
  obtain ⟨jy,ovx,bx,_⟩ := triSide h j.1 iw wx wy xy
  have px := triP h jy.1 iw wy wx (rev xy)
  have := pCore h j.1 px
  exact ⟨px,by omega,ovx,y,xy,triP h j.1 iw wx wy xy,jy⟩

theorem triOwner (h : Core G i K) (k : K x) (iw : i w = 1)
    (tw : G.Triple w x y v) (xy : G.A x y = 1) :
    J G K x ∧ J G K y ∧ K v ∧ G.paint i v = 1 ∧
      ∃ z, G.Triple x w y z ∧ K z ∧ G.paint i z = 2 := by
  obtain ⟨jy,_,bx,all⟩ := triSide h k iw tw.xa tw.xb xy
  have jx : J G K x := ⟨k,onTri (rev tw.xa) xy tw.xb⟩
  have px := (jType h jx).1
  have iv := (whiteLeaf h.geo h.val iw tw.xc).1
  have kv := all v iv ⟨tw.ac,Or.inr ⟨w,rev tw.xa,rev tw.xc⟩⟩
  obtain ⟨z,t⟩ := two h.geo (rev tw.xa) xy (adjNe tw.xb)
  have iz : i z = 0 := by
    have := palette h.val x
    have a := fdeg G i x
    rw [t.eval i] at a
    have := flags h.val z
    have := flags h.val y
    omega
  have pz : G.paint i z = 2 := by
    have u := nLower h.geo (f := E (G.paint i)) (fun _ => bnn _) t.xc
    change _ ≤ G.b i x at u
    have v := (branch h.geo h.val (h.sub x k) t.xc).1
    simp only [F,E,P,bit] at u v
    omega
  exact ⟨jx,jy,kv,triangleException ⟨h.geo,h.val,iw,tw,t,px,pz⟩ h.opt,
    z,t,all z iz (close t.xc),pz⟩

def R (G : Graph V) (i : V → Int) (K : V → Prop) (w : V) :=
  i w = 1 ∧ ¬G.Clear w ∧ ∃ x, G.A w x = 1 ∧ K x

theorem exceptional (h : Core G i K) (r : R G i K w) :
    ∃ x y v, G.Triple w x y v ∧ G.A x y = 1 ∧ J G K x ∧ J G K y ∧ K v ∧
      G.paint i v = 1 := by
  obtain ⟨iw,nc,a,wa,ka⟩ := r
  obtain ⟨x,y,wx,wy,xy⟩ := triWitness nc
  obtain ⟨v,t⟩ := two h.geo wx wy (adjNe xy)
  have either : K x ∨ K y := by
    apply Classical.byContradiction
    intro miss
    have nx : ¬ K x := fun k => miss (.inl k)
    have ny : ¬ K y := fun k => miss (.inr k)
    have u := viaWhite h ka iw wa
    rw [t.eval] at u
    have ix := (whiteLeaf h.geo h.val iw wx).1
    have iy := (whiteLeaf h.geo h.val iw wy).1
    have := ob i K v
    simp [outside,bit,ix,iy,nx,ny] at u
    unfold outside bit at this
    omega
  rcases either with k|k
  · obtain ⟨jx,jy,kv,ev,_⟩ := triOwner h k iw t xy
    exact ⟨_,_,_,t,xy,jx,jy,kv,ev⟩
  · obtain ⟨jy,jx,kv,ev,_⟩ := triOwner h k iw (flip (rotate t)) (rev xy)
    exact ⟨_,_,_,t,xy,jx,jy,kv,ev⟩

theorem exceptionCount (h : Core G i K) (iw : i w = 1) :
    G.N (ind (J G K)) w = 2 * ind (R G i K) w := by
  by_cases r : R G i K w
  · obtain ⟨x,y,v,t,_,jx,jy,_,ev⟩ := exceptional h r
    have nv : ¬J G K v := fun j => by have := (jType h j).1; omega
    rw [t.eval]
    simp [ind,bit,jx,jy,nv,r]
  · have empty (x : V) (wx : G.A w x = 1) : ¬J G K x := by
      intro j
      obtain ⟨u,y,iu,ux,uy,xy⟩ := oriented h j
      have := ownUnique h.geo h.val (jType h j).1 iw iu wx ux
      subst u
      exact r ⟨iw,onTri wx uy xy,x,wx,j.1⟩
    obtain ⟨a,b,c,t⟩ := h.geo.three w
    rw [t.eval]
    simp [ind,bit,r,empty _ t.xa,empty _ t.xb,empty _ t.xc]

theorem normalClear (h : Core G i K) (k : K x) (px : G.paint i x = 2)
    (cx : G.Clear x) (iw : i w = 1) (wx : G.A w x = 1) : G.Clear w := by
  apply Classical.byContradiction
  intro nc
  obtain ⟨a,b,c,t,_,ja,jb,_,ec⟩ := exceptional h ⟨iw,nc,x,wx,k⟩
  rcases t.casesOf wx with rfl|rfl|rfl
  · exact ja.2 cx
  · exact jb.2 cx
  · omega

theorem whiteExists (h : Core G i K) (k : K x) :
    ∃ w, i w = 1 ∧ G.A w x = 1 := by
  obtain ⟨a,b,c,t⟩ := h.geo.three x
  have hv := h.val x
  have := h.sub x k
  rw [t.eval] at hv
  have := flags h.val a
  have := flags h.val b
  have := flags h.val c
  by_cases ia : i a = 1
  · exact ⟨_,ia,rev t.xa⟩
  by_cases ib' : i b = 1
  · exact ⟨_,ib',rev t.xb⟩
  exact ⟨c,by omega,rev t.xc⟩

theorem missM (h : Core G i K) (k : K x) (px : G.paint i x = 2)
    (iw : i w = 1) (t : G.Triple w x a b) :
    (G.IsM i a ∨ G.IsM i b → G.nP i x = 2) ∧ ¬(G.IsM i a ∧ G.IsM i b) := by
  have out (z : V) (mz : G.IsM i z) : ¬K z := by
    intro kz
    have := pCore h kz mz.1
    have := mz.2
    omega
  have ia := (whiteLeaf h.geo h.val iw t.xb).1
  have ib' := (whiteLeaf h.geo h.val iw t.xc).1
  constructor
  · intro m
    have := pCore h k px
    by_cases tx : G.nP i x = 1
    · have all := tKeep h k px tx
      rcases m with ma|mb
      · exact False.elim (out _ ma (all a ia ⟨t.ab,.inr ⟨w,rev t.xa,rev t.xb⟩⟩))
      · exact False.elim (out _ mb (all b ib' ⟨t.ac,.inr ⟨w,rev t.xa,rev t.xc⟩⟩))
    · omega
  · rintro ⟨ma,mb⟩
    have u := viaWhite h k iw t.xa
    rw [t.eval] at u
    simp [outside,bit,ia,ib',out _ ma,out _ mb,k] at u

theorem normal (h : Core G i K) (k : K x) (px : G.paint i x = 2)
    (cx : G.Clear x) (iw : i w = 1) (wx : G.A w x = 1) :
    G.Clear w ∧ G.r i w = 1 ∧ G.D i w = G.nP i x ∧
    G.nP i x ≤ G.b i w ∧ G.b i w ≤ 2 ∧ G.c i w = 2 - G.b i w := by
  have cw := normalClear h k px cx iw wx
  have pos := (lower h.geo (pFlag (G.paint i)) wx).1
  rw [show P (G.paint i) x = 1 by simp [P,bit,px]] at pos
  have s := makeStar h.geo h.val iw cw pos
  obtain ⟨a,b,t⟩ := first h.geo wx
  obtain ⟨one,de,lo,hi⟩ := activeOwner h.geo s h.opt t px (pCore h k px).2.1 (missM h k px iw t)
  have := s.total
  exact ⟨cw,one,de,lo,hi,by omega⟩

def EC (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) := K x ∧ G.paint i x = 1
def ZC (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) := K x ∧ G.paint i x = 0
def PC (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) := K x ∧ G.paint i x = 2
def TC (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) := PC G i K x ∧ G.nP i x = 1
def tight (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) :=
  TC G i K x ∧ ∃ w, i w = 1 ∧ G.A w x = 1 ∧ G.b i w = 1
def loose (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) :=
  TC G i K x ∧ ∃ w, i w = 1 ∧ G.A w x = 1 ∧ G.b i w = 2
def XC (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) :=
  PC G i K x ∧ G.nP i x = 2 ∧ G.Clear x
def XO (G : Graph V) (i : V → Int) (K : V → Prop) (x : V) :=
  ¬K x ∧ G.paint i x = 2 ∧ G.nP i x = 2
def mixed (G : Graph V) (i : V → Int) (K : V → Prop) (w : V) :=
  i w = 1 ∧ (∃ x, G.A w x = 1 ∧ K x) ∧ (∃ y, G.A w y = 1 ∧ ¬ K y)
def whole (G : Graph V) (i : V → Int) (K : V → Prop) (w : V) :=
  i w = 1 ∧ ∀ x, G.A w x = 1 → K x

theorem tSplit (h : Core G i K) (x : V) :
    ind (TC G i K) x = ind (tight G i K) x + ind (loose G i K) x := by
  by_cases tx : TC G i K x
  · obtain ⟨⟨kx,px⟩,np⟩ := tx
    have cx : G.Clear x := by
      apply Classical.byContradiction
      intro nc
      have := (jType h ⟨kx,nc⟩).2.1
      omega
    obtain ⟨w,iw,wx⟩ := whiteExists h kx
    have u := (normal h kx px cx iw wx).2.2.2
    have eq (a : Int) : (∃ v, i v = 1 ∧ G.A v x = 1 ∧ G.b i v = a) ↔ G.b i w = a := by
      constructor
      · rintro ⟨v,iv,vx,bv⟩
        rw [ownUnique h.geo h.val px iw iv wx vx,bv]
      · exact fun bw => ⟨w,iw,wx,bw⟩
    have t : TC G i K x := ⟨⟨kx,px⟩,np⟩
    simp only [ind,tight,loose,t,eq,true_and,bit,ite_true]
    omega
  · simp [ind,tight,loose,bit,tx]

theorem pSplit (h : Core G i K) (x : V) :
    ind (PC G i K) x = ind (TC G i K) x + ind (XC G i K) x + ind (J G K) x := by
  by_cases p : PC G i K x
  · have := pCore h p.1 p.2
    by_cases c : G.Clear x
    · simp only [ind,TC,XC,J,p,c,bit,and_true,true_and,not_true_eq_false,and_false,ite_true,ite_false]
      omega
    · have j : J G K x := ⟨p.1,c⟩
      simp [ind,TC,XC,p,c,j,bit,(jType h j).2.1]
  · have nj : ¬J G K x := fun j => p ⟨j.1,(jType h j).1⟩
    simp [ind,TC,XC,p,nj,bit]

theorem partition (h : Core G i K) (x : V) :
    ind K x = ind (EC G i K) x + ind (PC G i K) x + ind (ZC G i K) x := by
  by_cases k : K x
  · have := palette h.val x
    have := h.sub x k
    simp only [ind,EC,PC,ZC,k,true_and,bit,ite_true]
    omega
  · simp [ind,EC,PC,ZC,k,bit]

theorem mixType (h : Core G i K) (iw : i w = 1) :
    (mixed G i K w ∧ ¬whole G i K w ∧ G.N (ind K) w = 2 ∧ G.N (outside i K) w = 1) ∨
    (¬mixed G i K w ∧ whole G i K w ∧ G.N (ind K) w = 3 ∧ G.N (outside i K) w = 0) ∨
    (¬mixed G i K w ∧ ¬whole G i K w ∧ G.N (ind K) w = 0) := by
  have eq : G.N (ind K) w + G.N (outside i K) w = 3 := by
    rw [← nAdd,show (fun x => ind K x + outside i K x) = F i from funext (fun x => (splitF h x).symm)]
    rw [fdeg]
    have := h.val w
    omega
  obtain ⟨a,b,c,t⟩ := h.geo.three w
  by_cases live : ∃ x, G.A w x = 1 ∧ K x
  · obtain ⟨x,wx,k⟩ := live
    have := viaWhite h k iw wx
    by_cases miss : ∃ y, G.A w y = 1 ∧ ¬ K y
    · obtain ⟨y,wy,out⟩ := miss
      have pos := nLower h.geo (ob i K) wy
      have iy := (whiteLeaf h.geo h.val iw wy).1
      rw [show outside i K y = 1 by simp [outside,bit,iy,out]] at pos
      exact .inl ⟨⟨iw,⟨x,wx,k⟩,y,wy,out⟩,fun f => out (f.2 y wy),by omega,by omega⟩
    · have all (y : V) (wy : G.A w y = 1) : K y :=
        Classical.byContradiction (fun n => miss ⟨y,wy,n⟩)
      have three : G.N (ind K) w = 3 := by
        rw [t.eval]
        simp [ind,bit,all _ t.xa,all _ t.xb,all _ t.xc]
      exact .inr (.inl ⟨fun m => miss m.2.2,⟨iw,all⟩,three,by omega⟩)
  · have no (y : V) (wy : G.A w y = 1) : ¬K y := fun k => live ⟨y,wy,k⟩
    refine .inr (.inr ⟨fun m => live m.2.1,fun f => no a t.xa (f.2 a t.xa),?_⟩)
    rw [t.eval]
    simp [ind,bit,no _ t.xa,no _ t.xb,no _ t.xc]

def count (G : Graph V) (A : V → Prop) := S G.vs (ind A)
def tot (G : Graph V) (A : V → Prop) (f : V → Int) := G.dot (ind A) f
def wt (G : Graph V) (K : V → Prop) (f : V → Int) := S G.vs (fun x => ind K x * f x)
def d (G : Graph V) (K : V → Prop) := 6 * count G K - wt G K (deg G K)
def q (G : Graph V) (i : V → Int) (K : V → Prop) := tot G (XC G i K) (ind (XO G i K))
-- All edges from a P in K to any vertex of F outside K.
def cross (G : Graph V) (i : V → Int) (K : V → Prop) := tot G (PC G i K) (outside i K)
-- Two-step walks from K via F to F outside K.
def far (G : Graph V) (i : V → Int) (K : V → Prop) := wt G K (via G i K (F i))
theorem cNN (G : Graph V) (A : V → Prop) : 0 ≤ count G A := sumNN _ (ib A)
theorem tNN (geo : G.Geometry) (A : V → Prop) {f : V → Int} (hf : ∀ y, 0 ≤ f y) :
    0 ≤ tot G A f := sumNN _ (fun x => Int.mul_nonneg (ib A x) (nNN geo hf x))

theorem exPairs (h : Core G i K) : count G (J G K) = 2 * count G (R G i K) := by
  have left : G.dot (ind (J G K)) i = count G (J G K) := by
    unfold dot count
    congr 1
    funext x
    by_cases j : J G K x
    · have p := (jType h j).1
      unfold paint at p
      rw [show G.N i x = 1 by omega,Int.mul_one]
    · simp [ind,bit,j]
  rw [← left,G.symmetric]
  unfold dot count
  rw [← times]
  congr 1
  funext w
  rcases flags h.val w with iw|iw
  · have no : ¬R G i K w := fun r => by have := r.1; omega
    simp [iw,ind,bit,no]
  · rw [iw,Int.one_mul,exceptionCount h iw]

theorem order (h : Core G i K) :
    count G K = count G (EC G i K) + count G (tight G i K) + count G (loose G i K) +
      count G (XC G i K) + count G (ZC G i K) + 2 * count G (R G i K) := by
  have j := exPairs h
  unfold count at *
  have a := congrArg (S G.vs) (funext (partition h))
  have b := congrArg (S G.vs) (funext (pSplit h))
  have c := congrArg (S G.vs) (funext (tSplit h))
  simp only [plus] at a b c
  omega

theorem whiteCount (h : Core G i K) :
    2 * count G (EC G i K) + count G (tight G i K) + count G (loose G i K) +
      count G (XC G i K) + 2 * count G (R G i K) + 3 * count G (ZC G i K) =
      2 * count G (mixed G i K) + 3 * count G (whole G i K) := by
  have n := order h
  have l : G.dot (ind K) i = count G K + count G (EC G i K) + 2 * count G (ZC G i K) := by
    unfold dot count
    rw [← times,← plus,← plus]
    congr 1
    funext x
    by_cases k : K x
    · have := h.sub x k
      have := h.val x
      simp only [EC,ZC,ind,k,bit,true_and,paint,ite_true,Int.one_mul]
      omega
    · simp [EC,ZC,ind,k,bit]
  have r : G.dot i (ind K) = 2 * count G (mixed G i K) + 3 * count G (whole G i K) := by
    unfold dot count
    rw [← times,← times,← plus]
    congr 1
    funext w
    rcases flags h.val w with iw|iw
    · simp [iw,mixed,whole,ind,bit]
    · rcases mixType h iw with ⟨m,f,u,_⟩|⟨m,f,u,_⟩|⟨m,f,u⟩ <;>
        rw [iw,u] <;> simp [ind,bit,m,f]
  rw [G.symmetric] at l
  omega

theorem wtAdd (G : Graph V) (K : V → Prop) (f g : V → Int) :
    wt G K (fun x => f x + g x) = wt G K f + wt G K g := by
  simp only [wt,Int.mul_add,plus]

theorem wtNN (G : Graph V) (K : V → Prop) {f : V → Int} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ wt G K f := sumNN _ (fun x => Int.mul_nonneg (ib K x) (hf x))

theorem wtLe (G : Graph V) (K : V → Prop) {f g : V → Int} (le : ∀ x, K x → f x ≤ g x) :
    wt G K f ≤ wt G K g := by
  apply mono
  intro x
  by_cases k : K x <;> simp [ind,bit,k,le]

theorem sumVia (h : Core G i K) :
    wt G K (via G i K i) = 2 * count G (mixed G i K) := by
  change G.dot (ind K) (fun a => i a * G.N (outside i K) a) = _
  rw [G.symmetric]
  unfold dot count
  rw [← times]
  congr 1
  funext w
  rcases flags h.val w with iw|iw
  · simp [iw,ind,mixed,bit]
  · rcases mixType h iw with ⟨m,_,u,v⟩|⟨m,_,u,v⟩|⟨m,_,u⟩
    · simp [iw,ind,m,bit,u,v]
    · simp [iw,ind,m,bit,u,v]
    · simp [iw,ind,m,bit,u]

theorem sumOv (h : Core G i K) :
    2 * count G (R G i K) ≤ wt G K (ov G (ind K)) := by
  rw [← exPairs h]
  apply mono
  intro x
  by_cases j : J G K x
  · have := (jType h j).2.2.1
    rw [show ind (J G K) x = 1 by simp [ind,bit,j],
      show ind K x = 1 by simp [ind,bit,j.1],Int.one_mul]
    exact this
  · rw [show ind (J G K) x = 0 by simp [ind,bit,j]]
    exact Int.mul_nonneg (ib K x) (ovnn G (ib K) x)

theorem charge (h : Core G i K) :
    count G (EC G i K) ≤ wt G K (G.b i) + tot G (EC G i K) (outside i K) := by
  have eq : G.dot (ind (EC G i K)) (F i) = count G (EC G i K) := by
    unfold dot count
    congr 1
    funext x
    by_cases e : EC G i K x
    · have u := palette h.val x
      have := e.2
      rw [show G.N (F i) x = 1 by omega,Int.mul_one]
    · simp [ind,bit,e]
  have de : G.dot (ind (EC G i K)) (F i) =
      G.dot (ind (EC G i K)) (ind K) + G.dot (ind (EC G i K)) (outside i K) := by
    unfold dot
    rw [show F i = (fun x => ind K x + outside i K x) from funext (splitF h)]
    simp only [nAdd,Int.mul_add,plus]
  rw [← eq,de,G.symmetric (ind (EC G i K)) (ind K)]
  apply Int.add_le_add_right
  apply wtLe G K
  intro x _
  apply nMono
  intro y
  simp only [ind,EC,E,bit]
  by_cases p : G.paint i y = 1 <;> simp [p] <;> omega

theorem direct (h : Core G i K) :
    tot G (EC G i K) (outside i K) + cross G i K ≤ wt G K (G.N (outside i K)) := by
  unfold tot cross
  unfold tot
  unfold dot wt
  rw [← plus]
  apply mono
  intro x
  rw [← Int.add_mul]
  have p := partition h x
  have := ib (ZC G i K) x
  exact Int.mul_le_mul_of_nonneg_right (by omega) (nNN h.geo (ob i K) x)

theorem crossQ (h : Core G i K) : q G i K ≤ cross G i K := by
  apply mono
  intro x
  apply Int.mul_le_mul _ _ (nNN h.geo (ib _) _) (ib _ _)
  · by_cases xc : XC G i K x
    · simp [ind,bit,xc,xc.1]
    · rw [show ind (XC G i K) x = 0 by simp [ind,bit,xc]]
      exact ib _ _
  · apply nMono
    intro y
    by_cases xo : XO G i K y
    · have := palette h.val y
      have := xo.2.1
      have iy : i y = 0 := by omega
      simp [ind,bit,xo,outside,iy,xo.1]
    · rw [show ind (XO G i K) y = 0 by simp [ind,bit,xo]]
      exact ob _ _ _

theorem lowerD (h : Core G i K) :
    count G (EC G i K) + 2 * count G (mixed G i K) + cross G i K +
      2 * count G (R G i K) + far G i K ≤ d G K := by
  have u : wt G K (fun x => deg G K x + G.N (outside i K) x + via G i K i x +
      via G i K (F i) x + ov G (ind K) x + G.b i x) = 6 * count G K := by
    unfold wt count
    rw [← times]
    congr 1
    funext x
    by_cases k : K x
    · dsimp only; rw [balance h k,Int.mul_comm]
    · simp [ind,bit,k]
  simp only [wtAdd,sumVia h] at u
  have := sumOv h
  have := direct h
  have := charge h
  unfold d far
  omega

theorem deficit (h : Core G i K) :
    count G (EC G i K) + 2 * count G (mixed G i K) + q G i K +
      2 * count G (R G i K) ≤ d G K := by
  have := lowerD h
  have := crossQ h
  have : 0 ≤ far G i K := wtNN G K (vnn h (fnn h.val))
  omega

theorem atZero {f : V → Int} (hf : ∀ x, 0 ≤ f x)
    (s : wt G K f = 0) (k : K x) : f x = 0 := by
  have le := oneLe G (f := fun y => ind K y * f y)
    (fun y => Int.mul_nonneg (ib K y) (hf y)) x
  change _ ≤ wt G K f at le
  rw [s,show ind K x = 1 by simp [ind,bit,k],Int.one_mul] at le
  have := hf x
  omega

theorem crossZero (h : Core G i K) (m : d G K = count G (EC G i K) +
    2 * count G (mixed G i K) + 2 * count G (R G i K)) : cross G i K = 0 := by
  have := lowerD h
  have : 0 ≤ far G i K := wtNN G K (vnn h (fnn h.val))
  have : 0 ≤ cross G i K := tNN h.geo _ (ob i K)
  omega

theorem pRetain (h : Core G i K) (s : cross G i K = 0) (p : PC G i K x)
    (xy : G.A x y = 1) (iy : i y = 0) : K y := by
  have u := atZero (K := PC G i K) (G := G) (f := G.N (outside i K))
    (nNN h.geo (ob i K)) s p
  have l := nLower h.geo (ob i K) xy
  rw [u] at l
  apply Classical.byContradiction
  intro no
  simp [outside,bit,no,iy] at l

theorem qWitness (h : Core G i K) (one : q G i K = 1) :
    ∃ x y, XC G i K x ∧ G.A x y = 1 ∧ XO G i K y := by
  apply Classical.byContradiction
  intro no
  have eq : q G i K = 0 := by
    unfold q tot dot
    rw [← zeroS G.vs]
    congr 1
    funext x
    by_cases xc : XC G i K x
    · have empty (y : V) (xy : G.A x y = 1) : ¬XO G i K y :=
        fun yo => no ⟨x,y,xc,xy,yo⟩
      obtain ⟨a,b,c,t⟩ := h.geo.three x
      rw [t.eval]
      simp [ind,bit,empty a t.xa,empty b t.xb,empty c t.xc]
    · simp [ind,bit,xc]
  omega

-- With no such two-step losses, the outside X contributes two crossings
-- to the reverse sum, even if its second P-neighbor is exceptional.
theorem singleImpossible (h : Core G i K) (one : q G i K = 1)
    (eq : cross G i K = 1) (zf : far G i K = 0) : False := by
  obtain ⟨x,y,xc,xy,yo⟩ := qWitness h one
  have iy : i y = 0 := by have := palette h.val y; have := yo.2.1; omega
  have loss := atZero (vnn h (fnn h.val)) zf xc.1.1
  have le := nLower h.geo (f := fun a => F i a * G.N (outside i K) a)
    (fun a => Int.mul_nonneg (fnn h.val a) (nNN h.geo (ob i K) a)) xy
  change F i y * _ ≤ via G i K (F i) x at le
  rw [show F i y = 1 by simp [F,iy],Int.one_mul,loss] at le
  have same : G.N (ind (PC G i K)) y = G.nP i y := by
    have atAdj (a : V) (ya : G.A y a = 1) : ind (PC G i K) a = P (G.paint i) a := by
      by_cases pa : G.paint i a = 2
      · have ia : i a = 0 := by have := palette h.val a; omega
        have k : K a := by
          apply Classical.byContradiction
          intro na
          have u := nLower h.geo (ob i K) ya
          simp [outside,bit,na,ia] at u
          omega
        simp [ind,PC,bit,k,pa,P]
      · simp [ind,PC,bit,pa,P]
    obtain ⟨a,b,c,t⟩ := h.geo.three y
    unfold nP
    rw [t.eval,t.eval,atAdj _ t.xa,atAdj _ t.xb,atAdj _ t.xc]
  have bound := oneLe G (f := fun b => outside i K b * G.N (ind (PC G i K)) b)
    (fun b => Int.mul_nonneg (ob i K b) (nNN h.geo (ib _) b)) y
  change _ ≤ G.dot (outside i K) (ind (PC G i K)) at bound
  rw [G.symmetric,same,yo.2.2,show outside i K y = 1 by simp [outside,bit,iy,yo.1]] at bound
  change _ ≤ cross G i K at bound
  omega

theorem noSingle (h : Core G i K) (one : q G i K = 1) :
    count G (EC G i K) + q G i K < d G K := by
  apply Classical.byContradiction
  intro smallD
  have l := lowerD h
  have := crossQ h
  have := cNN G (mixed G i K)
  have := cNN G (R G i K)
  have : 0 ≤ far G i K := wtNN G K (vnn h (fnn h.val))
  have eq : cross G i K = 1 := by omega
  have zf : far G i K = 0 := by omega
  exact singleImpossible h one eq zf

theorem symEven (f : V → V → Int) (symm : ∀ x y, f x y = f y x)
    (diag : ∀ x, f x x = 0) (l : List V) :
    S l (fun x => S l (f x)) % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have step (g : V → Int) : S (a :: l) g = g a + S l g := by simp [S]
    simp only [step,diag,plus]
    rw [show (fun x => f x a) = f a from funext (fun x => symm x a)]
    omega

theorem dEven (G : Graph V) (K : V → Prop) : d G K % 2 = 0 := by
  have ns (x y : V) : near G x y → near G y x := by
    rintro ⟨ne,xy|⟨a,xa,ya⟩⟩
    · exact ⟨ne.symm,.inl (rev xy)⟩
    · exact ⟨ne.symm,.inr ⟨a,ya,xa⟩⟩
  have e : wt G K (deg G K) % 2 = 0 := by
    unfold wt deg
    simp only [← times]
    apply symEven
    · intro x y
      rw [show near G x y = near G y x from propext ⟨ns x y,ns y x⟩]
      ac_rfl
    · intro x
      simp [near,bit]
  unfold d
  omega

theorem dotEven (G : Graph V) (f : V → Int) : G.dot f f % 2 = 0 := by
  unfold dot N
  simp only [← times]
  apply symEven
  · intro x y
    rw [G.sym x y]
    ac_rfl
  · intro x
    simp [G.diag]

theorem pathParity (h : Core G i K) (zero : cross G i K = 0) :
    (count G (tight G i K) + count G (loose G i K)) % 2 = 0 := by
  have de : G.dot (ind (PC G i K)) (ind (PC G i K)) + count G (TC G i K) =
      2 * count G (PC G i K) := by
    unfold dot count
    rw [← plus,← times]
    congr 1
    funext x
    by_cases pc : PC G i K x
    · have adj (a : V) (xa : G.A x a = 1) :
          ind (PC G i K) a = P (G.paint i) a := by
        by_cases p : G.paint i a = 2
        · have ia : i a = 0 := by have := palette h.val a; omega
          simp [PC,ind,bit,p,pRetain h zero pc xa ia,P]
        · simp [PC,ind,bit,p,P]
      have eq : G.N (ind (PC G i K)) x = G.nP i x := by
        obtain ⟨a,b,c,t⟩ := h.geo.three x
        unfold nP
        rw [t.eval,t.eval,adj _ t.xa,adj _ t.xb,adj _ t.xc]
      have := pCore h pc.1 pc.2
      simp only [eq,ind,TC,pc,true_and,bit,ite_true,Int.one_mul]
      omega
    · simp [ind,TC,pc,bit]
  have even := dotEven G (ind (PC G i K))
  have splitT : count G (TC G i K) = count G (tight G i K) + count G (loose G i K) := by
    unfold count
    rw [funext (tSplit h),plus]
  omega

theorem parity (h : Core G i K) (m : d G K = count G (EC G i K) +
    2 * count G (mixed G i K) + 2 * count G (R G i K) ∨ d G K = count G (EC G i K)) :
    (count G (tight G i K) + count G (loose G i K)) % 2 = 0 := by
  have := lowerD h
  have := cNN G (mixed G i K)
  have := cNN G (R G i K)
  have : 0 ≤ cross G i K := tNN h.geo _ (ob i K)
  have : 0 ≤ far G i K := wtNN G K (vnn h (fnn h.val))
  exact pathParity h (by omega)

theorem eKeep (h : Core G i K) (e : EC G i K x) (xy : G.A x y = 1)
    (ey : G.paint i y = 1) : K y := by
  have le := nLower h.geo (f := E (G.paint i)) (fun _ => bnn _) xy
  change _ ≤ G.b i x at le
  rw [show E (G.paint i) y = 1 by simp [E,bit,ey]] at le
  have := ovnn G (fnn h.val) x
  have iy : i y = 0 := by have := palette h.val y; omega
  exact keepAll h e.1 (by omega) y iy (close xy)

theorem eUnique (h : Core G i K) (ey : G.paint i y = 1)
    (xy : G.A x y = 1) (zy : G.A z y = 1) (ix : i x = 0) (iz : i z = 0) : x = z := by
  have bin : Flag (F i) := by intro u; have := flags h.val u; unfold F; omega
  have cnt : G.N (F i) y = 1 := by have := palette h.val y; omega
  exact uniqueOne h.geo bin cnt (rev xy) (rev zy) (by simp [F,ix]) (by simp [F,iz])

theorem tMate (h : Core G i K) (tx : TC G i K x) :
    ∃ y, G.A x y = 1 ∧ EC G i K y ∧ ∀ z, G.A z y = 1 → TC G i K z → x = z := by
  have bt := pCore h tx.1.1 tx.1.2
  have := tx.2
  have eq : G.b i x = 1 := by omega
  obtain ⟨a,b,c,t⟩ := h.geo.three x
  have ex : ∃ y, G.A x y = 1 ∧ G.paint i y = 1 := by
    unfold Graph.b at eq
    rw [t.eval] at eq
    by_cases ea : G.paint i a = 1
    · exact ⟨_,t.xa,ea⟩
    by_cases eb : G.paint i b = 1
    · exact ⟨_,t.xb,eb⟩
    simp [E,bit,ea,eb] at eq
    exact ⟨_,t.xc,by omega⟩
  obtain ⟨y,xy,ey⟩ := ex
  have iy : i y = 0 := by have := palette h.val y; omega
  exact ⟨y,xy,⟨tKeep h tx.1.1 tx.1.2 tx.2 y iy (close xy),ey⟩,
    fun z zy tz => eUnique h ey xy zy (h.sub x tx.1.1) (h.sub z tz.1.1)⟩

theorem mateBound (h : Core G i K) :
    count G (tight G i K) + count G (loose G i K) ≤ count G (EC G i K) := by
  have left : count G (TC G i K) ≤ G.dot (ind (TC G i K)) (ind (EC G i K)) := by
    apply mono
    intro x
    by_cases tx : TC G i K x
    · obtain ⟨y,xy,ey,_⟩ := tMate h tx
      have u := nLower h.geo (ib (EC G i K)) xy
      rw [show ind (EC G i K) y = 1 by simp [ind,bit,ey]] at u
      rw [show ind (TC G i K) x = 1 by simp [ind,bit,tx],Int.one_mul]
      exact u
    · simp [ind,bit,tx]
  have right : G.dot (ind (EC G i K)) (ind (TC G i K)) ≤ count G (EC G i K) := by
    apply mono
    intro y
    by_cases ey : EC G i K y
    · have bound : G.N (ind (TC G i K)) y ≤ G.N (F i) y := by
        apply nMono
        intro x
        by_cases t : TC G i K x
        · simp [ind,bit,t,F,h.sub x t.1.1]
        · rw [show ind (TC G i K) x = 0 by simp [ind,bit,t]]
          exact fnn h.val _
      have := palette h.val y
      have := ey.2
      rw [show ind (EC G i K) y = 1 by simp [ind,bit,ey],Int.one_mul]
      omega
    · simp [ind,bit,ey]
  rw [G.symmetric] at left
  have splitT : count G (TC G i K) = count G (tight G i K) + count G (loose G i K) := by
    unfold count
    rw [funext (tSplit h),plus]
  omega

theorem clearOv (geo : G.Geometry) (cx : G.Clear x) (f : V → Int) : ov G f x = 0 := by
  unfold ov
  rw [← zeroS G.vs]
  congr 1
  funext y
  have no : ¬(G.A x y = 1 ∧ cn G x y = 1) := by
    rintro ⟨xy,c⟩
    obtain ⟨z,xz,yz⟩ := (common geo (adjNe xy)).2.mp c
    have := cx y z xy xz
    omega
  simp [dup,bit,no]

theorem degreeF (geo : G.Geometry) (val : G.Valid i) (ix : i x = 0) :
    deg G (fun y => i y = 0) x + ov G (F i) x + G.b i x = 6 ∧
    (G.Clear x → deg G (fun y => i y = 0) x = 6 - G.b i x) := by
  have eq : ind (fun y => i y = 0) = F i := by
    funext y
    rcases flags val y with e|e <;> simp [ind,F,bit,e]
  unfold deg
  rw [eq]
  have u := total geo val ix
  exact ⟨u,fun cx => by have := clearOv geo cx (F i); omega⟩

theorem whiteLoss (geo : G.Geometry) (val : G.Valid i) (iw : i w = 1)
    (wx : G.A w x = 1) (wy : G.A w y = 1) (xy : G.A x y = 1) :
    1 ≤ ov G (F i) x := by
  have iy := (whiteLeaf geo val iw wy).1
  exact ovAt G (fnn val) (dupOne geo xy (rev wx) (rev wy)) (by simp [F,iy])

theorem keyCounts (h : Core G i K) :
    let n := count G K
    let e := count G (EC G i K)
    let t := count G (tight G i K)
    let l := count G (loose G i K)
    let x' := count G (XC G i K)
    let z' := count G (ZC G i K)
    let r := count G (R G i K)
    let m := count G (mixed G i K)
    let q' := q G i K
    let d' := d G K
    n = e + t + l + x' + z' + 2*r ∧ t+l ≤ e ∧ 0 ≤ q' ∧
    e + 2*m + q' + 2*r ≤ d' ∧ d' % 2 = 0 ∧
    (2*e + t + l + x' + 2*r + 3*z') % 3 = (2*m) % 3 ∧
    (d' = e + 2*m + 2*r ∨ d' = e → (t+l) % 2 = 0) ∧
    ¬(d' = e + q' ∧ q' = 1) := by
  dsimp only
  refine ⟨order h,mateBound h,tNN h.geo _ (ib _),deficit h,dEven G K,?_,parity h,?_⟩
  · have := whiteCount h
    omega
  · rintro ⟨eq,one⟩
    have := noSingle h one
    omega

-- Exchange's retention arguments quantify over *all* G-neighbors.
-- Supply padded instead of K. A common P in padded lies in K itself.
def padded (i : V → Int) (K : V → Prop) (x : V) := i x = 1 ∨ K x

theorem retain (h : Core G i K) (p : PC G i K x) (t : G.nP i x = 1) :
    ∀ y, G.A x y = 1 → padded i K y := by
  intro y xy
  rcases flags h.val y with iy|iy
  · exact .inr (tKeep h p.1 p.2 t y iy (close xy))
  · exact .inl iy

theorem partner (h : Core G i K) :
    ∀ y, J G K y → ∃ z, G.A y z = 1 ∧ G.paint i z = 2 ∧ J G K z :=
  fun _ j => (jType h j).2.2.2

theorem unpad (p : G.paint i x = 2) (kx : padded i K x) : K x := by
  unfold paint at p
  exact kx.resolve_left (by omega)

theorem commonCore (h : Core G i K) (px : PC G i K x) (py : PC G i K y) (ne : x ≠ y)
    (cx : G.Clear x) (cy : G.Clear y) (ct : G.nP i x = 1 ∨ G.nP i y = 1)
    (c : G.Common i x y z) : XC G i K z := by
  obtain ⟨kz,nz,nj⟩ := normalCommon (padded i K) (J G K) h.geo h.val ne px.2 py.2 c
    (fun j => j.2 cx) (fun j => j.2 cy) (ct.imp (retain h px) (retain h py)) (partner h z)
  have k := unpad c.2.2 kz
  exact ⟨⟨k,c.2.2⟩,nz,Classical.byContradiction (fun nc => nj ⟨k,nc⟩)⟩

theorem strictSingle (h : Core G i K) (one : q G i K = 1) :
    count G (EC G i K) + 2 * count G (mixed G i K) + q G i K +
      2 * count G (R G i K) < d G K := by
  apply Classical.byContradiction
  intro le
  have := lowerD h
  have := crossQ h
  have : 0 ≤ far G i K := wtNN G K (vnn h (fnn h.val))
  exact singleImpossible h one (by omega) (by omega)

end Deficits
end
