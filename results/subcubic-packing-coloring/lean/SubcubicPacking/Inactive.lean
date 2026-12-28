-- Exchanges at white vertices with no neighbor of type `P`.
import SubcubicPacking.Exchange

namespace Exchange.Graph.Inactive
open Classical
noncomputable section
set_option autoImplicit false
variable {V : Type} (G : Graph V) (i : V → Int) (h : V)

-- Drop every owner of h. Also take every P whose owner is dropped.
def drop (w : V) := G.A h w * i w
def take (x : V) := G.N (drop G i h) x * P (G.paint i) x
def add (x : V) := δ h x + take G i h x
def change (x : V) := i x - drop G i h x + add G i h x
def diff (x : V) := P (G.paint i) x - E (G.paint i) x
def base (x : V) := Z (G.paint i) x - E (G.paint i) x
-- Z contributes +1 and E contributes -1. Each P contributes the
-- endpoint at its former owner and the signed changes at its F neighbors.
-- The adjustment replaces the repeated charge for h by its one actual loss
-- (if E), or by zero (if Z).
def weight (x : V) := base G i x + P (G.paint i) x * (1 + G.N (diff G i) x)
def score (w : V) := G.N (weight G i) w
def adjustment := -E (G.paint i) h - G.N i h * base G i h
def row (x : V) :=
  G.N (drop G i h) x * base G i x + addTerm x +
  drop G i h x * G.N (take G i h) x + δ h x * adjustment G i h
  where addTerm (x : V) := G.N (add G i h) x * diff G i x

structure Setup : Prop where
  geo : G.Geometry
  val : G.Valid i
  kind : G.paint i h = 0 ∨ G.paint i h = 1
  clear : ∀ w, G.A h w = 1 → i w = 1 → G.Clear w
  few : ∀ w, G.A h w = 1 → i w = 1 → G.r i w ≤ 1

variable {G i h} {x y w u v z : V}

theorem count01 (geo : G.Geometry) {f : V → Int} (bin : Flag f)
    (uniq : ∀ a b, G.A x a = 1 → G.A x b = 1 → f a = 1 → f b = 1 → a = b) :
    G.N f x = 0 ∨ G.N f x = 1 := by
  obtain ⟨a,b,c,t⟩ := geo.three x
  have ab : f a = 1 → f b = 1 → False := fun ha hb => t.ab (uniq a b t.xa t.xb ha hb)
  have ac : f a = 1 → f c = 1 → False := fun ha hc => t.ac (uniq a c t.xa t.xc ha hc)
  have bc : f b = 1 → f c = 1 → False := fun hb hc => t.bc (uniq b c t.xb t.xc hb hc)
  rw [t.eval]
  rcases bin a with ha|ha <;> rcases bin b with hb|hb <;> rcases bin c with hc|hc <;>
    first | exact False.elim (ab ha hb) | exact False.elim (ac ha hc)
          | exact False.elim (bc hb hc) | simp [ha,hb,hc]

theorem witness {f : V → Int} (bin : Flag f) (nz : G.N f x ≠ 0) :
    ∃ y, G.A x y = 1 ∧ f y = 1 := by
  apply Classical.byContradiction
  intro bad
  apply nz
  apply G.none
  intro y ny
  rcases G.binary x y with e|e
  · exact e
  exact False.elim (bad ⟨y,e,(bin y).resolve_left ny⟩)

namespace Setup
variable (s : Setup G i h)
include s

theorem center : i h = 0 := by
  have := s.val h
  have := s.kind
  unfold paint at *
  omega

theorem dropBin : Flag (drop G i h) := by
  intro a
  rcases G.binary h a with e|e <;> simp [drop,e,flags s.val a]

omit s in
theorem dropOne (d : drop G i h w = 1) : G.A h w = 1 ∧ i w = 1 := by
  rcases G.binary h w with e|e <;> simp [drop,e] at d ⊢
  exact d

theorem remBin (ne : x ≠ h) : G.N (drop G i h) x = 0 ∨ G.N (drop G i h) x = 1 := by
  apply count01 s.geo s.dropBin
  intro a b xa xb da db
  exact s.geo.square x h a b ne xa xb (dropOne da).1 (dropOne db).1

omit s in
theorem remCenter : G.N (drop G i h) h = G.N i h := by
  unfold N
  apply congrArg (S G.vs)
  funext y
  rcases G.binary h y with e|e <;> simp [drop,e]

theorem takeBin : Flag (take G i h) := by
  intro a
  by_cases eq : a = h
  · subst a
    rcases s.kind with k|k <;> simp [take,P,bit,k]
  rcases s.remBin eq with e|e <;> simp [take,e,pFlag (G.paint i) a]

theorem taken (t : take G i h x = 1) :
    G.paint i x = 2 ∧ G.N (drop G i h) x = 1 ∧
    ∃ w, G.A h w = 1 ∧ i w = 1 ∧ G.A w x = 1 := by
  have px : G.paint i x = 2 := by
    apply Classical.byContradiction
    intro neg
    simp [take,P,bit,neg] at t
  simp [take,P,bit,px] at t
  obtain ⟨a,xa,da⟩ := witness s.dropBin (by omega : G.N (drop G i h) x ≠ 0)
  exact ⟨px,t,a,(dropOne da).1,(dropOne da).2,rev xa⟩

theorem atOwner (hw : G.A h w = 1) (iw : i w = 1) (wx : G.A w x = 1)
    (px : G.paint i x = 2) : take G i h x = 1 := by
  have ne : x ≠ h := by intro e; rw [e] at px; have := s.kind; omega
  have dw : drop G i h w = 1 := by simp [drop,hw,iw]
  have le := (lower s.geo s.dropBin (rev wx)).1
  have := s.remBin ne
  simp [take,P,bit,px]
  omega

theorem far (tx : take G i h x = 1) :
    G.A h x = 0 ∧ ∀ y, G.A h y = 1 → G.A x y = 1 → i y = 1 := by
  obtain ⟨px,_,a,ha,ia,ax⟩ := s.taken tx
  have ne : x ≠ h := by intro e; rw [e] at px; have := s.kind; omega
  refine ⟨s.clear a ha ia h x (rev ha) ax, ?_⟩
  intro y hy xy
  rwa [s.geo.square x h y a ne xy (rev ax) hy ha]

theorem takeWhite (iw : i w = 1) :
    (G.A h w = 0 ∧ G.N (take G i h) w = 0) ∨
    (G.A h w = 1 ∧ G.N (take G i h) w = G.r i w ∧ G.r i w ≤ 1) := by
  rcases G.binary h w with e|e
  · refine .inl ⟨e, G.none _ _ ?_⟩
    intro y ny
    obtain ⟨py,_,a,ha,ia,ay⟩ := s.taken ((s.takeBin y).resolve_left ny)
    rcases G.binary w y with wy|wy
    · exact wy
    have eq := ownUnique s.geo s.val py iw ia wy ay
    rw [eq,ha] at e
    contradiction
  refine .inr ⟨e,?_,s.few w e iw⟩
  unfold r N
  apply congrArg (S G.vs)
  funext y
  rcases G.binary w y with wy|wy
  · simp [wy]
  by_cases py : G.paint i y = 2
  · simp [s.atOwner e iw wy py,P,bit,py]
  · simp [take,P,bit,py]

end Setup

-- These two restrictions concern P vertices only. In particular there is
-- no disjointness hypothesis on E targets and E mates.
structure Safe (G : Graph V) (i : V → Int) (h : V) : Prop extends Setup G i h where
  apart : ∀ x y, take G i h x = 1 → take G i h y = 1 → G.A x y = 0
  unique : ∀ x y z, take G i h x = 1 → take G i h y = 1 → G.Common i x y z → x = y

namespace Safe
variable (s : Safe G i h)
include s

omit s in
theorem addCase (a : add G i h x = 1) : x = h ∨ take G i h x = 1 := by
  by_cases e : x = h
  · exact .inl e
  exact .inr (by simpa [add,δ,bit,e] using a)

theorem addBin : Flag (add G i h) := by
  intro a
  by_cases e : a = h
  · subst a
    rcases s.kind with k|k <;> simp [add,δ,take,P,bit,k]
  simpa [add,δ,bit,e] using s.takeBin a

theorem addBlack (a : add G i h x = 1) : i x = 0 := by
  rcases addCase a with e|t
  · exact e.symm ▸ s.center
  have := (s.taken t).1
  have := s.val x
  unfold paint at *
  omega

theorem independent (a : add G i h x = 1) : G.N (add G i h) x = 0 := by
  apply G.none
  intro y ny
  rcases addCase a with rfl|tx <;>
    rcases addCase ((s.addBin y).resolve_left ny) with rfl|ty
  · exact G.diag _
  · exact (s.far ty).1
  · rw [G.sym]; exact (s.far tx).1
  · exact s.apart _ _ tx ty

theorem atP (px : G.paint i x = 2) :
    G.N (add G i h) x = 0 ∨ G.N (add G i h) x = 1 := by
  have ix : i x = 0 := by have := s.val x; unfold paint at px; omega
  apply count01 s.geo s.addBin
  intro a b xa xb aa ab
  rcases addCase aa with ea|ta <;> rcases addCase ab with eb|tb
  · exact ea.trans eb.symm
  · subst a
    have := (s.far tb).2 x (rev xa) (rev xb)
    omega
  · subst b
    have := (s.far ta).2 x (rev xb) (rev xa)
    omega
  exact s.unique a b x ta tb ⟨rev xa,rev xb,px⟩

theorem capacity (ix : i x = 0) :
    0 ≤ G.N (add G i h) x ∧ G.N (add G i h) x ≤ G.paint i x := by
  have bd (u : V) : 0 ≤ add G i h u ∧ add G i h u + i u ≤ 1 := by
    have := flags s.val u
    rcases s.addBin u with e|e
    · omega
    have := s.addBlack e
    omega
  obtain ⟨a,b,c,t⟩ := s.geo.three x
  have := bd a
  have := bd b
  have := bd c
  simp only [paint,ix,show (0:Int) ≠ 1 by decide, ite_false,t.eval]
  omega

omit s in
theorem newN (a : V) : G.N (change G i h) a =
    G.N i a - G.N (drop G i h) a + G.N (add G i h) a := by
  simp only [N,change,Int.mul_add,Int.mul_sub,plus,minus]

theorem white (ix : i x = 1) : G.N (drop G i h) x = 0 ∧
    G.N (add G i h) x = G.A h x + G.N (take G i h) x := by
  constructor
  · apply G.none
    intro y ny
    rcases G.binary x y with xy|xy
    · exact xy
    simp [(whiteLeaf s.geo s.val ix xy).1,drop] at ny
  · rw [← G.Nunit h x]
    simp only [N,add,Int.mul_add,plus]

end Safe

-- On a surviving F vertex, r counts deleted whites and a counts
-- inserted whites. The E case includes r=a=1, at which neither loss
-- charged by the lower bound actually occurs.
private theorem survivor (n r a : Int)
    (n1 : 1 ≤ n) (n3 : n ≤ 3) (rb : r = 0 ∨ r = 1)
    (a0 : 0 ≤ a) (a3 : a ≤ 3 - n) (ap : 3 - n = 2 → a ≤ 1)
    (rp : 3 - n = 2 → r = 0) :
    1 ≤ n-r+a ∧ n-r+a ≤ 3 ∧
    r * (bit (3-n = 0) - bit (3-n = 1)) + a * (bit (3-n = 2) - bit (3-n = 1)) ≤
    bit (3-(n-r+a) = 1) - bit (3-n = 1) := by
  have cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with eq|eq|eq <;> subst n <;> simp [bit] at * <;> omega

theorem Safe.check (s : Safe G i h) (q : V) :
    ((change G i h q = 1 ∧ G.N (change G i h) q = 0) ∨
     (change G i h q = 0 ∧ 1 ≤ G.N (change G i h) q ∧ G.N (change G i h) q ≤ 3)) ∧
    row G i h q ≤ E (G.paint (change G i h)) q - E (G.paint i) q := by
  unfold row row.addTerm E
  simp only [paint,Safe.newN]
  by_cases eq : q = h
  · subst q
    have ix := s.center
    have ah : add G i h h = 1 := by
      rcases s.kind with k|k <;> simp [add,δ,bit,take,P,k]
    have dh : drop G i h h = 0 := by simp [drop,ix]
    have j : change G i h h = 1 := by simp [change,ix,ah,dh]
    simp [j,s.independent ah,Setup.remCenter,dh,δ,bit,adjustment,E,paint]
    <;> omega
  have dq : δ h q = 0 := by simp [δ,bit,eq]
  rcases s.val q with ⟨iw,nw⟩|⟨ix,n1,n3⟩
  · have aq : add G i h q = 0 := (s.addBin q).resolve_right fun a => by
      have := s.addBlack a
      omega
    obtain ⟨rd,na⟩ := s.white iw
    have df : diff G i q = 0 := by simp [diff,P,E,paint,bit,iw]
    simp only [change,drop,iw,nw,rd,na,aq,df,dq,Int.zero_mul,Int.mul_zero]
    rcases s.takeWhite iw with ⟨e,f⟩|⟨e,f,g⟩
    · simp [e,f,bit]
    have r0 := nonneg s.geo i q
    change 0 ≤ G.r i q at r0
    simp [e,f,bit]
    <;> omega
  have d : drop G i h q = 0 := by simp [drop,ix]
  have j : change G i h q = take G i h q := by simp [change,d,ix,add,dq]
  simp only [j,d,dq,Int.zero_mul,Int.add_zero,ix,show (0:Int) ≠ 1 by decide,ite_false]
  rcases s.takeBin q with t|t
  · obtain ⟨a0,a3⟩ := s.capacity ix
    have ap (p : G.paint i q = 2) : G.N (add G i h) q ≤ 1 := by
      have := s.atP p
      omega
    have rp (p : G.paint i q = 2) : G.N (drop G i h) q = 0 := by
      simpa [take,P,bit,p] using t
    simp [paint,ix] at ap rp a3
    obtain ⟨l,u,g⟩ := survivor _ _ _ n1 n3 (s.remBin eq) a0 a3 ap rp
    refine ⟨.inr ⟨t,l,u⟩,?_⟩
    simpa [base,diff,Z,E,P,paint,ix,t] using g
  obtain ⟨p,r,_⟩ := s.taken t
  have a : add G i h q = 1 := by simp [add,dq,t]
  have n : G.N i q = 1 := by unfold paint at p; omega
  simp [t,r,n,s.independent a,base,Z,E,p,bit]

theorem Setup.rowTotal (s : Setup G i h) :
    S G.vs (row G i h) =
      G.N (fun w => i w * score G i w) h + G.N (diff G i) h + adjustment G i h := by
  have flip (f g : V → Int) : S G.vs (fun x => G.N f x * g x) = G.dot f g := by
    rw [G.symmetric f g]
    unfold dot
    simp only [Int.mul_comm (G.N f _)]
  have ha : G.dot (add G i h) (diff G i) =
      G.N (diff G i) h + G.dot (take G i h) (diff G i) := by
    unfold dot add
    simp only [Int.add_mul,plus]
    rw [show S G.vs (fun x => δ h x * G.N (diff G i) x) = G.N (diff G i) h from
        G.point h (G.N (diff G i))]
  have dd : G.dot (drop G i h) (weight G i) = G.N (fun w => i w * score G i w) h := by
    simp only [dot,drop,score,N,Int.mul_assoc]
  have hw : G.dot (drop G i h) (weight G i) =
      G.dot (drop G i h) (base G i) + G.dot (take G i h) (diff G i) +
      G.dot (drop G i h) (take G i h) := by
    rw [G.symmetric (drop G i h) (weight G i),G.symmetric (drop G i h) (base G i),
        G.symmetric (drop G i h) (take G i h)]
    unfold dot
    rw [← plus,← plus]
    apply congrArg (S G.vs)
    funext x
    have t : take G i h x * G.N (drop G i h) x = take G i h x := by
      by_cases p : G.paint i x = 2
      · have : G.N (drop G i h) x = 0 ∨ G.N (drop G i h) x = 1 := by
          apply s.remBin
          intro e
          rw [e] at p
          have := s.kind
          omega
        rcases this with e|e <;> simp [take,e]
      · simp [take,P,bit,p]
    rw [t]
    simp only [weight,Int.add_mul,Int.mul_add,Int.mul_one,take]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  unfold row row.addTerm
  rw [plus,plus,plus,flip,flip,ha,← dd,hw]
  have adj : S G.vs (fun x => δ h x * adjustment G i h) = adjustment G i h :=
    G.point h (fun _ => adjustment G i h)
  rw [adj]
  unfold dot
  omega

theorem neighborDiff (geo : G.Geometry) (val : G.Valid i) (nx : 0 ≤ G.paint i x) :
    G.N (diff G i) x = 2 * G.nP i x - G.paint i x := by
  have ix : i x = 0 := by have := val x; unfold paint at nx; omega
  have edge (q : V) (xq : G.A x q = 1) :
      diff G i q = 2 * P (G.paint i) q - 1 + i q := by
    have := val q
    have := (lower geo (flags val) (rev xq)).2
    unfold diff E P bit paint
    omega
  obtain ⟨a,b,c,t⟩ := geo.three x
  unfold nP
  rw [t.eval,t.eval,edge a t.xa,edge b t.xb,edge c t.xc]
  simp only [paint,ix,show (0:Int) ≠ 1 by decide,ite_false,t.eval]
  omega

theorem Safe.gain (s : Safe G i h) :
    G.Valid (change G i h) ∧
    G.N (fun w => i w * score G i w) h +
      (if G.paint i h = 0 then -3 else 2 * G.nP i h) ≤
    endpoints G (G.paint (change G i h)) - endpoints G (G.paint i) := by
  refine ⟨fun x => (s.check x).1, ?_⟩
  have bd := mono G.vs _ _ (fun x => (s.check x).2)
  rw [s.rowTotal, minus, neighborDiff s.geo s.val (by have := s.kind; omega)] at bd
  unfold endpoints
  rcases s.kind with k|k
  · have le := pCapacity s.geo s.val h (by omega)
    have n := nonneg s.geo i h
    have nh : G.N i h = 3 := by unfold paint at k; omega
    simp [adjustment,base,E,Z,bit,k,nh] at bd ⊢
    omega
  · have nh : G.N i h = 2 := by unfold paint at k; omega
    simp [adjustment,base,E,Z,bit,k,nh] at bd ⊢
    omega

theorem Safe.bound (s : Safe G i h) (opt : G.Leading i) :
    G.N (fun w => i w * score G i w) h +
      (if G.paint i h = 0 then -3 else 2 * G.nP i h) ≤ 0 := by
  obtain ⟨good,g⟩ := s.gain
  have := opt _ good
  omega

theorem weightZ (k : G.paint i x = 0) : weight G i x = 1 := by
  simp [weight,base,Z,E,P,bit,k]

theorem weightE (k : G.paint i x = 1) : weight G i x = -1 := by
  simp [weight,base,Z,E,P,bit,k]

theorem weightP (geo : G.Geometry) (val : G.Valid i) (k : G.paint i x = 2) :
    weight G i x = 2 * G.nP i x - 1 := by
  have e := neighborDiff geo val (x := x) (by omega)
  simp [weight,base,Z,E,P,bit,k,e]
  <;> omega

theorem weightMin (geo : G.Geometry) (val : G.Valid i)
    (iw : i w = 1) (wx : G.A w x = 1) : -1 ≤ weight G i x := by
  obtain ⟨_,l,u'⟩ := whiteLeaf geo val iw wx
  have c : G.paint i x = 0 ∨ G.paint i x = 1 ∨ G.paint i x = 2 := by omega
  rcases c with k|k|k
  · rw [weightZ k]; omega
  · rw [weightE k]; omega
  · rw [weightP geo val k]
    have := nonneg geo i x
    omega

theorem Setup.solo (s : Setup G i h)
    (single : ∀ x y, take G i h x = 1 → take G i h y = 1 → x = y) :
    Safe G i h := by
  refine ⟨s,?_,fun a b _ ta tb _ => single a b ta tb⟩
  intro a b ta tb
  rw [single a b ta tb,G.diag]

theorem Setup.oneOwner (s : Setup G i h) (u : V) (hu : G.A h u = 1) (iu : i u = 1)
    (empty : ∀ w, G.A h w = 1 → i w = 1 → w ≠ u → G.r i w = 0) :
    Safe G i h := by
  have loc (q : V) (tq : take G i h q = 1) : G.A u q = 1 ∧ P (G.paint i) q = 1 := by
    obtain ⟨pq,_,a,ha,ia,aq⟩ := s.taken tq
    have p : P (G.paint i) q = 1 := by simp [P,bit,pq]
    have le := (lower s.geo (pFlag (G.paint i)) aq).1
    by_cases eq : a = u
    · exact ⟨eq ▸ aq,p⟩
    have := empty a ha ia eq
    unfold r at this
    omega
  apply s.solo
  intro a b ta tb
  obtain ⟨ua,pa⟩ := loc a ta
  obtain ⟨ub,pb⟩ := loc b tb
  have le := (lower s.geo (pFlag (G.paint i)) ua).1
  have g := s.few u hu iu
  unfold r at g
  exact uniqueOne s.geo (pFlag _) (by omega : G.N (P (G.paint i)) u = 1) ua ub pa pb

variable {a b c d m : V}

theorem complete (geo : G.Geometry) (hw : G.A h w = 1) (hu : G.A h u = 1)
    (ne : w ≠ u) : ∃ m, G.Triple h w u m := by
  obtain ⟨a,b,c,t⟩ := geo.three h
  have ab := t.ab
  have ac := t.ac
  have bc := t.bc
  rcases t.casesOf hw with e|e|e <;> rcases t.casesOf hu with f|f|f <;>
    first | exact False.elim (ne (e.trans f.symm)) |
      (subst w; subst u
       first | refine ⟨a,ne,?_,?_,hw,hu,t.xa,?_⟩ <;>
                 solve | assumption | exact Ne.symm (by assumption) | intro g; rw [t.eval] <;> omega
             | refine ⟨b,ne,?_,?_,hw,hu,t.xb,?_⟩ <;>
                 solve | assumption | exact Ne.symm (by assumption) | intro g; rw [t.eval] <;> omega
             | refine ⟨c,ne,?_,?_,hw,hu,t.xc,?_⟩ <;>
                 solve | assumption | exact Ne.symm (by assumption) | intro g; rw [t.eval] <;> omega)

-- The two remaining neighbors are Z at B (h=E) and C (h=Z).
structure Zeros (G : Graph V) (i : V → Int) (h w : V) : Prop where
  white : i w = 1
  clear : G.Clear w
  leaves : ∃ a b, G.Triple w h a b ∧ G.paint i a = 0 ∧ G.paint i b = 0

theorem Zeros.edge (s : Zeros G i h w) : G.A h w = 1 := by
  obtain ⟨_,_,t,_,_⟩ := s.leaves
  exact rev t.xa

theorem Zeros.empty (s : Zeros G i h w) (kind : G.paint i h ≠ 2) : G.r i w = 0 := by
  obtain ⟨a,b,t,za,zb⟩ := s.leaves
  simp [r,t.eval,P,bit,za,zb,kind]

theorem Zeros.total (s : Zeros G i h w) : score G i w = weight G i h + 2 := by
  obtain ⟨a,b,t,za,zb⟩ := s.leaves
  unfold score
  rw [t.eval,weightZ za,weightZ zb]
  omega

theorem B_bound (geo : G.Geometry) (val : G.Valid i) (opt : G.Leading i)
    (eh : G.paint i h = 1) (B : Zeros G i h w)
    (hu : G.A h u = 1) (iu : i u = 1) (wu : w ≠ u)
    (cu : G.Clear u) (few : G.r i u ≤ 1) :
    1 + score G i u + 2 * G.nP i h ≤ 0 := by
  obtain ⟨q,t⟩ := complete geo B.edge hu wu
  have iq : i q = 0 := by
    have n : G.N i h = 2 := by unfold paint at eh; omega
    rw [t.eval,B.white,iu] at n
    omega
  have cases (y : V) (hy : G.A h y = 1) (iy : i y = 1) : y = w ∨ y = u := by
    rcases t.casesOf hy with e|e|e
    · exact .inl e
    · exact .inr e
    rw [e,iq] at iy
    contradiction
  have zero := B.empty (by omega)
  have s : Setup G i h := by
    refine ⟨geo,val,.inr eh,?_,?_⟩
    · intro y hy iy
      rcases cases y hy iy with rfl|rfl
      · exact B.clear
      exact cu
    · intro y hy iy
      rcases cases y hy iy with rfl|rfl <;> omega
  have safe := s.oneOwner u hu iu (fun y hy iy ne => (cases y hy iy).resolve_right ne ▸ zero)
  have bd := safe.bound opt
  rw [t.eval,B.white,iu,iq,B.total,weightE eh] at bd
  simp [eh] at bd
  omega

-- Order the two other slots v,a at u with any P first, and in
-- the B case put a Z in each. A and loose T require a P mate at h.
theorem B_exclusions (geo : G.Geometry) (val : G.Valid i) (opt : G.Leading i)
    (eh : G.paint i h = 1) (B : Zeros G i h w)
    (iu : i u = 1) (wu : w ≠ u) (cu : G.Clear u) (t : G.Triple u h v a) :
    ¬ (G.paint i v = 0 ∧ G.paint i a = 0) ∧
    ¬ (G.paint i v = 2 ∧ G.nP i v = 1 ∧ G.paint i a = 0) ∧
    ¬ (G.paint i v = 2 ∧ G.nP i v = 2 ∧ G.paint i a = 1) ∧
    (G.nP i h = 1 →
      ¬ (G.paint i v = 0 ∧ G.paint i a = 1) ∧
      ¬ (G.paint i v = 2 ∧ G.nP i v = 1 ∧ G.paint i a = 1)) := by
  have g (ka : G.paint i a = 0 ∨ G.paint i a = 1) :
      weight G i v + weight G i a + 2 * G.nP i h ≤ 0 := by
    have few : G.r i u ≤ 1 := by
      have na : G.paint i a ≠ 2 := by omega
      have := pFlag (G.paint i) v
      unfold r
      rw [t.eval,show P (G.paint i) h = 0 by simp [P,bit,eh],
          show P (G.paint i) a = 0 by simp [P,bit,na]]
      omega
    have bd := B_bound geo val opt eh B (rev t.xa) iu wu cu few
    unfold score at bd
    rw [t.eval,weightE eh] at bd
    omega
  have nn := nonneg geo i h
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨zv,za⟩
    have := g (.inl za)
    rw [weightZ zv,weightZ za] at this
    omega
  · rintro ⟨pv,tv,za⟩
    have := g (.inl za)
    rw [weightP geo val pv,weightZ za] at this
    omega
  · rintro ⟨pv,xv,ea⟩
    have := g (.inr ea)
    rw [weightP geo val pv,weightE ea] at this
    omega
  intro mate
  constructor
  · rintro ⟨zv,ea⟩
    have := g (.inr ea)
    rw [weightZ zv,weightE ea] at this
    omega
  · rintro ⟨pv,tv,ea⟩
    have := g (.inr ea)
    rw [weightP geo val pv,weightE ea] at this
    omega

theorem mateP (geo : G.Geometry) (val : G.Valid i) (eh : G.paint i h = 1)
    (hm : G.A h m = 1) (pm : G.paint i m = 2) : G.nP i h = 1 := by
  have lo := (lower geo (pFlag (G.paint i)) hm).1
  rw [show P (G.paint i) m = 1 by simp [P,bit,pm]] at lo
  have hi := pCapacity geo val h (by omega)
  unfold nP at hi ⊢
  omega

theorem ownerZ (geo : G.Geometry) (val : G.Valid i)
    (zh : G.paint i h = 0) (hw : G.A h w = 1) : i w = 1 := by
  have := (lower geo (flags val) hw).2
  have := flags val w
  unfold paint at zh
  omega

theorem Safe.atZ (s : Safe G i h) (opt : G.Leading i)
    (zh : G.paint i h = 0) (t : G.Triple h w u m) :
    score G i w + score G i u + score G i m ≤ 3 := by
  have bd := s.bound opt
  rw [t.eval,ownerZ s.geo s.val zh t.xa,ownerZ s.geo s.val zh t.xb,
    ownerZ s.geo s.val zh t.xc] at bd
  simp [zh] at bd
  omega

theorem C_exchange (geo : G.Geometry) (val : G.Valid i) (opt : G.Leading i)
    (zh : G.paint i h = 0) (t : G.Triple h w u m)
    (cw : Zeros G i h w) (cu : Zeros G i h u)
    (cm : G.Clear m) (few : G.r i m ≤ 1) : False := by
  have ew := cw.empty (by omega)
  have eu := cu.empty (by omega)
  have im := ownerZ geo val zh t.xc
  have s : Setup G i h := by
    refine ⟨geo,val,.inl zh,?_,?_⟩
    · intro q hq _
      rcases t.casesOf hq with e|e|e <;> rw [e]
      · exact cw.clear
      · exact cu.clear
      exact cm
    · intro q hq _
      rcases t.casesOf hq with e|e|e <;> rw [e] <;> omega
  have safe : Safe G i h := by
    apply s.oneOwner m t.xc im
    intro q hq _ ne
    rcases t.casesOf hq with e|e|e
    · rw [e,ew]
    · rw [e,eu]
    exact False.elim (ne e)
  have bd := safe.atZ opt zh t
  rw [cw.total,cu.total,weightZ zh] at bd
  obtain ⟨a,b,c,f⟩ := geo.three m
  have := weightMin geo val im f.xa
  have := weightMin geo val im f.xb
  have := weightMin geo val im f.xc
  unfold score at bd
  rw [f.eval] at bd
  rcases f.casesOf (rev t.xc) with e|e|e <;> have := weightZ zh <;> rw [e] at this <;> omega

-- Only the two slots at the third owner need the core inputs.
-- The retention alternative is the at-most-one-loss rule at h.
theorem C_unique (K : V → Prop) (geo : G.Geometry) (val : G.Valid i) (opt : G.Leading i)
    (zh : G.paint i h = 0) (cw : Zeros G i h w) (cu : Zeros G i h u)
    (clear : ∀ q, G.A h q = 1 → G.Clear q)
    (retain : ∀ q a b, G.A h q = 1 → G.Triple q h a b → K a ∨ K b)
    (normal : ∀ q a, G.A h q = 1 → G.A q a = 1 → K a → G.paint i a = 2 → G.r i q = 1) :
    w = u := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨q,t⟩ := complete geo cw.edge cu.edge ne
  apply C_exchange geo val opt zh t cw cu (clear q t.xc)
  obtain ⟨a,b,c,f⟩ := geo.three q
  have other : ∃ a, G.A q a = 1 ∧ h ≠ a := by
    by_cases e : h = a
    · exact ⟨b,f.xb,e ▸ f.ab⟩
    exact ⟨a,f.xa,e⟩
  obtain ⟨x,qx,ne'⟩ := other
  obtain ⟨y,d⟩ := complete geo (rev t.xc) qx ne'
  have lim (v : V) (qv : G.A q v = 1) (kv : K v) :
      G.r i q = 1 ∨ P (G.paint i) v = 0 := by
    by_cases pv : G.paint i v = 2
    · exact .inl (normal q v t.xc qv kv pv)
    exact .inr (by simp [P,bit,pv])
  have e : G.r i q = P (G.paint i) x + P (G.paint i) y := by
    unfold r
    rw [d.eval,show P (G.paint i) h = 0 by simp [P,bit,zh]]
    omega
  have := pFlag (G.paint i) x
  have := pFlag (G.paint i) y
  rcases retain q x y t.xc d with k|k
  · have := lim x d.xb k
    omega
  have := lim y d.xc k
  omega

-- The E slot is last. v is the other Z at a B, or the tight T itself.
structure Side (G : Graph V) (i : V → Int) (h u v : V) : Prop where
  clear : G.Clear u
  target : ∃ a, G.Triple u h v a ∧ G.paint i a = 1
  kind : G.paint i v = 0 ∨ (G.paint i v = 2 ∧ G.nP i v = 1)

namespace Side
variable (f : Side G i h u v)
include f

theorem edge : G.A u v = 1 := by
  obtain ⟨a,t,_⟩ := f.target
  exact t.xb

theorem few (zh : G.paint i h = 0) : G.r i u ≤ 1 := by
  obtain ⟨a,t,ea⟩ := f.target
  have := pFlag (G.paint i) v
  unfold r
  rw [t.eval, show P (G.paint i) h = 0 by simp [P,bit,zh],
      show P (G.paint i) a = 0 by simp [P,bit,ea]]
  omega

theorem locate (zh : G.paint i h = 0) (ux : G.A u x = 1) (px : G.paint i x = 2) :
    x = v := by
  obtain ⟨a,t,ea⟩ := f.target
  rcases t.casesOf ux with e|e|e
  · rw [e] at px
    omega
  · exact e
  rw [e] at px
  omega

theorem total (geo : G.Geometry) (val : G.Valid i) (zh : G.paint i h = 0) :
    score G i u = 1 := by
  obtain ⟨a,t,ea⟩ := f.target
  unfold score
  rw [t.eval,weightZ zh,weightE ea]
  rcases f.kind with k|⟨k,p⟩
  · rw [weightZ k]; omega
  rw [weightP geo val k]
  omega

end Side

-- Two inserted P vertices either are adjacent (left to the list
-- argument) or have a common P neighbor. Both B alternatives vanish.
theorem C_sides (geo : G.Geometry) (val : G.Valid i) (opt : G.Leading i)
    (zh : G.paint i h = 0) (t : G.Triple h w u m) (cw : Zeros G i h w)
    (f : Side G i h u v) (g : Side G i h m z) :
    G.paint i v = 2 ∧ G.nP i v = 1 ∧ G.paint i z = 2 ∧ G.nP i z = 1 ∧ v ≠ z ∧
      (G.A v z = 1 ∨ ∃ y, G.Common i v z y ∧ G.nP i y = 2) := by
  have ew := cw.empty (by omega)
  have s : Setup G i h := by
    refine ⟨geo,val,.inl zh,?_,?_⟩
    · intro q hq _
      rcases t.casesOf hq with e|e|e <;> rw [e]
      · exact cw.clear
      · exact f.clear
      exact g.clear
    · intro q hq _
      rcases t.casesOf hq with e|e|e <;> rw [e]
      · omega
      · exact f.few zh
      exact g.few zh
  have loc (q : V) (tq : take G i h q = 1) : q = v ∨ q = z := by
    obtain ⟨pq,_,a,ha,_,aq⟩ := s.taken tq
    rcases t.casesOf ha with e|e|e <;> rw [e] at aq
    · have le := (lower geo (pFlag (G.paint i)) aq).1
      rw [show P (G.paint i) q = 1 by simp [P,bit,pq]] at le
      unfold r at ew
      omega
    · exact .inl (f.locate zh aq pq)
    exact .inr (g.locate zh aq pq)
  have bad (safe : Safe G i h) : False := by
    have bd := safe.atZ opt zh t
    rw [cw.total,weightZ zh,f.total geo val zh,g.total geo val zh] at bd
    omega
  have tv : take G i h v = 1 := by
    apply Classical.byContradiction
    intro nv
    have one (q : V) (tq : take G i h q = 1) : q = z :=
      (loc q tq).resolve_left (by intro e; rw [e] at tq; contradiction)
    exact bad (s.solo (fun a b ta tb => (one a ta).trans (one b tb).symm))
  have tz : take G i h z = 1 := by
    apply Classical.byContradiction
    intro nz
    have one (q : V) (tq : take G i h q = 1) : q = v :=
      (loc q tq).resolve_right (by intro e; rw [e] at tq; contradiction)
    exact bad (s.solo (fun a b ta tb => (one a ta).trans (one b tb).symm))
  have pv := (s.taken tv).1
  have pz := (s.taken tz).1
  have ne : v ≠ z := by
    intro eq
    have mz := g.edge
    rw [← eq] at mz
    exact t.bc (ownUnique geo val pv (ownerZ geo val zh t.xb) (ownerZ geo val zh t.xc)
      f.edge mz)
  have kv := f.kind
  have kz := g.kind
  refine ⟨pv,by omega,pz,by omega,ne,?_⟩
  rcases G.binary v z with far|adj
  · right
    apply Classical.byContradiction
    intro missing
    have no (y : V) (c : G.Common i v z y) : False :=
      missing ⟨y,c,(commonX geo val ne pv pz c).1⟩
    apply bad
    refine ⟨s,?_,?_⟩
    · intro a b ta tb
      rcases loc a ta with e|e <;> rcases loc b tb with k|k <;> rw [e,k]
      · exact G.diag _
      · exact far
      · rw [G.sym]; exact far
      exact G.diag _
    · intro a b y ta tb c
      rcases loc a ta with e|e <;> rcases loc b tb with k|k <;> rw [e,k] at c ⊢
      · exact False.elim (no y c)
      · exact False.elim (no y ⟨c.2.1,c.1,c.2.2⟩)
  exact .inl adj

-- K is the core and J denotes exceptional P vertices. Retention is
-- needed only for P neighbors of the first tight vertex.
theorem C_common (K J : V → Prop)
    (geo : G.Geometry) (val : G.Valid i) (opt : G.Leading i)
    (zh : G.paint i h = 0) (t : G.Triple h w u m) (cw : Zeros G i h w)
    (f : Side G i h u v) (g : Side G i h m z)
    (separate : G.paint i v = 2 → G.paint i z = 2 → G.A v z = 0)
    (nv : G.paint i v = 2 → ¬ J v) (nz : G.paint i z = 2 → ¬ J z)
    (retain : G.paint i v = 2 → ∀ q, G.A v q = 1 → G.paint i q = 2 → K q)
    (partner : ∀ y, J y → ∃ q, G.A y q = 1 ∧ G.paint i q = 2 ∧ J q) :
    G.paint i v = 2 ∧ G.nP i v = 1 ∧ G.paint i z = 2 ∧ G.nP i z = 1 ∧ v ≠ z ∧
    ∃ y, G.Common i v z y ∧ G.nP i y = 2 ∧ K y ∧ ¬ J y ∧
      ∀ q, G.Common i v z q → q = y := by
  obtain ⟨pv,tv,pz,tz,ne,adj|⟨y,c,xy⟩⟩ := C_sides geo val opt zh t cw f g
  · have := separate pv pz
    omega
  refine ⟨pv,tv,pz,tz,ne,y,c,xy,retain pv y c.1 c.2.2,?_,?_⟩
  · intro jy
    obtain ⟨q,yq,pq,jq⟩ := partner y jy
    rcases (commonX geo val ne pv pz c).2 q yq pq with e|e
    · rw [e] at jq
      exact nv pv jq
    rw [e] at jq
    exact nz pz jq
  · intro q d
    exact geo.square v z q y ne d.1 c.1 d.2.1 c.2.1

-- One common X cannot serve distinct Z centers. Its P neighbors
-- determine the two white owners, even if their order is reversed.
theorem center_unique {h' u' m' v' z' : V}
    (geo : G.Geometry) (val : G.Valid i)
    (zh : G.paint i h = 0) (zh' : G.paint i h' = 0)
    (hu : G.A h u = 1) (hm : G.A h m = 1) (um : u ≠ m)
    (hu' : G.A h' u' = 1) (hm' : G.A h' m' = 1)
    (uv : G.A u v = 1) (mz : G.A m z = 1)
    (uv' : G.A u' v' = 1) (mz' : G.A m' z' = 1)
    (pv : G.paint i v = 2) (pz : G.paint i z = 2)
    (pv' : G.paint i v' = 2) (pz' : G.paint i z' = 2)
    (ne' : v' ≠ z') (c : G.Common i v z y) (c' : G.Common i v' z' y) : h = h' := by
  have only := (commonX geo val ne' pv' pz' c').2
  have hit (a q : V) (ha : G.A h a = 1) (aq : G.A a q = 1)
      (pq : G.paint i q = 2) (qy : G.A q y = 1) : G.A a h' = 1 := by
    have ia := ownerZ geo val zh ha
    rcases only q (rev qy) pq with e|e
    · rw [e] at pq aq
      rw [ownUnique geo val pq ia (ownerZ geo val zh' hu') aq uv']
      exact rev hu'
    rw [e] at pq aq
    rw [ownUnique geo val pq ia (ownerZ geo val zh' hm') aq mz']
    exact rev hm'
  exact geo.square u m h h' um (rev hu) (hit u v hu uv pv c.1)
    (rev hm) (hit m z hm mz pz c.2.1)

end
end Exchange.Graph.Inactive

open Exchange.Graph.Inactive
