-- Six vertices pairwise joined: four full white vertices and three links.
import Std

namespace Shape
set_option autoImplicit false
set_option maxHeartbeats 1500000

inductive Kind | Z | E | P deriving DecidableEq
open Kind

variable {V : Type}
def six (a b c d e f : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
  c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f

-- V consists of the nonwhite vertices. F is adjacency among them.
-- W a b c means that {a,b,c} is the neighborhood of a white vertex.
-- Membership in K does not restrict quantifiers unless stated.
def Same (a b c d : V) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

structure Frame (V : Type) where
  K : V → Prop
  kind : V → Kind
  F : V → V → Prop
  W : V → V → V → Prop
  lower : ∀ a b c d e : V, ∃ i, K i ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧ i ≠ e
  upper : ∀ {a b c d e f}, K a → K b → K c → K d → K e → K f → six a b c d e f →
    ∀ {i}, K i → i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e ∨ i = f
  clique : ∀ {i j}, K i → K j → i ≠ j →
    F i j ∨ (∃ u, F i u ∧ F u j) ∨ ∃ v, W i j v
  sym : ∀ {a b}, F a b → F b a
  irr : ∀ {a}, ¬ F a a
  flip : ∀ {a b c}, W a b c → W b a c
  rev : ∀ {a b c}, W a b c → W a c b
  sep : ∀ {a b c}, W a b c → a ≠ b
  -- type Z has no F-neighbor, E has one, P has two
  z0 : ∀ {i j}, kind i = Z → ¬ F i j
  e1 : ∀ {i j k}, kind i = E → F i j → F i k → j = k
  pOther : ∀ {i j}, kind i = P → F i j → ∃ k, F i k ∧ k ≠ j
  p2 : ∀ {i j k}, kind i = P → F i j → F i k → j ≠ k →
    ∀ {l}, F i l → l = j ∨ l = k
  -- Exclusion of M in K, r = 1 there, and b = 2 at X owners.
  pN : ∀ {i}, K i → kind i = P → ∃ a b, F i a ∧ F i b ∧ a ≠ b ∧ kind b = P
  owner : ∀ {i}, K i → kind i = P →
    ∃ r s, W i r s ∧ kind r ≠ P ∧ kind s ≠ P ∧
      (∀ {j k}, W i j k → j = r ∨ j = s) ∧
      ((∀ {j}, F i j → kind j = P) → kind r = E ∧ kind s = E)
  -- A T owner has b ≥ 1. White incidences of E and Z may overlap.
  tBound : ∀ {i a b}, K i → kind i = P → W i a b → kind a = E ∨ kind b = E
  ePairs : ∀ {i}, K i → kind i = E → ∃ a b c d, W i a b ∧ W i c d ∧
    (∀ {j k}, W i j k → (j = a ∧ k = b) ∨ (j = b ∧ k = a) ∨
      (j = c ∧ k = d) ∨ (j = d ∧ k = c))
  zW : ∀ {i}, K i → kind i = Z → ∃ a b c d e f, W i a b ∧ W i c d ∧ W i e f ∧
    (∀ {j k}, W i j k → Same j k a b ∨ Same j k c d ∨ Same j k e f)
  -- Only full triples are constrained. The two bounds are separated
  -- so that their uses in ruling out six and four Z's are explicit.
  zzz : ∀ {i a b c d}, K i → kind i = Z → K a → K b → K c → K d →
    W i a b → W i c d → a ≠ c → a ≠ d →
    kind a = Z → kind b = Z → kind c = Z → kind d = Z → False
  ezz : ∀ {i a b c d}, K i → kind i = E → K a → K b → K c → K d →
    W i a b → W i c d → a ≠ c → a ≠ d →
    kind a = Z → kind b = Z → kind c = Z → kind d = Z → False

namespace Frame
variable (G : Frame V) {i j u v a b c d e f : V}

theorem fullFive (h : ∀ {x}, G.K x → x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f) :
    G.K a ∧ G.K b ∧ G.K c ∧ G.K d ∧ G.K e ∧ G.K f ∧ six a b c d e f := by
  obtain ⟨i,hi,hi'⟩ := G.lower b c d e f
  obtain ⟨j,hj,hj'⟩ := G.lower a c d e f
  obtain ⟨k,hk,hk'⟩ := G.lower a b d e f
  obtain ⟨l,hl,hl'⟩ := G.lower a b c e f
  obtain ⟨m,hm,hm'⟩ := G.lower a b c d f
  obtain ⟨n,hn,hn'⟩ := G.lower a b c d e
  have := h hi; have := h hj; have := h hk; have := h hl; have := h hm; have := h hn
  grind only [six]

theorem share {r s : V} (hp : G.kind i = P) (hi : G.K i)
    (h : G.W i r s) (h' : G.W i a b) : a = r ∨ a = s := by
  obtain ⟨x,y,_,_,_,onlyW,_⟩ := G.owner hi hp
  have := onlyW h; have := onlyW (G.rev h); have := onlyW h'
  have := G.sep (G.flip (G.rev (G.flip h)))
  have := G.sep (G.flip (G.rev (G.flip h')))
  grind only

theorem oneP (h : G.W i a b) (hi : G.K i) (hp : G.kind i = P) : G.kind a ≠ P := by
  obtain ⟨r,s,_,hr,hs,onlyW,_⟩ := G.owner hi hp
  rcases onlyW h with rfl|rfl <;> assumption

theorem notZ (h : G.F a b) : G.kind a ≠ Z := fun e => G.z0 e h

variable {r s t : V}

theorem reachP (hi : G.K i) (hp : G.kind i = P)
    (ha : G.F i a) (hb : G.F i b) (d : a ≠ b) (hj : G.K j)
    (n : j ≠ i) (na : j ≠ a) (nb : j ≠ b) :
    G.F a j ∨ G.F b j ∨ ∃ t, G.W i j t := by
  have pair := @G.p2 _ _ _ hp ha hb d
  rcases G.clique hi hj n.symm with h|⟨z,h,h'⟩|h
  · exact absurd (pair h) (by grind)
  · rcases pair h with rfl|rfl <;> grind
  · exact .inr (.inr h)

theorem tView (hi : G.K i) (hp : G.kind i = P)
    (ha : G.F i a) (hw : G.F i v) (ea : G.kind a = E) (pv : G.kind v = P)
    (vb : G.F v b) (d : b ≠ i) (ow : G.W i r s) :
    G.K i ∧ G.K a ∧ G.K v ∧ G.K b ∧ G.K r ∧ G.K s ∧ six i a v b r s := by
  apply G.fullFive
  intro j hj
  by_cases h : j = i ∨ j = a ∨ j = v
  · grind
  rcases G.reachP hi hp ha hw (by grind) hj (by grind) (by grind) (by grind)
      with h|h|⟨t,h⟩
  · have := G.e1 ea h (G.sym ha); grind
  · have := G.p2 pv vb (G.sym hw) d h; grind
  · have := G.share hp hi ow h; grind

theorem tFinish (hi : G.K i) (hv : G.K v) (hb : G.K b) (hs : G.K s)
    (hp : G.kind i = P) (ea : G.kind a = E) (pv : G.kind v = P)
    (fi : G.F i a) (fv : G.F i v) (vb : G.F v b)
    (ow : G.W i r s) (dif : six i a v b r s) (br : G.F b r) (vs : G.W v s t) :
    False := by
  have pb : G.kind b = P := by
    have := G.notZ br
    have : G.kind b ≠ E := fun h => by have := G.e1 h br (G.sym vb); grind [six]
    cases h : G.kind b <;> grind
  have er : G.kind r = E := by
    have := G.oneP ow hi hp
    have := G.notZ (G.sym br)
    cases h : G.kind r <;> grind
  have es : G.kind s = E := by
    obtain ⟨x,y,hx,_,_,onlyW,he⟩ := G.owner hv pv
    have h := he (by
      intro j hj
      rcases G.p2 pv (G.sym fv) vb (by grind [six]) hj with rfl|rfl <;> assumption)
    have := onlyW vs; grind
  have need (j : V) (hj : G.K j) (d : j ≠ b ∧ j ≠ v ∧ j ≠ r ∧ j ≠ i) :
      ∃ z, G.W b j z := by
    rcases G.reachP hb pb (G.sym vb) br (by grind [six]) hj d.1 d.2.1 d.2.2.1 with h|h|h
    · have := G.p2 pv (G.sym fv) vb (by grind [six]) h; grind
    · have := G.e1 er (G.sym br) h; grind
    · exact h
  have ha : G.K a := by
    obtain ⟨_,ha,_⟩ := G.tView hi hp fi fv ea pv vb (by grind [six]) ow
    exact ha
  obtain ⟨u,hu⟩ := need a ha (by grind [six])
  obtain ⟨z,hz⟩ := need s hs (by grind [six])
  have haz : G.W b s a := by
    have := G.share pb hb hz hu
    grind [six]
  obtain ⟨x,y,z',w,_,_,cover⟩ := G.ePairs hs es
  have := cover (G.flip (G.rev ow))
  have := cover (G.flip vs)
  have := cover (G.flip haz)
  grind (splits := 15) only [six]

theorem noT (hi : G.K i) (hp : G.kind i = P)
    (ha : G.F i a) (ea : G.kind a = E) : False := by
  obtain ⟨_,v,_,fv,_,pv⟩ := G.pN hi hp
  obtain ⟨b,vb,bi⟩ := G.pOther pv (G.sym fv)
  obtain ⟨r,s,ow,_,_,_,_⟩ := G.owner hi hp
  obtain ⟨_,ka,hv,hb,hr,hs,d⟩ := G.tView hi hp ha fv ea pv vb bi ow
  have need (j : V) (hj : G.K j) (dif : j ≠ v ∧ j ≠ i ∧ j ≠ b ∧ j ≠ a) :
      G.F b j ∨ ∃ z, G.W v j z := by
    rcases G.reachP hv pv (G.sym fv) vb bi.symm hj dif.1 dif.2.1 dif.2.2.1 with h|h
    · have := G.p2 hp ha fv (by grind [six]) h; grind
    · exact h
  rcases need r hr (by grind [six]) with br|⟨u,ru⟩ <;>
    rcases need s hs (by grind [six]) with bs|⟨z,sz⟩
  · have : G.kind b = P := by
      have := G.notZ br
      have : G.kind b ≠ E := fun h => by have := G.e1 h br bs; grind [six]
      cases h : G.kind b <;> grind
    have := G.p2 this br bs (by grind [six]) (G.sym vb); grind [six]
  · exact G.tFinish hi hv hb hs hp ea pv ha fv vb ow d br sz
  · exact G.tFinish hi hv hb hr hp ea pv ha fv vb (G.rev ow) (by grind [six]) bs ru
  · have := G.share pv hv ru sz
    have vw : G.W v r s := by grind [six]
    -- Two owners sharing both targets would exhaust the white
    -- incidences of an E target, which must still see a.
    have impossible {x y : V} (kx : G.K x) (ex : G.kind x = E)
        (wx : G.W i x y) (vx : G.W v x y) (ne : six i a v b x y) : False := by
      have wax : ∃ z, G.W a x z := by
        rcases G.clique ka kx (by grind [six]) with f|⟨u,g,h⟩|h
        · have := G.e1 ea f (G.sym ha); grind [six]
        · obtain rfl := G.e1 ea (G.sym ha) g
          have := G.p2 hp ha fv (by grind [six]) h; grind [six]
        · exact h
      obtain ⟨z,az⟩ := wax
      obtain ⟨k,l,m,n,_,_,pairs⟩ := G.ePairs kx ex
      have := pairs (G.flip wx)
      have := pairs (G.flip vx)
      have := pairs (G.flip az)
      grind only [six]
    rcases G.tBound hi hp ow with er|es
    · exact impossible hr er ow vw d
    · exact impossible hs es (G.rev ow) (G.rev vw) (by grind [six])

theorem allP (hi : G.K i) (hp : G.kind i = P) (h : G.F i a) : G.kind a = P := by
  have := G.notZ (G.sym h)
  have : G.kind a ≠ E := G.noT hi hp h
  cases e : G.kind a <;> grind

def path (i j : V) := G.F i j ∨ ∃ u, G.F i u ∧ G.F u j

theorem onePath (_hi : G.K i) (ei : G.kind i = E)
    (hj : G.K j ∨ G.kind j ≠ P) (nj : j ≠ i) (pj : G.path i j)
    (hk : G.K a ∨ G.kind a ≠ P) (na : a ≠ i) (pa : G.path i a) : j = a := by
  have aux {x y u : V} (hx : G.K x ∨ G.kind x ≠ P) (h : G.F i x) (h' : G.F i u)
      (hy : G.F u y) (n : y ≠ i) : False := by
    obtain rfl := G.e1 ei h h'
    have := G.notZ (G.sym h)
    have : G.kind x ≠ P := hx.elim (fun k hp => G.noT k hp (G.sym h) ei) id
    have : G.kind x ≠ E := fun e => n (G.e1 e hy (G.sym h))
    cases e : G.kind x <;> grind
  rcases pj with h|⟨v,h,h'⟩ <;> rcases pa with f|⟨w,f,f'⟩
  · exact G.e1 ei h f
  · exact (aux hj h f f' na).elim
  · exact (aux hk f h h' nj).elim
  · obtain rfl := G.e1 ei h f
    have pv : G.kind v = P := by
      have := G.notZ h'
      have : G.kind v ≠ E := fun e => nj (G.e1 e h' (G.sym h))
      cases e : G.kind v <;> grind
    have := G.p2 pv h' (G.sym h) nj f'; grind

theorem eStar (hi : G.K i) (ei : G.kind i = E) :
    ∃ a b c d, G.W i a b ∧ G.W i c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    G.K a ∧ G.K b ∧ G.K c ∧ G.K d ∧
    (∀ {j k}, G.W i j k → (j = a ∧ k = b) ∨ (j = b ∧ k = a) ∨
      (j = c ∧ k = d) ∨ (j = d ∧ k = c)) := by
  obtain ⟨a,b,c,d,w,t,hw⟩ := G.ePairs hi ei
  obtain ⟨j,hj,n⟩ := G.lower i a b c d
  have pj : G.path i j := by
    rcases G.clique hi hj (by grind) with p|p|⟨t,p⟩
    · exact .inl p
    · exact .inr p
    · have := hw p; grind
  have cover : ∀ {x}, G.K x → x = i ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = j := by
    intro x hx
    by_cases e : x = i
    · grind
    rcases G.clique hi hx (Ne.symm e) with p|p|⟨t,p⟩
    · have := G.onePath hi ei (.inl hx) e (.inl p) (.inl hj) n.1 pj; grind
    · have := G.onePath hi ei (.inl hx) e (.inr p) (.inl hj) n.1 pj; grind
    · have := hw p; grind
  have := G.fullFive cover
  exact ⟨a,b,c,d,w,t,by grind [six],by grind [six],by grind [six],by grind [six],
    by grind,by grind,by grind,by grind,hw⟩

theorem eFull (hi : G.K i) (ei : G.kind i = E) (h : G.W i u v) : G.K u ∧ G.K v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hw⟩ := G.eStar hi ei
  have := hw h; grind only

theorem eLinear (hi : G.K i) (ei : G.kind i = E)
    (w : G.W i a b) (t : G.W i a c) : b = c := by
  obtain ⟨x,y,z,u,h,k,_,_,_,_,_,_,_,_,hw⟩ := G.eStar hi ei
  have := G.sep (G.rev (G.flip h)); have := G.sep (G.rev (G.flip k))
  have := hw w; have := hw t
  grind only

theorem next (hi : G.K i) (hp : G.kind i = P) (h : G.F i a) :
    ∃ c, G.F a c ∧ c ≠ i ∧ ∀ {j}, G.F a j → j ≠ i → j = c := by
  have pa := G.allP hi hp h
  obtain ⟨c,hc,n⟩ := G.pOther pa (G.sym h)
  exact ⟨c,hc,n,fun h' n' => (G.p2 pa hc (G.sym h) n h').resolve_right n'⟩

theorem xOwner (hi : G.K i) (hp : G.kind i = P) :
    ∃ r s, G.W i r s ∧ G.kind r = E ∧ G.kind s = E ∧ G.K r ∧ G.K s := by
  obtain ⟨a,b,ha,hb,d,_⟩ := G.pN hi hp
  obtain ⟨c,_,_,ac⟩ := G.next hi hp ha
  obtain ⟨d',_,_,bd⟩ := G.next hi hp hb
  obtain ⟨r,s,w,_,_,cov,he⟩ := G.owner hi hp
  obtain ⟨er,es⟩ := he (fun h => G.allP hi hp h)
  obtain ⟨j,hj,n⟩ := G.lower i a b c d'
  have jr : j = r ∨ j = s := by
    rcases G.reachP hi hp ha hb d hj n.1 n.2.1 n.2.2.1 with h|h|⟨t,h⟩
    · have := ac h n.1; grind
    · have := bd h n.1; grind
    · exact cov h
  refine ⟨r,s,w,er,es,?_⟩
  rcases jr with rfl|rfl
  · exact ⟨hj,(G.eFull hj er (G.flip w)).2⟩
  · exact ⟨(G.eFull hj es (G.flip (G.rev w))).2,hj⟩

theorem noFour (hi : G.K i) (ha : G.K a) (hb : G.K b) (hc : G.K c)
    (pi : G.kind i = P) (pa : G.kind a = P) (pb : G.kind b = P) (pc : G.kind c = P)
    (d : i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) : False := by
  obtain ⟨r,s,w,er,es,hr,hs⟩ := G.xOwner hi pi
  obtain ⟨x,y,z,ex,ey,hx,hy⟩ := G.xOwner ha pa
  have := G.sep (G.flip (G.rev (G.flip w)))
  have := G.sep (G.flip (G.rev (G.flip z)))
  have cover := @G.upper _ _ _ _ _ _ hi ha hb hc hr hs (by grind [six])
  have := cover hx; have := cover hy
  have xw : G.W a r s := by have := G.rev z; grind
  have := G.eLinear hr er (G.rev (G.flip w)) (G.rev (G.flip xw))
  grind

theorem noMiddle (hi : G.K i) (pi : G.kind i = P)
    (fa : G.F i a) (fb : G.F i b) (d : a ≠ b) (ha : G.K a) (hb : G.K b) : False := by
  obtain ⟨r,s,_,_,_,cov,_⟩ := G.owner hi pi
  obtain ⟨j,hj,n⟩ := G.lower i a b r s
  have pa := G.allP hi pi fa
  have pb := G.allP hi pi fb
  have := @G.irr i
  have dj : j ≠ i ∧ j ≠ a ∧ j ≠ b := by grind
  apply G.noFour hi ha hb hj pi pa pb _ (by grind)
  rcases G.reachP hi pi fa fb d hj dj.1 dj.2.1 dj.2.2 with h|h|⟨_,h⟩
  · exact G.allP ha pa h
  · exact G.allP hb pb h
  · have := cov h; grind

theorem noP (hi : G.K i) : G.kind i ≠ P := by
  intro pi
  obtain ⟨a,b,fa,fb,d,_⟩ := G.pN hi pi
  obtain ⟨r,s,_,_,_,cov,_⟩ := G.owner hi pi
  obtain ⟨c,fac,_,ac⟩ := G.next hi pi fa
  obtain ⟨d',fbd,_,bd⟩ := G.next hi pi fb
  have ka : G.K a ∨ G.K b := by
    obtain ⟨j,hj,n⟩ := G.lower i r s c d'
    by_cases h : j = a ∨ j = b
    · grind
    rcases G.reachP hi pi fa fb d hj n.1 (by grind) (by grind) with f|f|⟨_,f⟩
    · have := ac f n.1; grind
    · have := bd f n.1; grind
    · have := cov f; grind
  have bad {u v : V} (hu : G.K u) (fu : G.F i u) (fv : G.F i v) (duv : u ≠ v) : False := by
    obtain ⟨y,_,_,vy⟩ := G.next hi pi fv
    obtain ⟨j,hj,n⟩ := G.lower i r s u y
    have nj : j ≠ v := by
      intro h
      exact G.noMiddle hi pi fu fv duv hu (h ▸ hj)
    rcases G.reachP hi pi fu fv duv hj n.1 n.2.2.2.1 nj with f|f|⟨_,f⟩
    · exact G.noMiddle hu (G.allP hi pi fu) (G.sym fu) f n.1.symm hi hj
    · have := vy f n.1; grind
    · have := cov f; grind
  exact ka.elim (fun h => bad h fa fb d) (fun h => bad h fb fa d.symm)

-- If two Z incidences share a target but differ on their other
-- target, only one white incidence remains.
theorem rest (hi : G.K i) (zi : G.kind i = Z) (w : G.W i a b)
    (t : G.W i a c) (n : b ≠ c) :
    ∃ d e, G.W i d e ∧ G.K c ∧ G.K d ∧ G.K e ∧ six i a b c d e := by
  obtain ⟨p,q,r,s,x,y,wp,wr,wx,cov⟩ := G.zW hi zi
  have make {d e : V} (h : G.W i d e)
      (cover : ∀ {u v}, G.W i u v → Same u v a b ∨ Same u v a c ∨ Same u v d e) :
      G.W i d e ∧ G.K c ∧ G.K d ∧ G.K e ∧ six i a b c d e := by
    have all : ∀ {j}, G.K j → j = i ∨ j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = e := by
      intro j hj
      by_cases eq : i = j
      · grind
      rcases G.clique hi hj eq with f|⟨_,f,_⟩|⟨_,f⟩
      · exact (G.z0 zi f).elim
      · exact (G.z0 zi f).elim
      · have := cover f; grind only [Same]
    obtain ⟨_,_,_,hc,hd,he,dif⟩ := G.fullFive all
    exact ⟨h,hc,hd,he,dif⟩
  rcases cov w with hw|hw|hw <;> rcases cov t with ht|ht|ht
  · grind only [Same]
  · exact ⟨x,y,make wx (by intro u v g; have := cov g; grind only [Same])⟩
  · exact ⟨r,s,make wr (by intro u v g; have := cov g; grind only [Same])⟩
  · exact ⟨x,y,make wx (by intro u v g; have := cov g; grind only [Same])⟩
  · grind only [Same]
  · exact ⟨p,q,make wp (by intro u v g; have := cov g; grind only [Same])⟩
  · exact ⟨r,s,make wr (by intro u v g; have := cov g; grind only [Same])⟩
  · exact ⟨p,q,make wp (by intro u v g; have := cov g; grind only [Same])⟩
  · grind only [Same]

theorem forced (hi : G.K i) (ha : G.K a) (hb : G.K b) (hc : G.K c)
    (hd : G.K d) (he : G.K e) (w : G.W i a b) (t : G.W i a c)
    (dif : six i a b c d e) : G.kind i = Z ∧ G.W i d e := by
  have zi : G.kind i = Z := by
    cases h : G.kind i with
    | Z => rfl
    | E => have := G.eLinear hi h w t; grind [six]
    | P => exact (G.noP hi h).elim
  obtain ⟨x,y,h,_,hx,hy,ds⟩ := G.rest hi zi w t (by grind [six])
  have := G.upper hi ha hb hc hd he dif hx
  have := G.upper hi ha hb hc hd he dif hy
  have := G.rev h
  exact ⟨zi,by grind only [six]⟩

-- A repeated pair forces the other two pairs to repeat as well.
-- The forced Z types already give two full ZZZ triples through i.
theorem linear (hi : G.K i) (ha : G.K a) (hb : G.K b)
    (w : G.W i a b) (t : G.W i a c) : b = c := by
  apply Classical.byContradiction
  intro n
  have zi : G.kind i = Z := by
    cases h : G.kind i with
    | Z => rfl
    | E => exact (n (G.eLinear hi h w t)).elim
    | P => exact (G.noP hi h).elim
  obtain ⟨d,e,h,hc,hd,he,dif⟩ := G.rest hi zi w t n
  obtain ⟨za,k⟩ := G.forced ha hi hb hc hd he (G.flip w) (G.flip t) (by grind [six])
  obtain ⟨zd,p⟩ := G.forced hd he hi ha hb hc (G.rev (G.flip h)) (G.rev (G.flip k))
    (by grind [six])
  obtain ⟨ze,q⟩ := G.forced he hd hi ha hb hc (G.flip (G.rev (G.flip h)))
    (G.flip (G.rev (G.flip k))) (by grind [six])
  obtain ⟨zb,_⟩ := G.forced hb hc hd he hi ha (G.rev (G.flip p)) (G.rev (G.flip q))
    (by grind [six])
  exact G.zzz hi zi ha hb hd he w h (by grind [six]) (by grind [six]) za zb zd ze

theorem two (hi : G.K i) :
    ∃ a b c d, G.W i a b ∧ G.W i c d ∧ G.K a ∧ G.K b ∧ G.K c ∧ G.K d ∧
      a ≠ c ∧ a ≠ d := by
  cases h : G.kind i with
  | P => exact absurd h (G.noP hi)
  | E =>
    obtain ⟨a,b,c,d,w,t,n,m,_⟩ := G.eStar hi h
    obtain ⟨ha,hb⟩ := G.eFull hi h w
    obtain ⟨hc,hd⟩ := G.eFull hi h t
    exact ⟨a,b,c,d,w,t,ha,hb,hc,hd,n,m⟩
  | Z =>
    obtain ⟨a,b,c,d,e,f,w,t,z,cov⟩ := G.zW hi h
    have full {j : V} (hj : G.K j) :
        j = i ∨ j = a ∨ j = b ∨ j = c ∨ j = d ∨ j = e ∨ j = f := by
      by_cases eq : i = j
      · grind
      rcases G.clique hi hj eq with hh|⟨_,hh,_⟩|⟨_,hh⟩
      · exact (G.z0 h hh).elim
      · exact (G.z0 h hh).elim
      · have := cov hh; grind only [Same]
    have many : (G.K a ∧ G.K b ∧ G.K c ∧ G.K d) ∨
        (G.K a ∧ G.K b ∧ G.K e ∧ G.K f) ∨ (G.K c ∧ G.K d ∧ G.K e ∧ G.K f) := by
      have helper {x y u v r s : V}
          (hh : ∀ {j}, G.K j → j = i ∨ j = x ∨ j = y ∨ j = u ∨ j = v ∨ j = r ∨ j = s)
          (nx : ¬ (G.K x ∧ G.K y)) : G.K u ∧ G.K v ∧ G.K r ∧ G.K s := by
        by_cases hx : G.K x
        · have := G.fullFive (a := i) (b := x) (c := u) (d := v) (e := r) (f := s)
            (by intro j hj; have := hh hj; grind only)
          grind only
        · have := G.fullFive (a := i) (b := y) (c := u) (d := v) (e := r) (f := s)
            (by intro j hj; have := hh hj; grind only)
          grind only
      by_cases hab : G.K a ∧ G.K b
      · by_cases hcd : G.K c ∧ G.K d
        · grind
        · have := helper (x := c) (y := d) (u := a) (v := b) (r := e) (s := f)
            (by intro j hj; have := full hj; grind only) hcd
          grind only
      · exact .inr (.inr (helper full hab))
    have distinct {x y u v r s : V} (hx : G.K x) (hy : G.K y)
        (p : G.W i x y) (q : G.W i u v)
        (hh : ∀ {j}, G.K j → j = i ∨ j = x ∨ j = y ∨ j = u ∨ j = v ∨ j = r ∨ j = s) :
        x ≠ u ∧ x ≠ v := by
      obtain ⟨j,hj,n⟩ := G.lower i x y r s
      have := hh hj
      constructor
      · intro he; subst u; have := G.linear hi hx hy p q; grind
      · intro he; subst v; have := G.linear hi hx hy p (G.rev q); grind
    rcases many with ⟨ha,hb,hc,hd⟩|⟨ha,hb,he,hf⟩|⟨hc,hd,he,hf⟩
    · exact ⟨a,b,c,d,w,t,ha,hb,hc,hd,distinct ha hb w t full⟩
    · exact ⟨a,b,e,f,w,z,ha,hb,he,hf,distinct (r := c) (s := d) ha hb w z
        (by intro j hj; have := full hj; grind only)⟩
    · exact ⟨c,d,e,f,t,z,hc,hd,he,hf,distinct (r := a) (s := b) hc hd t z
        (by intro j hj; have := full hj; grind only)⟩

theorem diff (w : G.W i a b) : i ≠ a ∧ i ≠ b ∧ a ≠ b :=
  ⟨G.sep w,G.sep (G.rev w),G.sep (G.rev (G.flip w))⟩

theorem separate (hi : G.K i) (ha : G.K a) (hb : G.K b) (w : G.W i a b) (t : G.W i c d) (n : a ≠ c) (m : a ≠ d) :
    b ≠ c ∧ b ≠ d := by
  constructor
  · intro h; subst c; exact m (G.linear hi hb ha (G.rev w) t)
  · intro h; subst d; exact n (G.linear hi hb ha (G.rev w) (G.rev t))

theorem second (ha : G.K a) (hb : G.K b) (w : G.W i a b) (hi : G.K i) :
    ∃ c d, G.W i c d ∧ G.K c ∧ G.K d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  obtain ⟨x,y,z,t,h₁,h₂,hx,hy,hz,ht,n,m⟩ := G.two hi
  have := G.separate hi hx hy h₁ h₂ n m
  by_cases h : a ≠ x ∧ a ≠ y
  · exact ⟨x,y,h₁,hx,hy,h.1,h.2,G.separate hi ha hb w h₁ h.1 h.2⟩
  · have u : a ≠ z := by grind
    have v : a ≠ t := by grind
    exact ⟨z,t,h₂,hz,ht,u,v,G.separate hi ha hb w h₂ u v⟩

structure Layout (a b c d e f : V) : Prop where
  ka : G.K a
  kb : G.K b
  kc : G.K c
  kd : G.K d
  ke : G.K e
  kf : G.K f
  distinct : six a b c d e f
  one : G.W a b c
  two : G.W a d e
  three : G.W b d f
  four : G.W c e f

theorem cross (w : G.W a b c) (t : G.W a d e)
    (ha : G.K a) (hb : G.K b) (hc : G.K c) (hd : G.K d) (he : G.K e) (hf : G.K f)
    (dif : six a b c d e f) : G.W b d f ∨ G.W b e f := by
  obtain ⟨x,y,h,hx,hy,n⟩ := G.second ha hc (G.flip w) hb
  have := G.diff h
  have := G.upper ha hb hc hd he hf dif hx
  have := G.upper ha hb hc hd he hf dif hy
  have nd : ¬ G.W b d e := by
    intro h'
    have := G.linear hd he hb (G.rev (G.flip h')) (G.rev (G.flip t))
    grind [six]
  have := G.rev h
  grind only [six]

theorem layout (ha : G.K a) : ∃ b c d e f, G.Layout a b c d e f := by
  obtain ⟨b,c,d,e,w,t,hb,hc,hd,he,n,m⟩ := G.two ha
  obtain ⟨f,hf,nf⟩ := G.lower a b c d e
  have := G.diff w; have := G.diff t; have := G.separate ha hb hc w t n m
  have dif : six a b c d e f := by grind [six]
  rcases G.cross w t ha hb hc hd he hf dif with h|h <;>
    rcases G.cross (G.rev w) t ha hc hb hd he hf (by grind [six]) with h'|h'
  · have := G.linear hd hf hb (G.rev (G.flip h)) (G.rev (G.flip h')); grind [six]
  · exact ⟨b,c,d,e,f,ha,hb,hc,hd,he,hf,dif,w,t,h,h'⟩
  · exact ⟨b,c,e,d,f,ha,hb,hc,he,hd,hf,by grind [six],w,G.rev t,h,h'⟩
  · have := G.linear he hf hb (G.rev (G.flip h)) (G.rev (G.flip h')); grind [six]

-- Link a f records either an edge of F, a path through an M outside K
-- (a P with two E neighbors), or a pair of Z's at a partial white center.
def Link (a f : V) : Prop :=
  (G.kind a = E ∧ G.kind f = E ∧ (G.F a f ∨
    ∃ u, ¬ G.K u ∧ G.kind u = P ∧ G.F a u ∧ G.F u f)) ∨
  (G.kind a = Z ∧ G.kind f = Z ∧ ∃ u, ¬ G.K u ∧ G.W a f u)

theorem link (w : G.W a b c) (t : G.W a d e)
    (ha : G.K a) (hb : G.K b) (hc : G.K c) (hd : G.K d) (he : G.K e) (hf : G.K f)
    (dif : six a b c d e f) : G.Link a f := by
  have := G.noP ha; have := G.noP hf
  have ord (h : G.path a f) : G.kind a = E ∧ G.kind f = E := by
    have n : G.kind a ≠ Z ∧ G.kind f ≠ Z := by
      rcases h with h|⟨u,h,h'⟩
      · exact ⟨G.notZ h,G.notZ (G.sym h)⟩
      · exact ⟨G.notZ h,G.notZ (G.sym h')⟩
    cases x : G.kind a <;> cases y : G.kind f <;> grind
  rcases G.clique ha hf (by grind [six]) with h|⟨u,h,h'⟩|⟨u,h⟩
  · obtain ⟨ea,ef⟩ := ord (.inl h)
    exact .inl ⟨ea,ef,.inl h⟩
  · obtain ⟨ea,ef⟩ := ord (.inr ⟨u,h,h'⟩)
    have pu : G.kind u = P := by
      have := G.notZ h'
      have : G.kind u ≠ E := fun he => by have := G.e1 he (G.sym h) h'; grind [six]
      cases x : G.kind u <;> grind
    exact .inl ⟨ea,ef,.inr ⟨u,fun hu => G.noP hu pu,pu,h,h'⟩⟩
  · have nu : ¬ G.K u := by
      intro hu
      have := G.diff h
      have ne (x y : V) (hx : G.K x) (hy : G.K y) (g : G.W a x y) (n : f ≠ y) : u ≠ x := by
        intro eq; subst x; exact n (G.linear ha hx hy g (G.rev h) |>.symm)
      have := ne b c hb hc w (by grind [six])
      have := ne c b hc hb (G.rev w) (by grind [six])
      have := ne d e hd he t (by grind [six])
      have := ne e d he hd (G.rev t) (by grind [six])
      have := G.upper ha hb hc hd he hf dif hu; grind
    have n₁ : G.kind a ≠ E := fun e => nu (G.eFull ha e h).2
    have n₂ : G.kind f ≠ E := fun e => nu (G.eFull hf e (G.flip h)).2
    have za : G.kind a = Z := by cases x : G.kind a <;> grind
    have zf : G.kind f = Z := by cases x : G.kind f <;> grind
    exact .inr ⟨za,zf,u,nu,h⟩

-- Write the three links as (a,f), (b,e), (c,d).
theorem swap12 (l : G.Layout a b c d e f) : G.Layout b a c d f e := by
  obtain ⟨ha,hb,hc,hd,he,hf,dif,w,t,u,v⟩ := l
  exact ⟨hb,ha,hc,hd,hf,he,by grind [six],G.flip w,u,t,G.rev v⟩

theorem swap23 (l : G.Layout a b c d e f) : G.Layout a c b e d f := by
  obtain ⟨ha,hb,hc,hd,he,hf,dif,w,t,u,v⟩ := l
  exact ⟨ha,hc,hb,he,hd,hf,by grind [six],G.rev w,G.rev t,v,u⟩

open Classical in
noncomputable def rank (x y : V) : Nat :=
  if G.kind x = Z then 2 else if G.F x y then 0 else 1

def Sorted (a b c d e f : V) : Prop := G.Layout a b c d e f ∧
  G.rank a f ≥ G.rank b e ∧ G.rank b e ≥ G.rank c d

theorem sort (l : G.Layout a b c d e f) : ∃ a b c d e f, G.Sorted a b c d e f := by
  by_cases x : G.rank a f ≥ G.rank b e
  · by_cases y : G.rank b e ≥ G.rank c d
    · exact ⟨a,b,c,d,e,f,l,x,y⟩
    · by_cases z : G.rank a f ≥ G.rank c d
      · exact ⟨a,c,b,e,d,f,G.swap23 l,z,by omega⟩
      · exact ⟨c,a,b,e,f,d,G.swap12 (G.swap23 l),by omega,x⟩
  · by_cases y : G.rank a f ≥ G.rank c d
    · exact ⟨b,a,c,d,f,e,G.swap12 l,by omega,y⟩
    · by_cases z : G.rank b e ≥ G.rank c d
      · exact ⟨b,c,a,f,d,e,G.swap23 (G.swap12 l),z,by omega⟩
      · exact ⟨c,b,a,f,e,d,G.swap12 (G.swap23 (G.swap12 l)),by omega,by omega⟩

def Direct (x y : V) := G.kind x = E ∧ G.kind y = E ∧ G.F x y
def Middle (x y : V) := G.kind x = E ∧ G.kind y = E ∧
  ∃ u, ¬ G.K u ∧ G.kind u = P ∧ G.F x u ∧ G.F u y
def Partial (x y : V) := G.kind x = Z ∧ G.kind y = Z ∧
  ∃ u, ¬ G.K u ∧ G.W x y u

theorem rankCases (h : G.Link a f) :
    (G.rank a f = 0 ∧ G.Direct a f) ∨ (G.rank a f = 1 ∧ G.Middle a f) ∨
    (G.rank a f = 2 ∧ G.Partial a f) := by
  rcases h with ⟨ea,ef,h|⟨u,nu,pu,h,h'⟩⟩|⟨za,zf,h⟩
  · exact .inl ⟨by simp [rank,ea,h], ea,ef,h⟩
  · have n : ¬ G.F a f := by
      intro hf
      have := G.e1 ea h hf; grind
    exact .inr (.inl ⟨by simp [rank,ea,n],ea,ef,u,nu,pu,h,h'⟩)
  · exact .inr (.inr ⟨by simp [rank,za],za,zf,h⟩)

def OrderedLinks (a b c d e f : V) :=
  (G.Direct a f ∧ G.Direct b e ∧ G.Direct c d) ∨
  ((G.Partial a f ∨ G.Middle a f) ∧
    ((G.Direct b e ∧ G.Direct c d) ∨
      (G.Middle b e ∧ G.Direct c d) ∨
      (G.Middle b e ∧ G.Middle c d)))

theorem classify (hi : G.K i) :
    ∃ a b c d e f, G.Layout a b c d e f ∧ G.OrderedLinks a b c d e f := by
  obtain ⟨_,_,_,_,_,l⟩ := G.layout hi
  obtain ⟨a,b,c,d,e,f,l,x,y⟩ := G.sort l
  refine ⟨a,b,c,d,e,f,l,?_⟩
  have l' := G.swap12 l
  have l'' := G.swap12 (G.swap23 l)
  have casesOf {a b c d e f : V} (p : G.Layout a b c d e f) :=
    G.rankCases (G.link p.one p.two p.ka p.kb p.kc p.kd p.ke p.kf p.distinct)
  have := casesOf l
  have := casesOf l'
  have := casesOf l''
  have bad (m : G.Partial a f) (n : G.Partial b e) : False := by
    have := l.distinct
    cases h : G.kind c with
    | P => exact G.noP l.kc h
    | Z =>
      exact G.zzz l.kc h l.ka l.kb l.ke l.kf (G.flip (G.rev l.one)) l.four
        (by grind [six]) (by grind [six]) m.1 n.1 n.2.1 m.2.1
    | E =>
      exact G.ezz l.kc h l.ka l.kb l.ke l.kf (G.flip (G.rev l.one)) l.four
        (by grind [six]) (by grind [six]) m.1 n.1 n.2.1 m.2.1
  unfold OrderedLinks
  grind only

-- Two candidate cliques in the same nonwhite graph with the same white
-- triples. No disjointness hypothesis on the two cliques is needed.
structure Common (H : Frame V) : Prop where
  kindEq : G.kind = H.kind
  fEq : G.F = H.F
  wEq : G.W = H.W

theorem touches (hi : G.K i) (w : G.W i a b) : G.K a ∨ G.K b := by
  cases h : G.kind i with
  | P => exact absurd h (G.noP hi)
  | E => exact .inl (G.eFull hi h w).1
  | Z =>
    obtain ⟨p,q,r,s,x,y,_,_,_,cov⟩ := G.zW hi h
    have full {j : V} (hj : G.K j) :
        j = i ∨ j = p ∨ j = q ∨ j = r ∨ j = s ∨ j = x ∨ j = y := by
      by_cases eq : i = j
      · grind
      rcases G.clique hi hj eq with hh|⟨_,hh,_⟩|⟨_,hh⟩
      · exact (G.z0 h hh).elim
      · exact (G.z0 h hh).elim
      · have := cov hh; grind only [Same]
    rcases cov w with hw|hw|hw
    · obtain ⟨j,hj,n⟩ := G.lower i r s x y
      have := full hj; grind only [Same]
    · obtain ⟨j,hj,n⟩ := G.lower i p q x y
      have := full hj; grind only [Same]
    · obtain ⟨j,hj,n⟩ := G.lower i p q r s
      have := full hj; grind only [Same]

theorem hasEpair (hi : G.K i) (zi : G.kind i = Z) :
    ∃ u v, G.W i u v ∧ G.K u ∧ G.K v ∧ G.kind u = E ∧ G.kind v = E := by
  obtain ⟨a,b,c,d,e,f,l,o⟩ := G.classify hi
  have := G.upper l.ka l.kb l.kc l.kd l.ke l.kf l.distinct hi
  have ee : G.kind b = E ∧ G.kind c = E ∧ G.kind d = E ∧ G.kind e = E := by
    unfold OrderedLinks Direct Middle at o
    grind only
  have : i = a ∨ i = f := by grind only
  rcases this with rfl|rfl
  · exact ⟨b,c,l.one,l.kb,l.kc,ee.1,ee.2.1⟩
  · exact ⟨c,e,G.flip (G.rev l.four),l.kc,l.ke,ee.2.1,ee.2.2.2⟩

variable {H : Frame V} {x : V}

theorem eOverlap (co : G.Common H) (hi : G.K i) (ei : G.kind i = E)
    (hi' : H.K i) (hx : H.K x) : G.K x := by
  by_cases eq : x = i
  · exact eq.symm ▸ hi
  have nx : G.kind x ≠ P := by rw [co.kindEq]; exact H.noP hx
  have hit : G.path i x ∨ ∃ u, G.W i x u := by
    unfold path
    rw [co.fEq,co.wEq]
    have := H.clique hi' hx (Ne.symm eq)
    grind only
  rcases hit with px|⟨u,w⟩
  · obtain ⟨a,b,c,d,_,_,hw⟩ := G.ePairs hi ei
    obtain ⟨j,hj,n⟩ := G.lower i a b c d
    have pj : G.path i j := by
      rcases G.clique hi hj (by grind) with p|p|⟨t,p⟩
      · exact .inl p
      · exact .inr p
      · have := hw p; grind
    have := G.onePath hi ei (.inr nx) eq px (.inl hj) n.1 pj
    grind
  · exact (G.eFull hi ei w).1

theorem overlap (co : G.Common H) (hi : G.K i) (hi' : H.K i) (hx : H.K x) : G.K x := by
  cases h : G.kind i with
  | P => exact absurd h (G.noP hi)
  | E => exact G.eOverlap co hi h hi' hx
  | Z =>
    obtain ⟨u,v,w,hu,hv,eu,ev⟩ := G.hasEpair hi h
    rw [co.wEq] at w
    rcases H.touches hi' w with p|p
    · exact G.eOverlap co hu eu p hx
    · exact G.eOverlap co hv ev p hx

-- The third nonwhite vertex of a partial pair belongs to no candidate
-- clique, irrespective of its kind.
theorem outside (co : G.Common H) (ha : G.K a) (hf : G.K f) (nu : ¬G.K u)
    (w : G.W a f u) : ¬H.K u := by
  intro hu
  have w' : H.W u a f := by rw [←co.wEq]; exact G.flip (G.rev w)
  rcases H.touches hu w' with h|h
  · exact nu (G.overlap co ha h hu)
  · exact nu (G.overlap co hf h hu)

-- A Z has only three incidences. Two different pairs with outside targets
-- would leave at most four other clique vertices in reach.
theorem single (ha : G.K a) (hf : G.K f) (nu : ¬ G.K u) (nv : ¬ G.K v)
    (w : G.W a f u) (w' : G.W a b v) : b = f ∧ v = u := by
  have za : G.kind a = Z := by
    cases h : G.kind a with
    | Z => rfl
    | E => exact (nu (G.eFull ha h w).2).elim
    | P => exact (G.noP ha h).elim
  obtain ⟨p,q,r,s,x,y,_,_,_,cov⟩ := G.zW ha za
  have full {j : V} (hj : G.K j) :
      j = a ∨ j = p ∨ j = q ∨ j = r ∨ j = s ∨ j = x ∨ j = y := by
    by_cases eq : a = j
    · grind
    rcases G.clique ha hj eq with hh|⟨_,hh,_⟩|⟨_,hh⟩
    · exact (G.z0 za hh).elim
    · exact (G.z0 za hh).elim
    · have := cov hh; grind only [Same]
  obtain ⟨i,hi,ni⟩ := G.lower a f b p q
  obtain ⟨j,hj,nj⟩ := G.lower a f b r s
  obtain ⟨k,hk,nk⟩ := G.lower a f b x y
  have := full hi
  have := full hj
  have := full hk
  rcases cov w with h|h|h <;> rcases cov w' with h'|h'|h' <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h' with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    clear cov full <;> grind only

theorem fixedPartial (ha : G.K a) (hf : G.K f) (p : G.Partial a f) :
    ∃ u, G.W a f u ∧ ¬ G.K u ∧ (∀ H : Frame V, G.Common H → ¬ H.K u) ∧
      (∀ {b v}, G.W a b v → ¬ G.K v → b = f ∧ v = u) ∧
      (∀ {b v}, G.W f b v → ¬ G.K v → b = a ∧ v = u) := by
  obtain ⟨_,_,u,nu,w⟩ := p
  exact ⟨u,w,nu,fun _ co => G.outside co ha hf nu w,
    fun h n => G.single ha hf nu n w h,
    fun h n => G.single hf ha nu n (G.flip w) h⟩

theorem fixedMiddle (m : G.Middle a f) :
    ∃ u, G.F a u ∧ G.F u f ∧ (∀ H : Frame V, G.Common H → ¬ H.K u) ∧
      (∀ {v}, G.F a v → v = u) ∧ (∀ {v}, G.F f v → v = u) := by
  obtain ⟨ea,ef,u,_,pu,h,k⟩ := m
  refine ⟨u,h,k,?_,fun t => G.e1 ea t h,fun t => G.e1 ef t (G.sym k)⟩
  intro H co hu
  rw [co.kindEq] at pu
  exact H.noP hu pu

end Frame

-- Consistency witness for the hypotheses, using the all-direct case.
namespace Example
abbrev U := Fin 6
def mate (i j : U) := i.val / 2 = j.val / 2 ∧ i ≠ j
def triple (i j k : U) : Prop :=
  i.val / 2 ≠ j.val / 2 ∧ i.val / 2 ≠ k.val / 2 ∧ j.val / 2 ≠ k.val / 2 ∧
  (i.val + j.val + k.val) % 2 = 0
instance (i j : U) : Decidable (mate i j) := by unfold mate; infer_instance
instance (i j k : U) : Decidable (triple i j k) := by unfold triple; infer_instance

set_option synthInstance.maxSize 512
set_option maxHeartbeats 4000000 in
theorem possible : ∃ G : Frame U, G.K 0 := by
  refine ⟨{ K := fun _ => True
            kind := fun _ => E
            F := mate
            W := triple
            lower := ?_
            upper := ?_
            clique := ?_
            sym := ?_
            irr := ?_
            flip := ?_
            rev := ?_
            sep := ?_
            z0 := ?_
            e1 := ?_
            pOther := ?_
            p2 := ?_
            pN := ?_
            owner := ?_
            tBound := ?_
            ePairs := ?_
            zW := ?_
            zzz := ?_
            ezz := ?_ }, trivial⟩
  · intro a b c d e
    apply Classical.byContradiction
    intro h
    have hs : List.finRange 6 ⊆ [a,b,c,d,e] := by
      intro i _
      simp
      apply Classical.byContradiction
      intro neg
      exact h ⟨i,trivial,by grind⟩
    have := (List.nodup_finRange 6).length_le_of_subset hs
    simp at this
  · intro a b c d e f _ _ _ _ _ _ dif i _
    apply Classical.byContradiction
    intro h
    have hn : [i,a,b,c,d,e,f].Nodup := by simp; grind [six]
    have := hn.length_le_of_subset (l₂ := List.finRange 6) (fun {x} _ => List.mem_finRange x)
    simp at this
  all_goals first | (intros; contradiction) | skip
  case refine_16 =>
    let plus (i : U) (k : Nat) : U := ⟨(i.val + k) % 6, by omega⟩
    let ev (i : U) : U := ⟨i.val / 2 * 2, by omega⟩
    have h : ∀ i : U, triple i (plus (ev i) 2) (plus i 4) ∧
        triple i (plus (ev i) 3) (plus (ev i) (5 - i.val % 2)) ∧
        (∀ j k, triple i j k →
          (j = plus (ev i) 2 ∧ k = plus i 4) ∨ (j = plus i 4 ∧ k = plus (ev i) 2) ∨
          (j = plus (ev i) 3 ∧ k = plus (ev i) (5 - i.val % 2)) ∨
          (j = plus (ev i) (5 - i.val % 2) ∧ k = plus (ev i) 3)) := by
      unfold plus ev
      decide +kernel
    intro i _ _
    exact ⟨_,_,_,_,(h i).1,(h i).2.1,fun {_ _} => (h i).2.2 _ _⟩
  all_goals decide +kernel
end Example
end Shape
