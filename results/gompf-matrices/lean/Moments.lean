import Balance
namespace Gompf.Gram

def q (p : M) := adj p
def r (p : M) := scale (-1) (adj (minusId p))
def diff (p : M) := scale (-1) (minusId p)

def Commutes (p a : M) := UnitDet a ∧ mul p a = mul a p

variable {p a b : M}

theorem self (h : CS p) : Commutes p p := ⟨.inl h.1,rfl⟩

theorem compose (u : Commutes p a) (v : Commutes p b) : Commutes p (mul a b) := by
  constructor
  · unfold UnitDet
    rw [detMul]
    rcases u.1 with e|e <;> rcases v.1 with f|f <;> rw [e,f] <;> decide
  · rw [←mulAssoc,u.2,mulAssoc,v.2,mulAssoc]

theorem qp (h : CS p) : mul (q p) p = eye := by
  rw [q,adjMul,h.1]; ext <;> simp [scale,sc]

theorem pq (h : CS p) : mul p (q p) = eye := by
  rw [q,mulAdj,h.1]; ext <;> simp [scale,sc]

theorem cq (h : CS p) : Commutes p (q p) := by
  have e := congrArg det (qp h)
  rw [detMul,h.1,Int.mul_one,show det eye = 1 by decide] at e
  exact ⟨.inl e, by rw [pq h,qp h]⟩

theorem diffDet (a : M) : det (diff a) = -det (minusId a) := by
  simp only [det,diff,scale,sc,dot,cross]; grind only

theorem cdiff (u : Commutes p a) (d : UnitDet (minusId a)) : Commutes p (diff a) := by
  refine ⟨by unfold UnitDet; rw [diffDet]; unfold UnitDet at d; omega,?_⟩
  rw [diff,mulScale,scaleMul,minusEq u.2.symm]

theorem dp (h : CS p) : Commutes p (diff p) := cdiff (self h) (.inl h.2)


def sub (a b : M) : M :=
  ⟨⟨a.a.x-b.a.x,a.a.y-b.a.y,a.a.z-b.a.z⟩,
   ⟨a.b.x-b.b.x,a.b.y-b.b.y,a.b.z-b.b.z⟩,
   ⟨a.c.x-b.c.x,a.c.y-b.c.y,a.c.z-b.c.z⟩⟩

theorem mSub (a b : M) : mul (minusId a) b = sub (mul a b) b := by
  ext <;> simp only [sub,mul,tp,mv,dot,minusId] <;> grind only

theorem dq (h : CS p) : Commutes p (diff (q p)) := by
  apply cdiff (cq h)
  have e : mul (minusId (q p)) p = diff p := by
    rw [mSub,qp h]; ext <;> simp only [sub,eye,diff,minusId,scale,sc] <;> grind only
  have b := congrArg det e
  rw [detMul,h.1,Int.mul_one,diffDet,h.2] at b
  exact .inr b

theorem rd (h : CS p) : mul (r p) (diff p) = eye := by
  rw [r,diff,scaleMul,mulScale,adjMul,h.2]
  ext <;> simp [scale,sc]

theorem cr (h : CS p) : Commutes p (r p) := by
  have e := congrArg det (rd h)
  rw [detMul,diffDet,h.2,show det eye = 1 by decide] at e
  refine ⟨.inr (by omega),?_⟩
  have i := mulInv (dp h).1
  have z : r p = inverse (diff p) := by
    have g := congrArg (fun b => mul (r p) b) i
    simp only [←mulAssoc,rd h,eyeMul,mulEye] at g
    exact g.symm
  rw [z]
  have b := congrArg (fun D => mul (inverse (diff p)) (mul D (inverse (diff p)))) (dp h).2
  change mul _ (mul (mul p _) _) = mul _ (mul (mul _ p) _) at b
  rw [mulAssoc,mulInv (dp h).1,mulEye,←mulAssoc,←mulAssoc,invMul (dp h).1,eyeMul] at b
  exact b.symm

theorem dr (h : CS p) : Commutes p (diff (r p)) := by
  apply cdiff (cr h)
  have e : mul (minusId (r p)) (diff p) = p := by
    rw [mSub,rd h]; ext <;> simp only [sub,eye,diff,minusId,scale,sc] <;> grind only
  have b := congrArg det e
  rw [detMul,diffDet,h.2,h.1] at b
  exact .inr (by omega)


variable (L w : V)

theorem sum (p : M) :
    dot L (mv p w) + dot L (mv (q p) w) + dot L (mv (r p) w) = (tr p-1)*dot L w := by
  simp only [r,q,adj,minusId,scale,sc,tr,dot,cross,tp,mv]; grind only

theorem diff_apply (p : M) :
    dot L (mv (diff p) w) = dot L w - dot L (mv p w) := by
  simp only [diff,minusId,scale,sc,mv,dot]; grind only

theorem apply_diff (a p : M) :
    dot L (mv a (mv (diff p) w)) = dot L (mv a w) - dot L (mv a (mv p w)) := by
  simpa only [dotFlip] using diff_apply (mv (tp a) L) w p

theorem rp (h : CS p) :
    dot L (mv (r p) (mv p w)) = dot L (mv (r p) w) - dot L w := by
  have e := apply_diff L w (r p) p
  rw [←mvMul,rd h,eyeV] at e
  omega

theorem rq (h : CS p) :
    dot L (mv (r p) (mv (q p) w)) = dot L (mv (q p) w) + dot L (mv (r p) w) := by
  have e := rp L (mv (q p) w) h
  rw [←mvMul p (q p),pq h,eyeV] at e
  omega

theorem pr (h : CS p) :
    dot L (mv p (mv (r p) w)) = dot L (mv (r p) w) - dot L w := by
  rw [←mvMul,(cr h).2,mvMul,rp L w h]

theorem qr (h : CS p) :
    dot L (mv (q p) (mv (r p) w)) = dot L (mv (q p) w) + dot L (mv (r p) w) := by
  have e := congrArg (fun a => mul (q p) (mul a (q p))) (cr h).2
  change mul _ (mul (mul p _) _) = mul _ (mul (mul _ p) _) at e
  rw [mulAssoc,←mulAssoc,qp h,eyeMul,mulAssoc,pq h,mulEye] at e
  rw [←mvMul,←e,mvMul,rq L w h]

theorem pp (h : CS p) :
    dot L (mv p (mv p w)) = t (tr p) (dot L (mv p w)) (dot L (mv (r p) w)) := by
  have e := sum L (mv p w) p
  rw [←mvMul (q p) p,qp h,eyeV,rp L w h] at e
  unfold t; omega

theorem qq (h : CS p) :
    dot L (mv (q p) (mv (q p) w)) =
      u (tr p) (dot L w) (dot L (mv (q p) w)) (dot L (mv (r p) w)) := by
  have e := sum L (mv (q p) w) p
  rw [←mvMul p (q p),pq h,eyeV,rq L w h] at e
  unfold u; grind only

theorem rr (h : CS p) :
    dot L (mv (r p) (mv (r p) w)) =
      v (tr p) (dot L w) (dot L (mv (q p) w)) (dot L (mv (r p) w)) := by
  have e := sum L (mv (r p) w) p
  rw [pr L w h,qr L w h] at e
  unfold v; grind only


def score (p : M) (L w : V) :=
  size (t (tr p) (dot L (mv p w)) (dot L (mv (r p) w)))
    (u (tr p) (dot L w) (dot L (mv (q p) w)) (dot L (mv (r p) w)))
    (v (tr p) (dot L w) (dot L (mv (q p) w)) (dot L (mv (r p) w)))

theorem comparisons (h : CS p) (hm : ∀ a, Commutes p a → score p L w ≤ score p L (mv a w)) :
    let y := dot L w
    let P := dot L (mv p w)
    let Q := dot L (mv (q p) w)
    let R := dot L (mv (r p) w)
    Comparisons (tr p) y P Q R (t (tr p) P R) (u (tr p) y Q R) (v (tr p) y Q R) := by
  have e := sum L w p
  have e₁ : mv (q p) (mv p w) = w := by rw [←mvMul,qp h,eyeV]
  have e₂ : mv p (mv (q p) w) = w := by rw [←mvMul,pq h,eyeV]
  dsimp only
  constructor
  · apply Int.le_trans (hm p (self h))
    apply Int.le_of_eq
    rw [score,pp L w h,e₁,rp L w h]
    congr 1 <;> simp only [t,u,v] <;> grind only
  · apply Int.le_trans (hm _ (cq h))
    apply Int.le_of_eq
    rw [score,e₂,qq L w h,rq L w h]
    congr 1 <;> simp only [t,u,v] <;> grind only
  · apply Int.le_trans (hm _ (cr h))
    apply Int.le_of_eq
    rw [score,pr L w h,qr L w h,rr L w h]
    congr 1 <;> simp only [t,u,v] <;> grind only
  · apply Int.le_trans (hm _ (dp h))
    apply Int.le_of_eq
    simp only [score,apply_diff,diff_apply,pp L w h,e₁,rp L w h]
    congr 1 <;> simp only [t,u,v] <;> grind only
  · apply Int.le_trans (hm _ (dq h))
    apply Int.le_of_eq
    simp only [score,apply_diff,diff_apply,e₂,qq L w h,rq L w h]
    congr 1 <;> simp only [t,u,v] <;> grind only
  · apply Int.le_trans (hm _ (dr h))
    apply Int.le_of_eq
    simp only [score,apply_diff,diff_apply,pr L w h,qr L w h,rr L w h]
    congr 1 <;> simp only [t,u,v] <;> grind only


theorem minimum {α : Type} (P : α → Prop) (f : α → Int)
    (nonneg : ∀ a, 0 ≤ f a) (a : α) (ha : P a) :
    ∃ b, P b ∧ ∀ c, P c → f b ≤ f c := by
  generalize h : (f a).toNat = k
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    by_cases e : ∃ b, P b ∧ f b < f a
    · obtain ⟨b,hb,t⟩ := e
      have r := nonneg b
      exact ih (f b).toNat (by omega) b hb rfl
    · exact ⟨a,ha,fun c hc => Int.le_of_not_gt (fun x => e ⟨c,hc,x⟩)⟩

def Balanced (p : M) (L w : V) :=
  Bounds (tr p) (dot L w) (dot L (mv p w)) (dot L (mv (q p) w)) (dot L (mv (r p) w))

theorem exists_balanced (h : CS p) (hn : 30000 ≤ tr p) :
    ∃ a, Commutes p a ∧ Balanced p L (mv a w) := by
  obtain ⟨a,ha,e⟩ := minimum (Commutes p) (fun c => score p L (mv c w))
    (fun _ => Int.add_nonneg (Int.add_nonneg (mag_ge _) (mag_ge _)) (mag_ge _))
    eye ⟨.inl (by decide),by simp⟩
  refine ⟨a,ha,balanced hn (sum L (mv a w) p) (comparisons L (mv a w) h ?_)⟩
  intro b hb
  rw [←mvMul]
  exact e _ (compose hb ha)

#print axioms exists_balanced

end Gompf.Gram
