import Linear

namespace Gompf

def S (a b c d t f : Int) : M := ⟨⟨0,a,b⟩,⟨0,c,d⟩,⟨1,t,f⟩⟩
def residue (c d : Int) : Flag := ⟨(c-1) % mag d + 1,mag d⟩

theorem normS {a b c d t f : Int} :
    CS (S a b c d t f) ↔ a*d-b*c = 1 ∧ b = (c-1)*(f-1)-d*t := by
  simp only [CS, S, minusId, det, dot, cross]
  constructor
  · rintro ⟨_,_⟩; constructor <;> grind only
  · rintro ⟨_,_⟩; constructor <;> grind only

theorem divOne {a : Int} (h : a ∣ 1) : a = 1 ∨ a = -1 := by
  by_cases q : 0 ≤ a
  · exact Or.inl (Int.eq_one_of_dvd_one q h)
  have e := Int.eq_one_of_dvd_one (by omega : 0 ≤ -a) (Int.neg_dvd.mpr h)
  omega

theorem dNonzero {a b c d t f : Int} (h : CS (S a b c d t f)) : d ≠ 0 := by
  obtain ⟨i,j⟩ := normS.mp h
  intro hd
  have h₁ := divOne (show c ∣ 1 from ⟨-b,by grind only⟩)
  have h₂ := divOne (show c-1 ∣ 1 from ⟨-(f-1)*c,by grind only⟩)
  omega

theorem magDvd (d : Int) : mag d ∣ d := by
  by_cases q : 0 ≤ d
  · rw [show mag d = d by unfold mag; omega]; exact Int.dvd_refl _
  · exact ⟨-1,by unfold mag; omega⟩

theorem residueEq (c d : Int) : mag d ∣ c-(residue c d).r :=
  ⟨(c-1)/mag d,by simp only [residue]; have := Int.emod_add_mul_ediv (c-1) (mag d); omega⟩

theorem atS {a b c d t f : Int} (h : CS (S a b c d t f)) :
    Has (S a b c d t f) (residue c d) := by
  have hd := dNonzero h
  have pos : mag d > 0 := by unfold mag; omega
  have lo := Int.emod_nonneg (c-1) (by omega : mag d ≠ 0)
  have hi := Int.emod_lt_of_pos (c-1) pos
  refine ⟨h,by simp only [residue]; omega,by simp only [residue]; omega,
          ⟨1,0,0⟩,⟨0,-1,0⟩,⟨⟨1,0,0⟩,by decide⟩,⟨⟨0,-1,0⟩,by decide⟩,?_,?_,?_⟩
  · ext <;> simp [cross,mv,dot,S]
  · simp [value,cross,mv,dot,S,residue,mag]; omega
  · intro w
    obtain ⟨k,hk⟩ := residueEq c d
    obtain ⟨l,hl⟩ := magDvd d
    refine ⟨-k*w.y-l*w.z,?_⟩
    simp only [S,dot,mv,residue] at *
    grind only

theorem twistS (a b c d t f : Int) :
    mul Δ (S a b c d t f) = S (a-c) (b-d) c d (t+c) (f+d) := by
  ext <;> simp [S,Δ,mul,tp,mv,dot] <;> omega

theorem twistLeft {A : M} (h : CS A) (u : CS (mul Δ A))
    (hx : A.a.x = 0) (hy : A.b.x = 0) (hz : A.c.x = 1) :
    ∃ r, Ray A (mul Δ A) r := by
  have e : A = S A.a.y A.a.z A.b.y A.b.z A.c.y A.c.z := by
    ext <;> simp [S,hx,hy,hz]
  rw [e] at h u ⊢
  rw [twistS] at u ⊢
  refine ⟨_, atS h, atS u,?_⟩
  simp only [tr,S,residue]
  rw [show 0 + A.b.y + (A.c.z + A.b.z) - (0 + A.b.y + A.c.z) = A.b.z by omega]; exact magDvd _

theorem twistRay {A B : M} (h : CS A) (u : CS B) (t : Twist A B) : ∃ r, Ray A B r := by
  obtain ⟨hx,hy,hz,rfl|rfl⟩ := t
  · exact twistLeft h u hx hy hz
  · have e : Sim (mul Δ A) (mul A Δ) := ⟨Δ,Or.inl (by decide), mulAssoc Δ A Δ⟩
    obtain ⟨_,r⟩ := twistLeft h (simCS (simRev e) u) hx hy hz
    exact ⟨_,(simRay r e).1⟩

def col (v u w : V) : M := tp ⟨v,u,w⟩
def fixBasis (x z : Int) := col ⟨1,0,0⟩ ⟨x,1,z⟩ ⟨0,0,1⟩
theorem fixS (a b c d t f x z : Int) :
    Sim (S a b c d t f)
      (S (a+b*z-x*(c+d*z)) (b-x*d) (c+d*z) d (t+x+f*z-z*(c+d*z)) (f-z*d)) := by
  refine ⟨fixBasis x z, Or.inl ?_, ?_⟩
  · simp [det,fixBasis,col,tp,dot,cross]
  · ext <;> simp only [S,fixBasis,col,tp,mul,mv,dot] <;> grind only

def canonical (r : Flag) (n : Int) :=
  let b := (r.r-1)*(n-r.r-1)
  S ((1+b*r.r)/r.d) b r.r r.d 0 (n-r.r)

theorem sameStandard {a b t f : Int} {r : Flag} (h : CS (S a b r.r r.d t f))
    (t0 : t = 0) : S a b r.r r.d t f = canonical r (tr (S a b r.r r.d t f)) := by
  have dn := dNonzero h
  obtain ⟨eq,eb⟩ := normS.mp h
  have b' : b = (r.r-1)*(f-1) := by grind only
  have a' : 1+b*r.r = a*r.d := by grind only
  simp only [canonical,tr,S,show 0+r.r+f-r.r=f by omega,← b',a',Int.mul_ediv_cancel a dn,t0]

theorem toStandard {a b c t f : Int} {r : Flag} (h : CS (S a b c r.d t f))
    (hc : r.d ∣ r.r-c) :
    Sim (S a b c r.d t f) (canonical r (tr (S a b c r.d t f))) := by
  obtain ⟨z,hz⟩ := hc
  have e := fixS a b c r.d t f (z*r.r-t-f*z) z
  rw [show c+r.d*z = r.r by omega] at e
  have std := sameStandard (simCS e h) (by grind only)
  rw [← simTrace e] at std
  rw [← std]
  exact e

def e₁ : V := ⟨1,0,0⟩
def e₂ : V := ⟨0,1,0⟩
def e₃ : V := ⟨0,0,1⟩

theorem detCol (v w u : V) : det (col v w u) = -dot (cross v u) w := by
  simp only [det,col,tp,dot,cross]; grind only
@[simp] theorem colOne (v w u : V) : mv (col v w u) e₁ = v := by
  ext <;> simp [mv,col,tp,e₁,dot]
@[simp] theorem colTwo (v w u : V) : mv (col v w u) e₂ = w := by
  ext <;> simp [mv,col,tp,e₂,dot]
@[simp] theorem colThree (v w u : V) : mv (col v w u) e₃ = u := by
  ext <;> simp [mv,col,tp,e₃,dot]
theorem normalCol (v w u t : V) :
    dot (cross v u) (mv (col v w u) t) = dot (cross v u) w * t.y := by
  simp only [mv,col,tp,dot,cross]; grind only

theorem hasBasis {A : M} {r : Flag} (ha : Has A r) :
    ∃ v w, UnitDet (col v w (mv A v)) ∧
      dot (cross v (mv A v)) (mv A (mv A v)) = dot (cross v (mv A v)) w * r.d ∧
      r.d ∣ dot (cross v (mv A v)) (mv A w) - r.r * dot (cross v (mv A v)) w := by
  obtain ⟨_,_,_,v,F,_,⟨w,hw⟩,eq,valEq,res⟩ := ha
  change cross v (mv A v) = sc 1 F at eq
  have id : sc 1 F = F := by ext <;> simp [sc]
  rw [id] at eq
  simp only [value,eq,mag,Int.one_mul] at valEq
  by_cases sign : dot F (mv A (mv A v)) ≥ 0
  · refine ⟨v,w,Or.inr ?_,?_,by rw [eq]; exact res w⟩
    · rw [detCol,eq,hw]
    · rw [eq,hw,Int.one_mul]; omega
  · refine ⟨v,sc (-1) w,Or.inl ?_,?_,by rw [eq]; exact res _⟩
    · rw [detCol,eq,dotSymm,dotScale,dotSymm,hw]; decide
    · rw [eq,dotSymm F (sc _ _),dotScale,dotSymm w F,hw]; omega

theorem canonicalForm {A : M} {r : Flag} (ha : Has A r) : Sim A (canonical r (tr A)) := by
  obtain ⟨v,w,u,ed,cong⟩ := hasBasis ha
  let P := col v w (mv A v)
  let B := mul (inverse P) (mul A P)
  have e : mul A P = mul P B := by unfold B; rw [← mulAssoc,mulInv u,eyeMul]
  have t : Sim A B := ⟨P,u,e⟩
  have col1 : mv B e₁ = e₃ := by
    have a := intertwine e e₁
    rw [show mv P e₁ = v from colOne _ _ _] at a
    have eq : mv P (mv B e₁) = mv P e₃ := a.symm.trans (colThree _ _ _).symm
    have q := congrArg (mv (inverse P)) eq
    rw [← mvMul (inverse P) P,← mvMul (inverse P) P, invMul u,eyeV,eyeV] at q
    exact q
  have val (x : V) : dot (cross v (mv A v)) (mv A (mv P x)) =
      dot (cross v (mv A v)) w * (mv B x).y := by
    rw [intertwine e]
    exact normalCol _ _ _ _
  have col2 := val e₂
  have col3 := val e₃
  rw [show mv P e₂ = w from colTwo _ _ _] at col2
  rw [show mv P e₃ = mv A v from colThree _ _ _,ed] at col3
  rw [col2] at cong
  have sign : dot (cross v (mv A v)) w = 1 ∨ dot (cross v (mv A v)) w = -1 := by
    unfold UnitDet at u; rw [detCol] at u; omega
  have bz : (mv B e₃).y = r.d := by
    exact (Int.eq_of_mul_eq_mul_left (by omega) col3).symm
  have by' : r.d ∣ r.r - (mv B e₂).y := by
    rcases sign with p|p <;> rw [p] at cong
    · apply Int.dvd_neg.mp
      rwa [show -(r.r-(mv B e₂).y) = 1*(mv B e₂).y - r.r*1 by omega]
    · rwa [show r.r-(mv B e₂).y = -1*(mv B e₂).y - r.r*(-1) by omega]
  simp [mv,e₁,e₂,e₃,dot] at col1 bz by'
  have form : B = S B.a.y B.a.z B.b.y r.d B.c.y B.c.z := by
    ext <;> simp [S] <;> grind only
  rw [simTrace t]
  apply simTrans t
  have cs := simCS t ha.1
  rw [form] at cs ⊢
  exact toStandard cs by'

theorem same {A B : M} {f : Flag} (r : Ray A B f) (eq : tr A = tr B) :
    Sim A B := by
  have a := canonicalForm r.1
  rw [eq] at a
  exact simTrans a (simRev (canonicalForm r.2.1))

theorem hasGiven {r : Flag} {a b t f : Int} (hr : 1 ≤ r.r) (hd : r.r ≤ r.d)
    (h : CS (S a b r.r r.d t f)) : Has (S a b r.r r.d t f) r := by
  have e : residue r.r r.d = r := by
    have eq : mag r.d = r.d := by unfold mag; omega
    unfold residue
    rw [eq,Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  have z := atS h; rw [e] at z; exact z

theorem shiftExists {A : M} {r : Flag} (ha : Has A r) (k : Int) :
    ∃ B, Ray A B r ∧ tr B = tr A + r.d*k := by
  let b := (r.r-1)*(tr A-r.r-1)
  let a := (1+b*r.r)/r.d
  have cs : CS (S a b r.r r.d 0 (tr A-r.r)) := simCS (canonicalForm ha) ha.1
  obtain ⟨ab,_⟩ := normS.mp cs
  let B := S (a+k*r.r*(r.r-1)) (b+k*r.d*(r.r-1)) r.r r.d 0 (tr A-r.r+r.d*k)
  have csB : CS B := by
    unfold B
    apply normS.mpr
    constructor
    · grind only
    · unfold b; grind only
  have eq : tr B = tr A + r.d*k := by simp only [tr,B,S]; omega
  refine ⟨B,⟨ha,hasGiven ha.2.1 ha.2.2.1 csB,?_⟩,eq⟩
  exact ⟨k,by omega⟩

theorem center {A : M} {f : Flag} (ha : Has A f) :
    ∃ C, Ray A C f ∧ N C ≤ N A ∧ h C ≤ f.d := by
  by_cases p : h A ≤ f.d
  · exact ⟨A,⟨ha,ha,⟨0,by omega⟩⟩,Int.le_refl _,p⟩
  let a := tr A-2+(f.d-1)/2
  have pos : 0 < f.d := by have := ha.2.1; have := ha.2.2.1; omega
  have lo := Int.emod_nonneg a (by omega : f.d ≠ 0)
  have hi := Int.emod_lt_of_pos a pos
  have id := Int.emod_add_mul_ediv a f.d
  obtain ⟨C,r,e⟩ := shiftExists ha (-(a/f.d))
  rw [Int.mul_neg] at e
  refine ⟨C,r,?_⟩
  unfold h N at *
  unfold a at *
  omega

end Gompf
