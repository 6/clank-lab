import Reduction

namespace Gompf

def eye : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩
def sc (k : Int) (v : V) : V := ⟨k*v.x,k*v.y,k*v.z⟩
def scale (k : Int) (A : M) : M := ⟨sc k A.a,sc k A.b,sc k A.c⟩
def adj (A : M) : M := tp ⟨cross A.b A.c,cross A.c A.a,cross A.a A.b⟩
def inverse (A : M) := scale (det A) (adj A)
def UnitDet (A : M) := det A = 1 ∨ det A = -1

@[ext] theorem V.ext {v w : V} (hx : v.x = w.x) (hy : v.y = w.y) (hz : v.z = w.z) :
    v = w := by cases v; cases w; simp_all
@[ext] theorem M.ext {A B : M} (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) :
    A = B := by cases A; cases B; simp_all

theorem mulAssoc (A B C : M) : mul (mul A B) C = mul A (mul B C) := by
  ext <;> simp only [mul, tp, mv, dot] <;> grind only
theorem mvMul (A B : M) (v : V) : mv (mul A B) v = mv A (mv B v) := by
  ext <;> simp only [mul, tp, mv, dot] <;> grind only
@[simp] theorem mulEye (A : M) : mul A eye = A := by
  ext <;> simp [mul,tp,mv,dot,eye]
@[simp] theorem eyeMul (A : M) : mul eye A = A := by
  ext <;> simp [mul,tp,mv,dot,eye]
@[simp] theorem eyeV (v : V) : mv eye v = v := by
  ext <;> simp [mv,dot,eye]
theorem trMul (A B : M) : tr (mul A B) = tr (mul B A) := by
  simp only [tr,mul,tp,mv,dot]; grind only

set_option maxHeartbeats 2000000 in
theorem detMul (A B : M) : det (mul A B) = det A * det B := by
  simp only [det,mul,tp,mv,dot,cross]; grind only
theorem mulAdj (A : M) : mul A (adj A) = scale (det A) eye := by
  ext <;> simp only [mul,adj,scale,sc,eye,tp,mv,dot,det,cross] <;> grind only
theorem adjMul (A : M) : mul (adj A) A = scale (det A) eye := by
  ext <;> simp only [mul,adj,scale,sc,eye,tp,mv,dot,det,cross] <;> grind only
theorem mulScale (A B : M) (k : Int) : mul A (scale k B) = scale k (mul A B) := by
  ext <;> simp only [mul,scale,sc,tp,mv,dot] <;> grind only
theorem scaleMul (A B : M) (k : Int) : mul (scale k A) B = scale k (mul A B) := by
  ext <;> simp only [mul,scale,sc,tp,mv,dot] <;> grind only
theorem twoSigns {A : M} (h : UnitDet A) (B : M) :
    scale (det A) (scale (det A) B) = B := by
  rcases h with h|h <;> rw [h] <;> ext <;> simp [scale,sc]
theorem mulInv {A : M} (u : UnitDet A) : mul A (inverse A) = eye := by
  rw [inverse,mulScale,mulAdj,twoSigns u]
theorem invMul {A : M} (u : UnitDet A) : mul (inverse A) A = eye := by
  rw [inverse,scaleMul,adjMul,twoSigns u]
theorem detInv {A : M} (u : UnitDet A) : det (inverse A) = det A := by
  have e := congrArg det (mulInv u)
  rw [detMul,show det eye = 1 by decide] at e
  rcases u with p|p <;> rw [p] at e ⊢ <;> omega
theorem unitInv {A : M} (u : UnitDet A) : UnitDet (inverse A) := by
  unfold UnitDet; rw [detInv u]; exact u

theorem simRefl (A : M) : Sim A A :=
  ⟨eye, Or.inl (by decide), by simp⟩

theorem simRev {A B : M} (e : Sim A B) : Sim B A := by
  obtain ⟨P,h,a⟩ := e
  refine ⟨inverse P, unitInv h, ?_⟩
  have b := congrArg (fun D => mul (inverse P) (mul D (inverse P))) a
  change mul _ (mul (mul A P) _) = mul _ (mul (mul P B) _) at b
  rw [mulAssoc, mulInv h, mulEye, ← mulAssoc, ← mulAssoc, invMul h, eyeMul] at b
  exact b.symm

theorem simTrans {A B C : M} (e : Sim A B) (f : Sim B C) : Sim A C := by
  obtain ⟨P,h,a⟩ := e
  obtain ⟨Q,k,b⟩ := f
  refine ⟨mul P Q, ?_, ?_⟩
  · rw [detMul]
    rcases h with h|h <;> rcases k with k|k <;> rw [h,k] <;> decide
  · rw [← mulAssoc, a, mulAssoc, b, mulAssoc]

theorem simTrace {A B : M} (e : Sim A B) : tr A = tr B := by
  obtain ⟨P,u,a⟩ := e
  calc
    _ = tr (mul (mul A P) (inverse P)) := by rw [mulAssoc, mulInv u, mulEye]
    _ = _ := by rw [a,trMul,← mulAssoc,invMul u,eyeMul]

theorem simDet {A B : M} (e : Sim A B) : det A = det B := by
  obtain ⟨P,u,a⟩ := e
  have eq := congrArg det a
  rw [detMul,detMul,Int.mul_comm (det P)] at eq
  exact Int.eq_of_mul_eq_mul_right (by omega) eq

theorem minusEq {A B P : M} (e : mul A P = mul P B) :
    mul (minusId A) P = mul P (minusId B) := by
  ext <;> simp only [mul,tp,mv,dot,minusId] at * <;> grind only

theorem simCS {A B : M} (e : Sim A B) (a : CS A) : CS B := by
  have e' : Sim (minusId A) (minusId B) := by
    obtain ⟨P,u,p⟩ := e
    exact ⟨P,u,minusEq p⟩
  exact ⟨(simDet e).symm.trans a.1,(simDet e').symm.trans a.2⟩

theorem dotFlip (A : M) (v w : V) : dot (mv (tp A) v) w = dot v (mv A w) := by
  simp only [dot,mv,tp]; grind only
theorem dotSymm (v w : V) : dot v w = dot w v := by
  simp only [dot]; grind only
theorem dotScale (k : Int) (v w : V) : dot (sc k v) w = k * dot v w := by
  simp only [dot,sc]; grind only
theorem crossDot (Q : M) (u v w : V) :
    dot (cross (mv Q u) (mv Q v)) (mv Q w) = det Q * dot (cross u v) w := by
  simp only [det,dot,cross,mv]; grind only
theorem intertwine {A B P : M} (e : mul A P = mul P B) (v : V) :
    mv A (mv P v) = mv P (mv B v) := by rw [← mvMul,e,mvMul]
theorem valMul {A B P : M} (u : UnitDet P) (e : mul A P = mul P B) (v : V) :
    value A (mv P v) = value B v := by
  unfold value
  rw [intertwine e,intertwine e,crossDot]
  rcases u with u|u <;> rw [u] <;> unfold mag <;> omega

theorem dotExt {u v : V} (h : ∀ w, dot u w = dot v w) : u = v := by
  ext
  · simpa [dot] using h ⟨1,0,0⟩
  · simpa [dot] using h ⟨0,1,0⟩
  · simpa [dot] using h ⟨0,0,1⟩

theorem primitiveMul {P : M} (u : UnitDet P) {v : V} (a : primitive v) :
    primitive (mv P v) := by
  obtain ⟨w,b⟩ := a
  refine ⟨mv (tp (inverse P)) w, ?_⟩
  rw [dotSymm,dotFlip,← mvMul,invMul u,eyeV,dotSymm,b]

def IndexAt (A : M) (f : Flag) (g : Int) (v : V) :=
  1 ≤ f.r ∧ f.r ≤ f.d ∧ ∃ F : V,
    primitive v ∧ primitive F ∧
    cross v (mv A v) = ⟨g*F.x,g*F.y,g*F.z⟩ ∧ value A v = g*g*f.d ∧
    ∀ w, f.d ∣ dot F (mv A w) - f.r * dot F w

theorem indexAt_iff {A : M} {f : Flag} {g : Int} : Index A f g ↔ ∃ v, IndexAt A f g v := by
  constructor
  · rintro ⟨hr,hd,v,h⟩
    exact ⟨v,hr,hd,h⟩
  · rintro ⟨v,hr,hd,h⟩
    exact ⟨hr,hd,v,h⟩

theorem indexAtMul {A B P : M} (u : UnitDet P) (e : mul A P = mul P B)
    {f : Flag} {g : Int} {v : V} (a : IndexAt B f g v) : IndexAt A f g (mv P v) := by
  obtain ⟨hr,hd,F,prim,pF,crossEq,valEq,res⟩ := a
  let L := sc (det P) (mv (tp (inverse P)) F)
  have d (w : V) : dot L (mv P w) = det P * dot F w := by
    unfold L
    rw [dotScale,dotFlip,← mvMul,invMul u,eyeV]
  have onto (w : V) : ∃ t, w = mv P t :=
    ⟨mv (inverse P) w,by rw [← mvMul,mulInv u,eyeV]⟩
  refine ⟨hr,hd,L,primitiveMul u prim,?_,?_,(valMul u e v).trans valEq,?_⟩
  · obtain ⟨w,hw⟩ := pF
    refine ⟨sc (det P) (mv P w),?_⟩
    rw [dotSymm,dotScale,dotSymm,d,hw]
    rcases u with h|h <;> rw [h] <;> decide
  · change cross (mv P v) (mv A (mv P v)) = sc g L
    change cross v (mv B v) = sc g F at crossEq
    apply dotExt
    intro w
    obtain ⟨t,rfl⟩ := onto w
    rw [intertwine e,crossDot,crossEq,dotScale,dotScale,d]
    grind only
  · intro w
    obtain ⟨t,rfl⟩ := onto w
    rw [intertwine e,d,d]
    have eq : det P * dot F (mv B t) - f.r * (det P * dot F t) =
        det P * (dot F (mv B t) - f.r * dot F t) := by grind only
    rw [eq]
    exact Int.dvd_mul_of_dvd_right (res t)

theorem indexMul {A B P : M} (u : UnitDet P) (e : mul A P = mul P B)
    {f : Flag} {g : Int} (a : Index B f g) : Index A f g := by
  obtain ⟨v,h⟩ := indexAt_iff.mp a
  exact indexAt_iff.mpr ⟨_,indexAtMul u e h⟩

theorem simIndex {A B : M} (e : Sim A B) {f : Flag} {g : Int} (a : Index A f g) :
    Index B f g := by
  obtain ⟨P,u,w⟩ := simRev e
  exact indexMul u w a

theorem simHas {A B : M} (e : Sim A B) {f : Flag} (a : Has A f) : Has B f :=
  ⟨simCS e a.1,simIndex e a.2⟩

theorem simRay {A B C : M} {f : Flag} (r : Ray A B f) (e : Sim B C) :
    Ray A C f ∧ N B = N C := by
  exact ⟨⟨r.1,simHas e r.2.1,by rw [← simTrace e]; exact r.2.2⟩,
         by unfold N; rw [simTrace e]⟩
end Gompf
