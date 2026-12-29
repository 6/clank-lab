import Incidence
namespace Gompf.Gram

variable {n y P Q R : Int}

theorem triple_le {a b c d e f : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ d) (i : b ≤ e) (j : c ≤ f) : a*b*c ≤ d*e*f := by
  exact Int.mul_le_mul (Int.mul_le_mul h i hb (Int.le_trans ha h)) j hc
    (Int.mul_nonneg (Int.le_trans ha h) (Int.le_trans hb i))

theorem tiny_size {M A B C : Int} (hn : 30000 ≤ n)
    (h : (n-5)*M ≤ A) (u : A ≤ (n+7)*B) (v : A ≤ (n+7)*C)
    (b : 0 ≤ B) (c : 0 ≤ C) (cap : 998*A*B*C ≤ 500*n*n*n) : 8*M ≤ n := by
  apply Classical.byContradiction; intro stop
  have n0 : 0 ≤ n := by omega
  have a : n*n ≤ 16*A := by
    have e := Int.mul_le_mul_of_nonneg_left (show n ≤ 8*M by omega)
      (show 0 ≤ n-5 by omega)
    have j := Int.mul_le_mul_of_nonneg_right (show n ≤ 2*(n-5) by omega) n0
    grind only
  have lower (x : Int) (hx : 0 ≤ x) (e : A ≤ (n+7)*x) : n ≤ 32*x := by
    have w := Int.mul_le_mul_of_nonneg_right (show n+7 ≤ 2*n by omega) hx
    apply Int.le_of_mul_le_mul_left _ (show 0 < n by omega)
    grind only
  have t := triple_le (sq_nn n) n0 n0 a (lower _ b u) (lower _ c v)
  have nn := Int.mul_pos (show 0 < n by omega) (show 0 < n by omega)
  have nnn := Int.mul_pos nn (show 0 < n by omega)
  have d := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt nnn)
  grind only

theorem small_discriminant (h : Bounds n y P Q R)
    (e : 2*mag (det (gram n y P Q R)) ≤ n*n*n) :
    y = 0 ∧ 8*biggest P Q R ≤ n ∧ (P = 0 ∨ Q = 0 ∨ R = 0) := by
  have hn := h.high
  have hm := (diag_bounds hn h.sum).1
  have dm := h.det
  have hm' : 8*biggest P Q R ≤ n := by
    have cases₀ (x y z : Int) : biggest x y z = mag x ∨ biggest x y z = mag y ∨
        biggest x y z = mag z := by unfold biggest; omega
    have a := h.cmpT
    have b := h.cmpU
    have c := h.cmpV
    rcases cases₀ (t n P R) (u n y Q R) (v n y Q R) with r|r|r <;>
      rw [r] at hm a b c
    · exact tiny_size hn hm b c (mag_ge _) (mag_ge _) (by grind only)
    · exact tiny_size hn hm a c (mag_ge _) (mag_ge _) (by grind only)
    · exact tiny_size hn hm a b (mag_ge _) (mag_ge _) (by grind only)
  have z : y = 0 := by
    have hy := (y_bound hn h.sum).2.1
    apply Classical.byContradiction; intro ny
    have g := Int.mul_le_mul_of_nonneg_left (show 1 ≤ mag y by unfold mag; omega) (show 0 ≤ n by omega)
    omega
  refine ⟨z,hm',?_⟩
  subst y
  apply Classical.byContradiction; intro none
  have est (a b i : Int) (ai : a ≠ 0) (bi : 8*mag b ≤ n) (ii : 1 ≤ i ∧ i ≤ 3) :
      85*n ≤ 100*mag ((n-i)*a-b) := by
    have k := Int.mul_le_mul_of_nonneg_left (show 1 ≤ mag a by unfold mag; omega)
      (show 0 ≤ n-i by omega)
    rw [←mag_convert _ _ (by omega)] at k
    unfold mag at *; omega
  have a : 85*n ≤ 100*mag (t n P R) := est _ _ 1 (by omega) (by unfold biggest at hm'; omega) (by decide)
  have b : 85*n ≤ 100*mag (u n 0 Q R) := by
    simpa [u] using est Q R 2 (by omega) (by unfold biggest at hm'; omega) (by decide)
  have c : 85*n ≤ 100*mag (v n 0 Q R) := by
    simpa [v] using est R Q 3 (by omega) (by unfold biggest at hm'; omega) (by decide)
  have t := triple_le (by omega) (by omega) (by omega) a b c
  have np : 0 < n := by omega
  have d := Int.mul_pos (Int.mul_pos np np) np
  grind only


def comp (n : Int) : M := ⟨⟨0,1-n,1⟩,⟨1,n,0⟩,⟨0,1,0⟩⟩

theorem comp_cs (n : Int) : CS (comp n) := by
  simp only [CS,comp,det,minusId,cross,dot]; constructor <;> grind only

@[simp] theorem comp_tr (n : Int) : tr (comp n) = n := by simp [comp,tr]

theorem comp_value (n : Int) : value (tp (comp n)) e₃ = 1 := by
  unfold value
  rw [show dot (cross e₃ (mv (tp (comp n)) e₃))
      (mv (tp (comp n)) (mv (tp (comp n)) e₃)) = -1 by
      simp only [e₃,comp,tp,mv,dot,cross]; grind only]
  decide

theorem comp_start (n : Int) : value (comp n) e₁ = 1 := by
  simp [value,comp,e₁,dot,cross,mv,mag]; decide

theorem comp_small {w : V} (hn : 30000 ≤ n) (h : Balanced (comp n) e₃ w)
    (small : 2*value (comp n) w < n) :
    w.z = 0 ∧ (w.y = 0 ∨ w.x = 0 ∨ w.x + w.y = 0) := by
  have e := gram_value e₃ w (comp_cs n) (by simpa)
  rw [comp_tr,comp_value] at e
  unfold Balanced at h
  rw [comp_tr] at h
  have g := small_discriminant h (by
    rw [e]
    have u := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt small) (sq_nn (n-1))
    have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ n by omega) (show 0 ≤ n by omega)
    grind only)
  have y : dot e₃ w = w.z := by simp [e₃,dot]
  have a : dot e₃ (mv (comp n) w) = w.y := by simp [comp,mv,e₃,dot]
  have b : dot e₃ (mv (q (comp n)) w) = w.x+(n-1)*w.z := by
    simp only [comp,mv,e₃,dot,q,adj,cross,tp]; grind only
  have c := h.sum
  rw [y,a,b] at g c
  rw [g.1] at c
  have z := g.2.2
  rw [g.1] at z
  simp only [Int.mul_zero] at c z
  exact ⟨g.1,by omega⟩

def ev (p : M) (w : V) := col w (mv p w) (mv (q p) w)

theorem mvExt {A B : M} (e : ∀ w, mv A w = mv B w) : A = B := by
  have a := e e₁
  have b := e e₂
  have c := e e₃
  simp [mv,dot,e₁,e₂,e₃,V.mk.injEq] at a b c
  ext <;> grind only

variable {p : M}

theorem eval_dot (p : M) (w a L : V) :
    dot L (mv (ev p w) a) = a.x*dot L w+a.y*dot L (mv p w)+a.z*dot L (mv (q p) w) := by
  simp only [mv,ev,col,tp,dot]; grind only

theorem eval_mul (h : CS p) (w : V) :
    mul p (ev p w) = mul (ev p w) (comp (tr p)) := by
  apply mvExt; intro a
  rw [mvMul,mvMul]
  apply dotExt; intro L
  rw [dotSymm _ L,dotSymm _ L,←dotFlip,eval_dot,eval_dot,dotFlip,dotFlip,dotFlip,
    ←mvMul p (q p),pq h,eyeV,pp L w h]
  have b := sum L w p
  rw [show dot L (mv (r p) w) = (tr p-1)*dot L w-dot L (mv p w)-dot L (mv (q p) w) by omega]
  have eq : mv (comp (tr p)) a = ⟨(1-tr p)*a.y+a.z,a.x+tr p*a.y,a.y⟩ := by
    ext <;> simp [comp,mv,dot]
  rw [eq]
  unfold t; grind only

theorem cyclic (h : CS p) {A B : M} (a : mul p A = mul A (comp n)) (b : mul p B = mul B (comp n))
    (e : mv A e₁ = mv B e₁) : A = B := by
  have s : mv (comp n) e₁ = e₂ := by simp [comp,mv,e₁,e₂,dot]
  have j : mv (comp n) e₃ = e₁ := by simp [comp,mv,e₃,e₁,dot]
  have f : mv A e₂ = mv B e₂ := by
    rw [←s,←intertwine a,←intertwine b,e]
  have g : mv A e₃ = mv B e₃ := by
    have col3 (D : M) (d : mul p D = mul D (comp n)) :
        mv D e₃ = mv (q p) (mv D e₁) := by
      rw [←j,←intertwine d,←mvMul,qp (by assumption),eyeV]
    rw [col3 _ a,col3 _ b,e]
  simp [mv,dot,e₁,e₂,e₃,V.mk.injEq] at e f g
  ext <;> grind only


def rep (p A : M) : M := col (mv (ev p e₁) (mv A e₁))
  (mv (ev p e₂) (mv A e₁)) (mv (ev p e₃) (mv A e₁))

theorem rep_mv (p A : M) (w : V) :
    mv (rep p A) w = mv (ev p w) (mv A e₁) := by
  ext <;> simp only [rep,ev,mv,dot,e₁,e₂,e₃,col,tp] <;> grind only

theorem rep_comm (h : CS p) (A : M) : mul p (rep p A) = mul (rep p A) p := by
  apply mvExt; intro w
  rw [mvMul,mvMul,rep_mv,rep_mv,←mvMul]
  have e : mul p (ev p w) = ev p (mv p w) := by
    apply cyclic h _ (eval_mul h _)
    · rw [mvMul]; simp [ev]
    · rw [mulAssoc p (ev p w),eval_mul h]
  rw [e]

theorem rep_ev (h : CS p) {A : M} (a : Commutes (comp (tr p)) A) (w : V) :
    mul (rep p A) (ev p w) = mul (ev p w) A := by
  apply cyclic h
  · rw [←mulAssoc,rep_comm h,mulAssoc,eval_mul h,mulAssoc]
  · rw [←mulAssoc,eval_mul h,mulAssoc,a.2,mulAssoc]
  · rw [mvMul,mvMul,rep_mv]; simp [ev]

theorem represent (h : CS p) {A : M} (a : Commutes (comp (tr p)) A) :
    Commutes p (rep p A) := by
  refine ⟨?_,rep_comm h _⟩
  have e : mul (rep p A) (rep p (inverse A)) = eye := by
    apply mvExt; intro w
    rw [mvMul,rep_mv p (inverse A),←mvMul,rep_ev h a,mvMul,←mvMul A,
      mulInv a.1,eyeV,eyeV]; simp [ev]
  apply divOne
  exact ⟨_,by rw [←detMul,e]; decide⟩

theorem norm_small (h : CS p) (hn : 30000 ≤ tr p) : SmallNorm p := by
  intro a b size
  let C := comp (tr p)
  let x := mv (lin a b C) e₁
  have ch := comp_cs (tr p)
  have e : 2*value C x < tr p := by
    have c : mul C (lin a b C) = mul (lin a b C) C := linComm rfl a b
    unfold x
    rw [valueMap e₁ c,linDet,trq ch,ch.1,comp_tr,comp_start,Int.mul_one]
    rwa [linDet,trq h,h.1] at size
  obtain ⟨A,hA,bal⟩ := exists_balanced e₃ x ch (by simpa)
  have s := comp_small hn bal (by rw [valMul hA.1 hA.2]; exact e)
  let w := mv A x
  have f : mul (rep p A) (lin a b p) = lin w.x (-w.y) p := by
    have i (z : V) : mv (lin a b p) z = mv (ev p z) x := by
      ext <;> simp [ev,x,C,comp,lin,sub,scale,eye,mv,sc,dot,e₁,col,tp] <;> grind only
    apply mvExt; intro z
    rw [mvMul,i,←mvMul,rep_ev h hA,mvMul]
    change mv (ev p z) w = _
    have j : w.z = 0 := s.1
    ext <;> simp only [ev,mv,dot,col,tp,j,lin,sub,scale,eye,sc] <;> grind only
  have b₀ : ∃ t U, Commutes p U ∧ lin w.x (-w.y) p = scale t U := by
    change w.z = 0 ∧ (w.y = 0 ∨ w.x = 0 ∨ w.x+w.y = 0) at s
    rcases s.2 with b|b|b
    · exact ⟨w.x,eye,⟨.inl (by decide),by simp⟩,by ext <;> simp [lin,sub,scale,sc,b]⟩
    · exact ⟨w.y,p,self h,by ext <;> simp [lin,sub,scale,sc,b] <;> grind only⟩
    · have j : w.y = -w.x := by omega
      exact ⟨w.x,diff p,dp h,by ext <;> simp [lin,sub,scale,sc,j,diff,minusId,eye] <;> grind only⟩
  obtain ⟨t,U,hU,k⟩ := b₀
  have hu := represent h hA
  refine ⟨t,_,compose (inv_comm hu) hU,?_⟩
  rw [←mulScale,←k,←f,←mulAssoc,invMul hu.1,eyeMul]

#print axioms norm_small

theorem positive_pair {f s : Flag} {g : Int} (h : Has p f)
    (hn : 30000 < tr p) (dual : Dual p) (cap : f.d ≤ Gompf.h p)
    (no : ¬Mark f) (small : Small p s g) : g = 1 ∧ s = f :=
  pair_high (norm_small h.1 (by omega)) h hn dual cap no small

#print axioms positive_pair
end Gompf.Gram
