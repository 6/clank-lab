import G4Defs

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

noncomputable section
namespace Stump
open MvPolynomial

/-- Integer coordinates in the basis 1,z. All finite certificates use these coordinates. -/
private abbrev Q := ℤ × ℤ
private def qzero : Q := (0,0)
private def qone : Q := (1,0)
private def qa (p q : Q) : Q := (p.1 + q.1, p.2 + q.2)
private def qn (p : Q) : Q := (-p.1,-p.2)
private def qm (p q : Q) : Q :=
  (p.1*q.1-p.2*q.2, p.1*q.2+p.2*q.1-p.2*q.2)
private def qv (z : ℂ) (q : Q) : ℂ := q.1 + q.2*z
@[simp] private lemma qv_zero (z : ℂ) : qv z qzero = 0 := by simp [qv,qzero]
@[simp] private lemma qv_one (z : ℂ) : qv z qone = 1 := by simp [qv,qone]
@[simp] private lemma qv_add (z : ℂ) (p q : Q) : qv z (qa p q) = qv z p + qv z q := by
  simp [qa,qv]; ring
@[simp] private lemma qv_neg (z : ℂ) (p : Q) : qv z (qn p) = -qv z p := by
  simp [qn,qv]; ring
private lemma qv_mul (z : ℂ) (hz : Root z) (p q : Q) :
    qv z (qm p q) = qv z p * qv z q := by
  simp [qv,qm,Int.cast_sub,Int.cast_mul,Int.cast_add]
  unfold Root at hz
  linear_combination -(p.2 : ℂ) * (q.2 : ℂ) * hz

private structure E where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ
  deriving DecidableEq

private def ez : E := ⟨0,0,0,0⟩
private def ea (a b : E) : E := ⟨a.x0+b.x0,a.x1+b.x1,a.y0+b.y0,a.y1+b.y1⟩
private def deg (e : E) : ℕ × ℕ := (e.x0+e.x1,e.y0+e.y1)
private def ex (e : E) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 e.x0 + Finsupp.single 1 e.x1 +
  Finsupp.single 2 e.y0 + Finsupp.single 3 e.y1

private lemma ex_inj : Function.Injective ex := by
  intro a b h
  cases a; cases b
  have h0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
  have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
  have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) h
  simp [ex,Finsupp.single_apply] at h0 h1 h2 h3
  simp [h0,h1,h2,h3]
private lemma ex_surj : Function.Surjective ex := by
  intro d
  refine ⟨⟨d 0,d 1,d 2,d 3⟩, ?_⟩
  ext i
  fin_cases i <;> simp [ex,Finsupp.single_apply]
private lemma ex_add (a b : E) : ex (ea a b) = ex a + ex b := by
  ext i
  fin_cases i <;> simp [ea,ex,Finsupp.single_apply]
private def mono (e : E) : P := monomial (ex e) 1
private lemma mono_mul (a b : E) : mono (ea a b) = mono a * mono b := by
  simp [mono,ex_add,monomial_mul_monomial]
private lemma mono_pow (e : E) :
    mono e = X 0 ^ e.x0 * X 1 ^ e.x1 * X 2 ^ e.y0 * X 3 ^ e.y1 := by
  simp [mono,ex,X_pow_eq_monomial,monomial_mul_monomial]

private abbrev LP := List (E × Q)
private def pval (z : ℂ) : LP → P
  | [] => 0
  | (e,q)::p => monomial (ex e) (qv z q) + pval z p

private def pmul1 (e : E) (q : Q) (p : LP) : LP :=
  p.map fun (d,r) => (ea e d, qm q r)
private def pmul (p q : LP) : LP := p.flatMap fun (e,c) => pmul1 e c q
private def ppow (p : LP) : ℕ → LP
  | 0 => [(ez,qone)]
  | n+1 => pmul (ppow p n) p

@[simp] private lemma pval_append (z : ℂ) (p q : LP) :
    pval z (p++q) = pval z p + pval z q := by
  induction p with
  | nil => simp [pval]
  | cons t p ih => rcases t with ⟨e,c⟩; simp [pval,ih,add_assoc]
private lemma pval_mul1 (z : ℂ) (hz : Root z) (e : E) (c : Q) (p : LP) :
    pval z (pmul1 e c p) = monomial (ex e) (qv z c) * pval z p := by
  induction p with
  | nil => simp [pmul1,pval]
  | cons t p ih =>
    rcases t with ⟨d,r⟩
    change pval z ((ea e d,qm c r)::pmul1 e c p) = _
    rw [pval,pval,ih,qv_mul z hz,ex_add,mul_add,monomial_mul_monomial]
private lemma pval_mul (z : ℂ) (hz : Root z) (p q : LP) :
    pval z (pmul p q) = pval z p * pval z q := by
  induction p with
  | nil => simp [pmul,pval]
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    change pval z (pmul1 e c q ++ pmul p q) = _
    rw [pval_append,pval_mul1 z hz,ih,pval,add_mul]
private lemma pval_pow (z : ℂ) (hz : Root z) (p : LP) (n : ℕ) :
    pval z (ppow p n) = pval z p ^ n := by
  induction n with
  | zero => simp [ppow,pval,ez,ex]
  | succ n ih => simp [ppow,pval_mul z hz,ih,pow_succ]

private def sx0 : LP := [(⟨1,0,0,0⟩,(-1,-1)),(⟨0,1,0,0⟩,(1,1))]
private def sx1 : LP := [(⟨0,1,0,0⟩,qone)]
private def sy0 : LP := [(⟨0,0,1,0⟩,(0,1))]
private def sy1 : LP := [(⟨0,0,1,0⟩,qone),(⟨0,0,0,1⟩,qone)]
private def tx0 : LP := [(⟨1,0,0,0⟩,qone)]
private def tx1 : LP := [(⟨1,0,0,0⟩,qone),(⟨0,1,0,0⟩,(-1,-1))]
private def ty0 : LP := [(⟨0,0,1,0⟩,qone),(⟨0,0,0,1⟩,(0,-1))]
private def ty1 : LP := [(⟨0,0,0,1⟩,(0,1))]
private def expand (u v w t : LP) (e : E) : LP :=
  pmul (pmul (pmul (ppow u e.x0) (ppow v e.x1)) (ppow w e.y0)) (ppow t e.y1)
private def sm (e : E) : LP := expand sx0 sx1 sy0 sy1 e
private def tm (e : E) : LP := expand tx0 tx1 ty0 ty1 e

private lemma mon_C (d : Fin 4 →₀ ℕ) (r : ℂ) :
    monomial d r = C r * monomial d 1 := by rw [C_mul_monomial,mul_one]

private lemma sm_eval (z : ℂ) (hz : Root z) (e : E) :
    pval z (sm e) = sAct z (mono e) := by
  have hz' : z^2 = -1-z := by unfold Root at hz; linear_combination hz
  have h0 : pval z sx0 = C (z^2) * (X 0 - X 1) := by
    simp [sx0,pval,qv,ex,hz',X]
    rw [mon_C _ z,mon_C _ z]
    ring
  have h1 : pval z sx1 = X 1 := by simp [sx1,pval,qv,qone,ex,X]
  have h2 : pval z sy0 = C z * X 2 := by simp [sy0,pval,qv,ex,X,C_mul_monomial]
  have h3 : pval z sy1 = X 2 + X 3 := by simp [sy1,pval,qv,qone,ex,X]
  rw [mono_pow, map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow]
  simp only [sm,expand,pval_mul z hz,pval_pow z hz,sAct,aeval_X,h0,h1,h2,h3]
  rfl

private lemma tm_eval (z : ℂ) (hz : Root z) (e : E) :
    pval z (tm e) = tAct z (mono e) := by
  have hz' : z^2 = -1-z := by unfold Root at hz; linear_combination hz
  have h0 : pval z tx0 = X 0 := by simp [tx0,pval,qv,qone,ex,X]
  have h1 : pval z tx1 = X 0 + C (z^2) * X 1 := by
    simp [tx1,pval,qv,qone,ex,hz',X]
    rw [mon_C _ z]
    ring
  have h2 : pval z ty0 = X 2 - C z * X 3 := by
    simp [ty0,pval,qv,qone,ex,X,C_mul_monomial,sub_eq_add_neg]
  have h3 : pval z ty1 = C z * X 3 := by simp [ty1,pval,qv,ex,X,C_mul_monomial]
  rw [mono_pow, map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow]
  simp only [tm,expand,pval_mul z hz,pval_pow z hz,tAct,aeval_X,h0,h1,h2,h3]
  rfl

/-- A finite list of weighted coefficient functionals. -/
private def form (z : ℂ) : LP → P →ₗ[ℂ] ℂ
  | [] => 0
  | (e,q)::p => qv z q • lcoeff ℂ (ex e) + form z p

private def lookup (p : LP) (e : E) : Q :=
  match p with
  | [] => qzero
  | (d,c)::p => if d=e then qa c (lookup p e) else lookup p e
private def dot (p q : LP) : Q :=
  match q with
  | [] => qzero
  | (e,c)::q => qa (qm (lookup p e) c) (dot p q)

private lemma form_mono (z : ℂ) (p : LP) (e : E) :
    form z p (mono e) = qv z (lookup p e) := by
  induction p with
  | nil => simp [form,lookup]
  | cons t p ih =>
    rcases t with ⟨d,c⟩
    by_cases h : d=e
    · subst d; simp [form,lookup,mono] at ih ⊢; exact ih
    · have h' : ex e ≠ ex d := fun he => h (ex_inj he.symm)
      simp [form,lookup,mono,h,h'] at ih ⊢; exact ih

private lemma form_pval (z : ℂ) (hz : Root z) (p q : LP) :
    form z p (pval z q) = qv z (dot p q) := by
  induction q with
  | nil => simp [pval,dot]
  | cons t q ih =>
    rcases t with ⟨e,c⟩
    have he : monomial (ex e) (qv z c) = qv z c • mono e := by simp [mono,smul_monomial]
    rw [pval,map_add,he,map_smul,ih,dot,qv_add,qv_mul z hz,form_mono]
    simp [mul_comm]

private def sameDeg (p : LP) (d : ℕ × ℕ) : Prop :=
  ∀ t ∈ p, deg t.1 = d
private instance (p : LP) (d : ℕ × ℕ) : Decidable (sameDeg p d) :=
  inferInstanceAs (Decidable (∀ t ∈ p, deg t.1 = d))

private lemma lookup_zero (p : LP) (e : E) (d : ℕ × ℕ) (hp : sameDeg p d)
    (he : deg e ≠ d) : lookup p e = qzero := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨f,c⟩
    have hf : deg f = d := hp (f,c) (by simp)
    have hfe : f ≠ e := by intro h; subst f; contradiction
    simp [lookup,hfe,ih (fun t ht => hp t (by simp [ht]))]

private lemma dot_zero (p q : LP) (d f : ℕ × ℕ) (hp : sameDeg p d)
    (hq : sameDeg q f) (h : f ≠ d) : dot p q = qzero := by
  induction q with
  | nil => rfl
  | cons t q ih =>
    rcases t with ⟨e,c⟩
    have he : deg e ≠ d := by rw [hq (e,c) (by simp)]; exact h
    simp [dot,lookup_zero p e d hp he,ih (fun t ht => hq t (by simp [ht])),qa,qm,qzero]

private lemma deg_ea (a b : E) : deg (ea a b) = deg a + deg b := by
  simp [ea,deg,add_assoc,add_left_comm,add_comm]
private lemma sameDeg_mul (p q : LP) (d f : ℕ × ℕ)
    (hp : sameDeg p d) (hq : sameDeg q f) : sameDeg (pmul p q) (d+f) := by
  intro t ht
  simp only [pmul,List.mem_flatMap,pmul1,List.mem_map] at ht
  obtain ⟨⟨a,c⟩,ha,⟨b,r⟩,hb,rfl⟩ := ht
  exact (deg_ea a b).trans (by rw [hp _ ha,hq _ hb])
private lemma sameDeg_pow (p : LP) (d : ℕ × ℕ) (hp : sameDeg p d) (n : ℕ) :
    sameDeg (ppow p n) (n • d) := by
  induction n with
  | zero => simp [ppow,sameDeg,deg,ez]
  | succ n ih => rw [ppow,succ_nsmul]; exact sameDeg_mul _ _ _ _ ih hp
private lemma sameDeg_sm (e : E) : sameDeg (sm e) (deg e) := by
  unfold sm expand
  have h := sameDeg_mul _ _ _ _
    (sameDeg_mul _ _ _ _
      (sameDeg_mul _ _ _ _ (sameDeg_pow sx0 (1,0) (by decide) e.x0)
        (sameDeg_pow sx1 (1,0) (by decide) e.x1))
      (sameDeg_pow sy0 (0,1) (by decide) e.y0))
    (sameDeg_pow sy1 (0,1) (by decide) e.y1)
  simpa [deg,Prod.smul_mk] using h
private lemma sameDeg_tm (e : E) : sameDeg (tm e) (deg e) := by
  unfold tm expand
  have h := sameDeg_mul _ _ _ _
    (sameDeg_mul _ _ _ _
      (sameDeg_mul _ _ _ _ (sameDeg_pow tx0 (1,0) (by decide) e.x0)
        (sameDeg_pow tx1 (1,0) (by decide) e.x1))
      (sameDeg_pow ty0 (0,1) (by decide) e.y0))
    (sameDeg_pow ty1 (0,1) (by decide) e.y1)
  simpa [deg,Prod.smul_mk] using h

private def exps (a b : ℕ) : List E :=
  (List.range (a+1)).flatMap fun i => (List.range (b+1)).map fun j => ⟨a-i,i,b-j,j⟩
private lemma mem_exps (e : E) (a b : ℕ) (h : deg e = (a,b)) : e ∈ exps a b := by
  rcases e with ⟨x,i,y,j⟩
  simp [deg] at h
  simp only [exps,List.mem_flatMap,List.mem_range,List.mem_map]
  refine ⟨i,by omega,j,by omega,?_⟩
  congr <;> omega


private structure Cert where
  m : E
  k : ℤ
  ws : LP
  wt : LP

private def residual (a b : ℕ) (m : E) : ℕ × ℕ :=
  (a-(deg m).1,b-(deg m).2)
private def certEq (f : LP) (c : Cert) (e : E) : Prop :=
  qm (c.k,0) (lookup f (ea c.m e)) =
    qa (qa (dot c.ws (sm e)) (qn (lookup c.ws e)))
      (qa (qa (dot c.wt (tm e)) (qn (lookup c.wt e)))
        (if e=ez then qm (c.k,0) (lookup f c.m) else qzero))
private instance (f : LP) (c : Cert) (e : E) : Decidable (certEq f c e) :=
  inferInstanceAs (Decidable (_ = (_ : Q)))

private def valid (a b : ℕ) (f : LP) (c : Cert) : Prop :=
  c.k ≠ 0 ∧ sameDeg c.ws (residual a b c.m) ∧ sameDeg c.wt (residual a b c.m) ∧
  ∀ e ∈ exps (residual a b c.m).1 (residual a b c.m).2, certEq f c e
private instance (a b : ℕ) (f : LP) (c : Cert) : Decidable (valid a b f c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ ∀ e ∈ _, certEq f c e))

private lemma certEq_all (a b : ℕ) (f : LP) (c : Cert) (hf : sameDeg f (a,b))
    (hc : valid a b f c) (hmx : (deg c.m).1 ≤ a) (hmy : (deg c.m).2 ≤ b) :
    ∀ e : E, certEq f c e := by
  intro e
  by_cases he : deg e = residual a b c.m
  · exact hc.2.2.2 e (mem_exps _ _ _ he)
  · have he' : deg (ea c.m e) ≠ (a,b) := by
      rw [deg_ea]
      intro hh
      apply he
      apply Prod.ext
      · have h := congrArg Prod.fst hh
        simp [residual] at h ⊢
        omega
      · have h := congrArg Prod.snd hh
        simp [residual] at h ⊢
        omega
    unfold certEq
    rw [lookup_zero f _ _ hf he',dot_zero _ _ _ _ hc.2.1 (sameDeg_sm e) he,
      lookup_zero _ _ _ hc.2.1 he,dot_zero _ _ _ _ hc.2.2.1 (sameDeg_tm e) he,
      lookup_zero _ _ _ hc.2.2.1 he]
    by_cases hz : e=ez
    · subst e
      have h : deg c.m ≠ (a,b) := by
        intro h
        apply he
        unfold residual
        rw [h]
        simp [ez,deg]
      rw [lookup_zero f _ _ hf h]
      simp [qa,qn,qm,qzero]
    · simp [hz,qa,qn,qm,qzero]

private lemma constant_mono (e : E) : constantCoeff (mono e) = if e=ez then 1 else 0 := by
  classical
  rw [mono,constantCoeff_monomial]
  have h0 : ex ez = 0 := by simp [ex,ez]
  rw [← h0]
  by_cases h : e=ez
  · subst e; simp
  · have h' : ex e ≠ ex ez := fun hx => h (ex_inj hx)
    simp [h,h']

private lemma mono_general (e : E) (r : ℂ) : monomial (ex e) r = r • mono e := by
  simp [mono,smul_monomial]

private lemma cert_formula (z : ℂ) (hz : Root z) (a b : ℕ) (f : LP) (c : Cert)
    (hf : sameDeg f (a,b)) (hc : valid a b f c)
    (hmx : (deg c.m).1 ≤ a) (hmy : (deg c.m).2 ≤ b) (p : P) :
    (c.k : ℂ) * form z f (mono c.m * p) =
      form z c.ws (sAct z p) - form z c.ws p +
      (form z c.wt (tAct z p) - form z c.wt p) +
      (c.k : ℂ) * form z f (mono c.m) * constantCoeff p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    obtain ⟨e,rfl⟩ := ex_surj d
    have h := congrArg (qv z) (certEq_all a b f c hf hc hmx hmy e)
    simp only [certEq,qv_add,qv_neg,qv_mul z hz] at h
    have hk : qv z (c.k,0) = (c.k : ℂ) := by simp [qv]
    rw [hk] at h
    rw [mono_general e r,mul_smul_comm,map_smul]
    simp only [map_smul,smul_eq_mul,constantCoeff_smul]
    rw [← mono_mul,form_mono,← sm_eval z hz,← tm_eval z hz,form_pval z hz,form_pval z hz,
       form_mono,form_mono,form_mono,constant_mono]
    by_cases he : e=ez
    · subst e
      simp [qv_mul z hz,hk] at h
      have he0 : ea c.m ez = c.m := by cases c.m; rfl
      rw [he0] at h ⊢
      simp
      linear_combination r * h
    · simp [he] at h ⊢
      linear_combination r * h
  | add p q hp hq =>
    simp only [mul_add,map_add]
    linear_combination hp + hq

private lemma mono_ann_cert (z : ℂ) (hz : Root z) (a b : ℕ) (f : LP) (c : Cert)
    (hf : sameDeg f (a,b)) (hc : valid a b f c)
    (hmx : (deg c.m).1 ≤ a) (hmy : (deg c.m).2 ≤ b)
    (p : P) (hp : positive z p) :
    form z f (mono c.m * p) = 0 := by
  have h := cert_formula z hz a b f c hf hc hmx hmy p
  rw [hp.1,hp.2.1,hp.2.2] at h
  simp at h
  exact h.resolve_left (by exact_mod_cast hc.1)

private lemma mono_ann_out (z : ℂ) (a b : ℕ) (f : LP) (m : E) (hf : sameDeg f (a,b))
    (hm : ¬ ((deg m).1 ≤ a ∧ (deg m).2 ≤ b)) (p : P) :
    form z f (mono m * p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    obtain ⟨e,rfl⟩ := ex_surj d
    rw [mono_general e r,mul_smul_comm,map_smul,← mono_mul,form_mono]
    have he : deg (ea m e) ≠ (a,b) := by
      rw [deg_ea]
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp at h1 h2
      exact hm ⟨by omega,by omega⟩
    simp [lookup_zero _ _ _ hf he]
  | add p q hp hq => simp [mul_add,hp,hq]

private def allExps (a b : ℕ) : List E :=
  (List.range (a+1)).flatMap fun u =>
    (List.range (b+1)).flatMap fun v => exps u v
private lemma mem_allExps (a b : ℕ) (e : E)
    (h : (deg e).1 ≤ a ∧ (deg e).2 ≤ b) : e ∈ allExps a b := by
  simp only [allExps,List.mem_flatMap,List.mem_range]
  exact ⟨(deg e).1,by omega,(deg e).2,by omega,mem_exps _ _ _ (by cases deg e; rfl)⟩

private lemma ann_of_certs (z : ℂ) (hz : Root z) (a b : ℕ) (f : LP) (cs : List Cert)
    (hf : sameDeg f (a,b))
    (hv : ∀ c ∈ cs, valid a b f c)
    (hm : ∀ e ∈ allExps a b, e ∈ cs.map Cert.m)
    (p q : P) (hq : positive z q) : form z f (p*q) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    obtain ⟨e,rfl⟩ := ex_surj d
    rw [mono_general e r,smul_mul_assoc,map_smul]
    by_cases he : (deg e).1 ≤ a ∧ (deg e).2 ≤ b
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (hm e (mem_allExps a b e he))
      rw [mono_ann_cert z hz a b f c hf (hv c hc) he.1 he.2 q hq,smul_zero]
    · rw [mono_ann_out z a b f e hf he q,smul_zero]
  | add p r hp hr => simp [add_mul,hp,hr]


private lemma coeff_pval (z : ℂ) (p : LP) (e : E) :
    (pval z p).coeff (ex e) = qv z (lookup p e) := by
  induction p with
  | nil => simp [pval,lookup]
  | cons t p ih =>
    rcases t with ⟨d,c⟩
    by_cases h : d=e
    · subst d; simp [pval,lookup,ih,coeff_monomial]
    · have h' : ex d ≠ ex e := fun he => h (ex_inj he)
      simp [pval,lookup,h,h',ih,coeff_monomial]

private def equalAt (a b : ℕ) (p q : LP) : Prop :=
  ∀ e ∈ exps a b, lookup p e = lookup q e
private instance (a b : ℕ) (p q : LP) : Decidable (equalAt a b p q) :=
  inferInstanceAs (Decidable (∀ e ∈ exps a b, lookup p e = lookup q e))

private lemma pval_eq_of_equalAt (z : ℂ) (a b : ℕ) (p q : LP)
    (hp : sameDeg p (a,b)) (hq : sameDeg q (a,b)) (h : equalAt a b p q) :
    pval z p = pval z q := by
  ext d
  obtain ⟨e,rfl⟩ := ex_surj d
  rw [coeff_pval,coeff_pval]
  by_cases he : deg e = (a,b)
  · rw [h e (mem_exps e a b he)]
  · rw [lookup_zero _ _ _ hp he,lookup_zero _ _ _ hq he]

private def ap (g : E → LP) (p : LP) : LP :=
  p.flatMap fun (e,c) => pmul1 ez c (g e)
private def zp (p : LP) : LP := pmul1 ez (0,1) p

private lemma pval_zp (z : ℂ) (hz : Root z) (p : LP) :
    pval z (zp p) = z • pval z p := by
  rw [zp,pval_mul1 z hz]
  simp [ex,ez,qv,Algebra.smul_def,MvPolynomial.algebraMap_eq]

private lemma pval_ap (z : ℂ) (hz : Root z) (g : E → LP) (G : P →ₐ[ℂ] P)
    (hg : ∀ e, pval z (g e) = G (mono e)) (p : LP) :
    pval z (ap g p) = G (pval z p) := by
  induction p with
  | nil => simp [pval,ap]
  | cons t p ih =>
    rcases t with ⟨e,c⟩
    change pval z (pmul1 ez c (g e) ++ ap g p) = _
    rw [pval_append,pval_mul1 z hz,ih,pval,map_add,hg,mono_general e (qv z c),map_smul]
    simp [ex,ez,Algebra.smul_def,MvPolynomial.algebraMap_eq]

private lemma sameDeg_pmul1_ez (p : LP) (c : Q) (d : ℕ × ℕ)
    (h : sameDeg p d) : sameDeg (pmul1 ez c p) d := by
  intro t ht
  obtain ⟨⟨e,r⟩,he,rfl⟩ := List.mem_map.mp ht
  rw [deg_ea,h (e,r) he]
  change 0 + d = d
  exact zero_add d

private lemma sameDeg_ap (g : E → LP) (hg : ∀ e, sameDeg (g e) (deg e))
    (p : LP) (d : ℕ × ℕ) (hp : sameDeg p d) : sameDeg (ap g p) d := by
  intro t ht
  obtain ⟨⟨e,c⟩,he,ht⟩ := List.mem_flatMap.mp ht
  exact sameDeg_pmul1_ez _ _ _ (by rw [← hp (e,c) he]; exact hg e) t ht

private lemma eigen_of_checks (z : ℂ) (hz : Root z) (a b : ℕ) (v : LP)
    (hv : sameDeg v (a,b))
    (hs : equalAt a b (ap sm v) (zp v))
    (ht : equalAt a b (ap tm v) (zp v)) :
    sAct z (pval z v) = z • pval z v ∧ tAct z (pval z v) = z • pval z v := by
  constructor
  · rw [← pval_ap z hz sm (sAct z) (sm_eval z hz),← pval_zp z hz]
    exact pval_eq_of_equalAt z a b _ _ (sameDeg_ap sm sameDeg_sm _ _ hv)
      (sameDeg_pmul1_ez _ _ _ hv) hs
  · rw [← pval_ap z hz tm (tAct z) (tm_eval z hz),← pval_zp z hz]
    exact pval_eq_of_equalAt z a b _ _ (sameDeg_ap tm sameDeg_tm _ _ hv)
      (sameDeg_pmul1_ez _ _ _ hv) ht

private lemma valid_append (a b : ℕ) (f : LP) (cs ds : List Cert)
    (hc : ∀ c ∈ cs, valid a b f c) (hd : ∀ c ∈ ds, valid a b f c) :
    ∀ c ∈ cs ++ ds, valid a b f c := by
  intro c h
  exact (List.mem_append.mp h).elim (hc c) (hd c)
private def f0 : LP := [(⟨0,0,4,0⟩,(-4,4)),(⟨0,0,3,1⟩,(3,0))]
private def v0 : LP := [(⟨0,0,3,1⟩,(1,1)),(⟨0,0,2,2⟩,(2,1)),(⟨0,0,1,3⟩,(1,0))]
private def cs0_0 : List Cert := [
  ⟨⟨0,0,0,0⟩,1,[],[(⟨0,0,3,1⟩,(-2,-1))]⟩,
  ⟨⟨0,0,1,0⟩,6,[(⟨0,0,3,0⟩,(-9,-18)),(⟨0,0,2,1⟩,(3,6))],[(⟨0,0,2,1⟩,(-16,-5)),(⟨0,0,1,2⟩,(3,0))]⟩,
  ⟨⟨0,0,0,1⟩,2,[(⟨0,0,3,0⟩,(0,9)),(⟨0,0,2,1⟩,(0,-3))],[(⟨0,0,2,1⟩,(3,1)),(⟨0,0,1,2⟩,(-2,-1))]⟩,
  ⟨⟨0,0,2,0⟩,2,[(⟨0,0,2,0⟩,(0,-6)),(⟨0,0,1,1⟩,(0,3))],[(⟨0,0,1,1⟩,(-2,-1))]⟩
]
private theorem valid_cs0_0 : ∀ c ∈ cs0_0, valid 0 4 f0 c := by decide
private def cs0_1 : List Cert := [
  ⟨⟨0,0,1,1⟩,4,[(⟨0,0,2,0⟩,(-6,6)),(⟨0,0,1,1⟩,(3,-3))],[(⟨0,0,1,1⟩,(-3,-3))]⟩,
  ⟨⟨0,0,0,2⟩,1,[],[]⟩,
  ⟨⟨0,0,3,0⟩,2,[(⟨0,0,1,0⟩,(9,0))],[(⟨0,0,0,1⟩,(2,1))]⟩,
  ⟨⟨0,0,2,1⟩,2,[(⟨0,0,1,0⟩,(-6,-3))],[(⟨0,0,0,1⟩,(-3,-3))]⟩
]
private theorem valid_cs0_1 : ∀ c ∈ cs0_1, valid 0 4 f0 c := by decide
private def cs0_2 : List Cert := [
  ⟨⟨0,0,1,2⟩,1,[],[]⟩,
  ⟨⟨0,0,0,3⟩,1,[],[]⟩,
  ⟨⟨0,0,4,0⟩,1,[],[]⟩,
  ⟨⟨0,0,3,1⟩,1,[],[]⟩
]
private theorem valid_cs0_2 : ∀ c ∈ cs0_2, valid 0 4 f0 c := by decide
private def cs0_3 : List Cert := [
  ⟨⟨0,0,2,2⟩,1,[],[]⟩,
  ⟨⟨0,0,1,3⟩,1,[],[]⟩,
  ⟨⟨0,0,0,4⟩,1,[],[]⟩
]
private theorem valid_cs0_3 : ∀ c ∈ cs0_3, valid 0 4 f0 c := by decide
private def cs0 : List Cert := cs0_0 ++ cs0_1 ++ cs0_2 ++ cs0_3
private theorem valid_cs0 : ∀ c ∈ cs0, valid 0 4 f0 c :=
  (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ valid_cs0_0 valid_cs0_1) valid_cs0_2) valid_cs0_3)
private theorem cover0 : ∀ e ∈ allExps 0 4, e ∈ (cs0).map Cert.m := by decide
private def f1 : LP := [(⟨2,0,0,2⟩,(1,0))]
private def v1 : LP := [(⟨2,0,2,0⟩,(1,0)),(⟨2,0,1,1⟩,(2,-2)),(⟨2,0,0,2⟩,(0,-3)),(⟨1,1,2,0⟩,(-4,-2)),(⟨1,1,1,1⟩,(-4,0)),(⟨1,1,0,2⟩,(-2,2)),(⟨0,2,2,0⟩,(3,3)),(⟨0,2,1,1⟩,(4,2)),(⟨0,2,0,2⟩,(1,0))]
private def cs1_0 : List Cert := [
  ⟨⟨0,0,0,0⟩,1,[(⟨2,0,2,0⟩,(1,-1)),(⟨2,0,1,1⟩,(-1,0))],[]⟩,
  ⟨⟨0,0,1,0⟩,1,[],[]⟩,
  ⟨⟨0,0,0,1⟩,3,[(⟨2,0,0,1⟩,(-2,-1))],[]⟩,
  ⟨⟨0,0,2,0⟩,1,[],[]⟩
]
private theorem valid_cs1_0 : ∀ c ∈ cs1_0, valid 2 2 f1 c := by decide
private def cs1_1 : List Cert := [
  ⟨⟨0,0,1,1⟩,1,[],[]⟩,
  ⟨⟨0,0,0,2⟩,3,[(⟨2,0,0,0⟩,(-2,-1))],[]⟩,
  ⟨⟨1,0,0,0⟩,2,[(⟨1,0,1,1⟩,(0,1))],[]⟩,
  ⟨⟨0,1,0,0⟩,1,[],[]⟩
]
private theorem valid_cs1_1 : ∀ c ∈ cs1_1, valid 2 2 f1 c := by decide
private def cs1_2 : List Cert := [
  ⟨⟨1,0,1,0⟩,1,[],[]⟩,
  ⟨⟨1,0,0,1⟩,1,[(⟨1,0,1,0⟩,(0,1))],[]⟩,
  ⟨⟨0,1,1,0⟩,1,[],[]⟩,
  ⟨⟨0,1,0,1⟩,1,[],[]⟩
]
private theorem valid_cs1_2 : ∀ c ∈ cs1_2, valid 2 2 f1 c := by decide
private def cs1_3 : List Cert := [
  ⟨⟨1,0,2,0⟩,1,[],[]⟩,
  ⟨⟨1,0,1,1⟩,1,[],[]⟩,
  ⟨⟨1,0,0,2⟩,3,[(⟨1,0,0,0⟩,(-1,1))],[]⟩,
  ⟨⟨0,1,2,0⟩,1,[],[]⟩
]
private theorem valid_cs1_3 : ∀ c ∈ cs1_3, valid 2 2 f1 c := by decide
private def cs1_4 : List Cert := [
  ⟨⟨0,1,1,1⟩,1,[],[]⟩,
  ⟨⟨0,1,0,2⟩,1,[],[]⟩,
  ⟨⟨2,0,0,0⟩,4,[(⟨0,0,2,0⟩,(2,4)),(⟨0,0,1,1⟩,(1,-2))],[(⟨0,0,1,1⟩,(-3,0))]⟩,
  ⟨⟨1,1,0,0⟩,1,[],[]⟩
]
private theorem valid_cs1_4 : ∀ c ∈ cs1_4, valid 2 2 f1 c := by decide
private def cs1_5 : List Cert := [
  ⟨⟨0,2,0,0⟩,1,[],[]⟩,
  ⟨⟨2,0,1,0⟩,1,[],[]⟩,
  ⟨⟨2,0,0,1⟩,2,[(⟨0,0,1,0⟩,(-1,0))],[(⟨0,0,0,1⟩,(-2,-1))]⟩,
  ⟨⟨1,1,1,0⟩,1,[],[]⟩
]
private theorem valid_cs1_5 : ∀ c ∈ cs1_5, valid 2 2 f1 c := by decide
private def cs1_6 : List Cert := [
  ⟨⟨1,1,0,1⟩,1,[],[]⟩,
  ⟨⟨0,2,1,0⟩,1,[],[]⟩,
  ⟨⟨0,2,0,1⟩,1,[],[]⟩,
  ⟨⟨2,0,2,0⟩,1,[],[]⟩
]
private theorem valid_cs1_6 : ∀ c ∈ cs1_6, valid 2 2 f1 c := by decide
private def cs1_7 : List Cert := [
  ⟨⟨2,0,1,1⟩,1,[],[]⟩,
  ⟨⟨2,0,0,2⟩,1,[],[]⟩,
  ⟨⟨1,1,2,0⟩,1,[],[]⟩,
  ⟨⟨1,1,1,1⟩,1,[],[]⟩
]
private theorem valid_cs1_7 : ∀ c ∈ cs1_7, valid 2 2 f1 c := by decide
private def cs1_8 : List Cert := [
  ⟨⟨1,1,0,2⟩,1,[],[]⟩,
  ⟨⟨0,2,2,0⟩,1,[],[]⟩,
  ⟨⟨0,2,1,1⟩,1,[],[]⟩,
  ⟨⟨0,2,0,2⟩,1,[],[]⟩
]
private theorem valid_cs1_8 : ∀ c ∈ cs1_8, valid 2 2 f1 c := by decide
private def cs1 : List Cert := cs1_0 ++ cs1_1 ++ cs1_2 ++ cs1_3 ++ cs1_4 ++ cs1_5 ++ cs1_6 ++ cs1_7 ++ cs1_8
private theorem valid_cs1 : ∀ c ∈ cs1, valid 2 2 f1 c :=
  (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ valid_cs1_0 valid_cs1_1) valid_cs1_2) valid_cs1_3) valid_cs1_4) valid_cs1_5) valid_cs1_6) valid_cs1_7) valid_cs1_8)
private theorem cover1 : ∀ e ∈ allExps 2 2, e ∈ (cs1).map Cert.m := by decide
private def f2 : LP := [(⟨2,0,4,0⟩,(0,1)),(⟨2,0,2,2⟩,(1,0)),(⟨2,0,1,3⟩,(-2,-1)),(⟨2,0,0,4⟩,(3,3)),(⟨1,1,4,0⟩,(1,2)),(⟨1,1,3,1⟩,(0,-1)),(⟨1,1,1,3⟩,(-1,0)),(⟨1,1,0,4⟩,(2,1)),(⟨0,2,4,0⟩,(3,3)),(⟨0,2,3,1⟩,(-1,-2)),(⟨0,2,2,2⟩,(0,1)),(⟨0,2,0,4⟩,(1,0))]
private def v2 : LP := [(⟨2,0,4,0⟩,(-1,-1)),(⟨2,0,2,2⟩,(6,0)),(⟨2,0,1,3⟩,(4,-4)),(⟨2,0,0,4⟩,(0,-3)),(⟨1,1,4,0⟩,(2,4)),(⟨1,1,3,1⟩,(8,8)),(⟨1,1,1,3⟩,(-8,0)),(⟨1,1,0,4⟩,(-2,2)),(⟨0,2,4,0⟩,(0,-3)),(⟨0,2,3,1⟩,(-4,-8)),(⟨0,2,2,2⟩,(-6,-6)),(⟨0,2,0,4⟩,(1,0))]
private def cs2_0 : List Cert := [
  ⟨⟨0,0,0,0⟩,3,[(⟨2,0,4,0⟩,(5,-5)),(⟨2,0,3,1⟩,(-4,0)),(⟨2,0,2,2⟩,(2,1)),(⟨2,0,1,3⟩,(-1,-1)),(⟨1,1,4,0⟩,(0,-9)),(⟨1,1,3,1⟩,(-3,3)),(⟨1,1,2,2⟩,(2,0)),(⟨0,2,4,0⟩,(-3,-6)),(⟨0,2,3,1⟩,(0,3)),(⟨0,2,2,2⟩,(1,-1))],[]⟩,
  ⟨⟨0,0,1,0⟩,3,[(⟨2,0,2,1⟩,(-10,-7)),(⟨2,0,1,2⟩,(8,10)),(⟨1,1,3,0⟩,(-6,0)),(⟨1,1,1,2⟩,(2,2)),(⟨0,2,3,0⟩,(-9,9)),(⟨0,2,2,1⟩,(6,0))],[(⟨2,0,0,3⟩,(-9,-9))]⟩,
  ⟨⟨0,0,0,1⟩,3,[(⟨2,0,2,1⟩,(5,6)),(⟨2,0,1,2⟩,(-3,-7)),(⟨1,1,3,0⟩,(3,3)),(⟨1,1,1,2⟩,(0,-1)),(⟨0,2,3,0⟩,(9,3)),(⟨0,2,2,1⟩,(-3,-3))],[(⟨2,0,0,3⟩,(3,6))]⟩,
  ⟨⟨0,0,2,0⟩,2,[(⟨2,0,2,0⟩,(-2,-4)),(⟨2,0,1,1⟩,(0,2)),(⟨1,1,2,0⟩,(-2,-2)),(⟨1,1,1,1⟩,(1,2)),(⟨0,2,2,0⟩,(-4,-2)),(⟨0,2,1,1⟩,(2,2))],[]⟩
]
private theorem valid_cs2_0 : ∀ c ∈ cs2_0, valid 2 4 f2 c := by decide
private def cs2_1 : List Cert := [
  ⟨⟨0,0,1,1⟩,2,[(⟨2,0,2,0⟩,(10,8)),(⟨2,0,1,1⟩,(-4,-4)),(⟨1,1,2,0⟩,(2,-4)),(⟨1,1,1,1⟩,(-1,1)),(⟨0,2,2,0⟩,(0,-4)),(⟨0,2,1,1⟩,(0,2))],[(⟨2,0,2,0⟩,(-2,-4)),(⟨2,0,1,1⟩,(4,2))]⟩,
  ⟨⟨0,0,0,2⟩,2,[(⟨2,0,2,0⟩,(-6,-10)),(⟨2,0,1,1⟩,(2,4)),(⟨1,1,2,0⟩,(-6,2)),(⟨1,1,1,1⟩,(3,0)),(⟨0,2,2,0⟩,(-2,4)),(⟨0,2,1,1⟩,(2,-2))],[(⟨2,0,2,0⟩,(0,4)),(⟨2,0,1,1⟩,(-4,-4))]⟩,
  ⟨⟨0,0,3,0⟩,3,[(⟨2,0,1,0⟩,(1,-1)),(⟨2,0,0,1⟩,(1,0)),(⟨1,1,1,0⟩,(0,-3)),(⟨0,2,1,0⟩,(-3,-6))],[]⟩,
  ⟨⟨0,0,2,1⟩,3,[(⟨2,0,1,0⟩,(-1,1)),(⟨2,0,0,1⟩,(-1,0)),(⟨1,1,1,0⟩,(0,3)),(⟨0,2,1,0⟩,(0,3))],[]⟩
]
private theorem valid_cs2_1 : ∀ c ∈ cs2_1, valid 2 4 f2 c := by decide
private def cs2_2 : List Cert := [
  ⟨⟨0,0,1,2⟩,3,[(⟨2,0,1,0⟩,(2,1)),(⟨2,0,0,1⟩,(0,-1)),(⟨1,1,1,0⟩,(3,0)),(⟨0,2,1,0⟩,(3,0))],[(⟨2,0,0,1⟩,(3,3))]⟩,
  ⟨⟨0,0,0,3⟩,3,[(⟨2,0,1,0⟩,(-1,-2)),(⟨2,0,0,1⟩,(-1,0)),(⟨1,1,1,0⟩,(-3,-3)),(⟨0,2,1,0⟩,(-3,-3))],[(⟨2,0,0,1⟩,(-3,-6))]⟩,
  ⟨⟨0,0,4,0⟩,1,[(⟨2,0,0,0⟩,(1,-1)),(⟨1,1,0,0⟩,(1,0))],[(⟨2,0,0,0⟩,(3,3))]⟩,
  ⟨⟨0,0,3,1⟩,3,[(⟨2,0,0,0⟩,(-2,0)),(⟨1,1,0,0⟩,(-2,-1))],[(⟨2,0,0,0⟩,(-3,-6))]⟩
]
private theorem valid_cs2_2 : ∀ c ∈ cs2_2, valid 2 4 f2 c := by decide
private def cs2_3 : List Cert := [
  ⟨⟨0,0,2,2⟩,3,[(⟨2,0,0,0⟩,(0,1)),(⟨1,1,0,0⟩,(1,2))],[(⟨2,0,0,0⟩,(0,3))]⟩,
  ⟨⟨0,0,1,3⟩,3,[(⟨2,0,0,0⟩,(3,1)),(⟨1,1,0,0⟩,(1,-1))],[]⟩,
  ⟨⟨0,0,0,4⟩,3,[(⟨2,0,0,0⟩,(-5,-6)),(⟨1,1,0,0⟩,(-2,-1))],[(⟨2,0,0,0⟩,(3,0))]⟩,
  ⟨⟨1,0,0,0⟩,3,[(⟨1,0,4,0⟩,(3,-3)),(⟨1,0,3,1⟩,(-3,0)),(⟨1,0,2,2⟩,(1,1)),(⟨0,1,4,0⟩,(0,-3)),(⟨0,1,3,1⟩,(0,3)),(⟨0,1,2,2⟩,(1,-1))],[]⟩
]
private theorem valid_cs2_3 : ∀ c ∈ cs2_3, valid 2 4 f2 c := by decide
private def cs2_4 : List Cert := [
  ⟨⟨0,1,0,0⟩,3,[(⟨1,0,4,0⟩,(0,-9)),(⟨1,0,3,1⟩,(-3,3)),(⟨1,0,2,2⟩,(2,0)),(⟨0,1,4,0⟩,(-3,-6)),(⟨0,1,3,1⟩,(0,3)),(⟨0,1,2,2⟩,(1,-1))],[]⟩,
  ⟨⟨1,0,1,0⟩,3,[(⟨1,0,3,0⟩,(3,0)),(⟨1,0,1,2⟩,(-1,-1)),(⟨0,1,3,0⟩,(6,0)),(⟨0,1,2,1⟩,(-3,0))],[(⟨1,0,3,0⟩,(3,6))]⟩,
  ⟨⟨1,0,0,1⟩,3,[(⟨1,0,3,0⟩,(-3,0)),(⟨1,0,1,2⟩,(0,1)),(⟨0,1,3,0⟩,(-3,3)),(⟨0,1,2,1⟩,(3,0))],[(⟨1,0,3,0⟩,(0,-3))]⟩,
  ⟨⟨0,1,1,0⟩,3,[(⟨1,0,3,0⟩,(3,0)),(⟨1,0,1,2⟩,(-1,-1)),(⟨0,1,3,0⟩,(9,0)),(⟨0,1,2,1⟩,(-3,0))],[(⟨1,0,3,0⟩,(9,9))]⟩
]
private theorem valid_cs2_4 : ∀ c ∈ cs2_4, valid 2 4 f2 c := by decide
private def cs2_5 : List Cert := [
  ⟨⟨0,1,0,1⟩,3,[(⟨1,0,3,0⟩,(-3,0)),(⟨1,0,1,2⟩,(1,1)),(⟨0,1,3,0⟩,(-6,0)),(⟨0,1,2,1⟩,(3,0))],[(⟨1,0,3,0⟩,(-3,-6))]⟩,
  ⟨⟨1,0,2,0⟩,2,[(⟨1,0,2,0⟩,(-2,-2)),(⟨1,0,1,1⟩,(1,2)),(⟨0,1,2,0⟩,(-4,-4)),(⟨0,1,1,1⟩,(2,2))],[(⟨1,0,2,0⟩,(-2,-4))]⟩,
  ⟨⟨1,0,1,1⟩,2,[(⟨1,0,2,0⟩,(2,2)),(⟨1,0,1,1⟩,(-1,-2)),(⟨0,1,2,0⟩,(2,4)),(⟨0,1,1,1⟩,(-2,-2))],[(⟨1,0,2,0⟩,(0,4))]⟩,
  ⟨⟨1,0,0,2⟩,1,[(⟨1,0,2,0⟩,(-1,-1)),(⟨1,0,1,1⟩,(0,1)),(⟨0,1,2,0⟩,(0,-1)),(⟨0,1,1,1⟩,(1,1))],[(⟨1,0,2,0⟩,(1,-1))]⟩
]
private theorem valid_cs2_5 : ∀ c ∈ cs2_5, valid 2 4 f2 c := by decide
private def cs2_6 : List Cert := [
  ⟨⟨0,1,2,0⟩,2,[(⟨1,0,2,0⟩,(-2,-2)),(⟨1,0,1,1⟩,(1,2)),(⟨0,1,2,0⟩,(-4,-2)),(⟨0,1,1,1⟩,(2,2))],[]⟩,
  ⟨⟨0,1,1,1⟩,2,[(⟨1,0,2,0⟩,(2,2)),(⟨1,0,1,1⟩,(-1,-2)),(⟨0,1,2,0⟩,(4,4)),(⟨0,1,1,1⟩,(-2,-2))],[(⟨1,0,2,0⟩,(2,4))]⟩,
  ⟨⟨0,1,0,2⟩,2,[(⟨1,0,2,0⟩,(-2,-2)),(⟨1,0,1,1⟩,(1,2)),(⟨0,1,2,0⟩,(-2,-4)),(⟨0,1,1,1⟩,(2,2))],[(⟨1,0,2,0⟩,(0,-4))]⟩,
  ⟨⟨1,0,3,0⟩,1,[(⟨1,0,1,0⟩,(0,-1)),(⟨0,1,1,0⟩,(0,-1))],[]⟩
]
private theorem valid_cs2_6 : ∀ c ∈ cs2_6, valid 2 4 f2 c := by decide
private def cs2_7 : List Cert := [
  ⟨⟨1,0,2,1⟩,1,[(⟨1,0,1,0⟩,(0,1))],[(⟨1,0,1,0⟩,(0,-1))]⟩,
  ⟨⟨1,0,1,2⟩,1,[(⟨1,0,1,0⟩,(0,-1)),(⟨0,1,1,0⟩,(-1,0))],[(⟨1,0,1,0⟩,(-1,1))]⟩,
  ⟨⟨1,0,0,3⟩,1,[(⟨1,0,1,0⟩,(-1,1)),(⟨0,1,1,0⟩,(2,1))],[(⟨1,0,1,0⟩,(2,0))]⟩,
  ⟨⟨0,1,3,0⟩,1,[(⟨1,0,1,0⟩,(0,-1)),(⟨0,1,1,0⟩,(-1,-2))],[]⟩
]
private theorem valid_cs2_7 : ∀ c ∈ cs2_7, valid 2 4 f2 c := by decide
private def cs2_8 : List Cert := [
  ⟨⟨0,1,2,1⟩,1,[(⟨1,0,1,0⟩,(0,1)),(⟨0,1,1,0⟩,(0,1))],[]⟩,
  ⟨⟨0,1,1,2⟩,1,[(⟨1,0,1,0⟩,(0,-1))],[(⟨1,0,1,0⟩,(0,1))]⟩,
  ⟨⟨0,1,0,3⟩,1,[(⟨1,0,1,0⟩,(0,1)),(⟨0,1,1,0⟩,(1,0))],[(⟨1,0,1,0⟩,(1,-1))]⟩,
  ⟨⟨1,0,4,0⟩,3,[(⟨1,0,0,0⟩,(-1,-2))],[(⟨1,0,0,0⟩,(3,6))]⟩
]
private theorem valid_cs2_8 : ∀ c ∈ cs2_8, valid 2 4 f2 c := by decide
private def cs2_9 : List Cert := [
  ⟨⟨1,0,3,1⟩,1,[],[(⟨1,0,0,0⟩,(0,-1))]⟩,
  ⟨⟨1,0,2,2⟩,3,[(⟨1,0,0,0⟩,(-1,1))],[]⟩,
  ⟨⟨1,0,1,3⟩,1,[(⟨1,0,0,0⟩,(1,0))],[(⟨1,0,0,0⟩,(-1,0))]⟩,
  ⟨⟨1,0,0,4⟩,1,[(⟨1,0,0,0⟩,(-2,-1))],[(⟨1,0,0,0⟩,(2,1))]⟩
]
private theorem valid_cs2_9 : ∀ c ∈ cs2_9, valid 2 4 f2 c := by decide
private def cs2_10 : List Cert := [
  ⟨⟨0,1,4,0⟩,1,[(⟨1,0,0,0⟩,(-1,-1))],[(⟨1,0,0,0⟩,(3,3))]⟩,
  ⟨⟨0,1,3,1⟩,3,[(⟨1,0,0,0⟩,(1,2))],[(⟨1,0,0,0⟩,(-3,-6))]⟩,
  ⟨⟨0,1,2,2⟩,1,[],[(⟨1,0,0,0⟩,(0,1))]⟩,
  ⟨⟨0,1,1,3⟩,3,[(⟨1,0,0,0⟩,(1,-1))],[]⟩
]
private theorem valid_cs2_10 : ∀ c ∈ cs2_10, valid 2 4 f2 c := by decide
private def cs2_11 : List Cert := [
  ⟨⟨0,1,0,4⟩,1,[(⟨1,0,0,0⟩,(-1,0))],[(⟨1,0,0,0⟩,(1,0))]⟩,
  ⟨⟨2,0,0,0⟩,3,[(⟨0,0,4,0⟩,(-3,3)),(⟨0,0,2,2⟩,(2,1))],[(⟨0,0,3,1⟩,(-3,0))]⟩,
  ⟨⟨1,1,0,0⟩,3,[(⟨0,0,4,0⟩,(0,-3)),(⟨0,0,3,1⟩,(0,3)),(⟨0,0,2,2⟩,(1,-1))],[]⟩,
  ⟨⟨0,2,0,0⟩,3,[(⟨0,0,4,0⟩,(-3,-6)),(⟨0,0,3,1⟩,(0,3)),(⟨0,0,2,2⟩,(1,-1))],[]⟩
]
private theorem valid_cs2_11 : ∀ c ∈ cs2_11, valid 2 4 f2 c := by decide
private def cs2_12 : List Cert := [
  ⟨⟨2,0,1,0⟩,6,[(⟨0,0,3,0⟩,(-3,-15)),(⟨0,0,2,1⟩,(-3,3))],[(⟨0,0,2,1⟩,(-1,2)),(⟨0,0,1,2⟩,(1,-1))]⟩,
  ⟨⟨2,0,0,1⟩,2,[(⟨0,0,3,0⟩,(-3,6)),(⟨0,0,2,1⟩,(3,0))],[(⟨0,0,2,1⟩,(0,-1)),(⟨0,0,1,2⟩,(-1,0))]⟩,
  ⟨⟨1,1,1,0⟩,6,[(⟨0,0,3,0⟩,(-6,-9)),(⟨0,0,2,1⟩,(0,3))],[(⟨0,0,2,1⟩,(1,5)),(⟨0,0,1,2⟩,(0,-3))]⟩,
  ⟨⟨1,1,0,1⟩,6,[(⟨0,0,3,0⟩,(3,15)),(⟨0,0,2,1⟩,(3,-3))],[(⟨0,0,2,1⟩,(1,-2)),(⟨0,0,1,2⟩,(-1,1))]⟩
]
private theorem valid_cs2_12 : ∀ c ∈ cs2_12, valid 2 4 f2 c := by decide
private def cs2_13 : List Cert := [
  ⟨⟨0,2,1,0⟩,2,[(⟨0,0,3,0⟩,(-3,0)),(⟨0,0,2,1⟩,(1,0))],[(⟨0,0,2,1⟩,(2,3)),(⟨0,0,1,2⟩,(-1,-2))]⟩,
  ⟨⟨0,2,0,1⟩,6,[(⟨0,0,3,0⟩,(6,9)),(⟨0,0,2,1⟩,(0,-3))],[(⟨0,0,2,1⟩,(-1,-5)),(⟨0,0,1,2⟩,(0,3))]⟩,
  ⟨⟨2,0,2,0⟩,2,[(⟨0,0,1,1⟩,(1,0))],[(⟨0,0,1,1⟩,(-1,0))]⟩,
  ⟨⟨2,0,1,1⟩,4,[(⟨0,0,2,0⟩,(0,-2)),(⟨0,0,1,1⟩,(-4,-1))],[(⟨0,0,1,1⟩,(2,1))]⟩
]
private theorem valid_cs2_13 : ∀ c ∈ cs2_13, valid 2 4 f2 c := by decide
private def cs2_14 : List Cert := [
  ⟨⟨2,0,0,2⟩,1,[(⟨0,0,2,0⟩,(-1,1)),(⟨0,0,1,1⟩,(2,1))],[(⟨0,0,1,1⟩,(-1,-1))]⟩,
  ⟨⟨1,1,2,0⟩,4,[(⟨0,0,2,0⟩,(-2,-2)),(⟨0,0,1,1⟩,(1,1))],[(⟨0,0,1,1⟩,(-1,1))]⟩,
  ⟨⟨1,1,1,1⟩,2,[(⟨0,0,1,1⟩,(-1,0))],[(⟨0,0,1,1⟩,(1,0))]⟩,
  ⟨⟨1,1,0,2⟩,4,[(⟨0,0,2,0⟩,(0,2)),(⟨0,0,1,1⟩,(4,1))],[(⟨0,0,1,1⟩,(-2,-1))]⟩
]
private theorem valid_cs2_14 : ∀ c ∈ cs2_14, valid 2 4 f2 c := by decide
private def cs2_15 : List Cert := [
  ⟨⟨0,2,2,0⟩,1,[(⟨0,0,2,0⟩,(-2,-1)),(⟨0,0,1,1⟩,(1,1))],[]⟩,
  ⟨⟨0,2,1,1⟩,4,[(⟨0,0,2,0⟩,(2,2)),(⟨0,0,1,1⟩,(-1,-1))],[(⟨0,0,1,1⟩,(1,-1))]⟩,
  ⟨⟨0,2,0,2⟩,2,[(⟨0,0,1,1⟩,(1,0))],[(⟨0,0,1,1⟩,(-1,0))]⟩,
  ⟨⟨2,0,3,0⟩,2,[(⟨0,0,1,0⟩,(1,-1))],[(⟨0,0,0,1⟩,(1,0))]⟩
]
private theorem valid_cs2_15 : ∀ c ∈ cs2_15, valid 2 4 f2 c := by decide
private def cs2_16 : List Cert := [
  ⟨⟨2,0,2,1⟩,2,[(⟨0,0,1,0⟩,(-1,0))],[(⟨0,0,0,1⟩,(-2,-1))]⟩,
  ⟨⟨2,0,1,2⟩,1,[],[(⟨0,0,0,1⟩,(1,1))]⟩,
  ⟨⟨2,0,0,3⟩,1,[],[(⟨0,0,0,1⟩,(-1,-2))]⟩,
  ⟨⟨1,1,3,0⟩,1,[(⟨0,0,1,0⟩,(0,-1))],[]⟩
]
private theorem valid_cs2_16 : ∀ c ∈ cs2_16, valid 2 4 f2 c := by decide
private def cs2_17 : List Cert := [
  ⟨⟨1,1,2,1⟩,2,[(⟨0,0,1,0⟩,(-1,1))],[(⟨0,0,0,1⟩,(-1,0))]⟩,
  ⟨⟨1,1,1,2⟩,2,[(⟨0,0,1,0⟩,(1,0))],[(⟨0,0,0,1⟩,(2,1))]⟩,
  ⟨⟨1,1,0,3⟩,1,[],[(⟨0,0,0,1⟩,(-1,-1))]⟩,
  ⟨⟨0,2,3,0⟩,1,[(⟨0,0,1,0⟩,(-1,-2))],[]⟩
]
private theorem valid_cs2_17 : ∀ c ∈ cs2_17, valid 2 4 f2 c := by decide
private def cs2_18 : List Cert := [
  ⟨⟨0,2,2,1⟩,1,[(⟨0,0,1,0⟩,(0,1))],[]⟩,
  ⟨⟨0,2,1,2⟩,2,[(⟨0,0,1,0⟩,(1,-1))],[(⟨0,0,0,1⟩,(1,0))]⟩,
  ⟨⟨0,2,0,3⟩,2,[(⟨0,0,1,0⟩,(-1,0))],[(⟨0,0,0,1⟩,(-2,-1))]⟩,
  ⟨⟨2,0,4,0⟩,1,[],[]⟩
]
private theorem valid_cs2_18 : ∀ c ∈ cs2_18, valid 2 4 f2 c := by decide
private def cs2_19 : List Cert := [
  ⟨⟨2,0,3,1⟩,1,[],[]⟩,
  ⟨⟨2,0,2,2⟩,1,[],[]⟩,
  ⟨⟨2,0,1,3⟩,1,[],[]⟩,
  ⟨⟨2,0,0,4⟩,1,[],[]⟩
]
private theorem valid_cs2_19 : ∀ c ∈ cs2_19, valid 2 4 f2 c := by decide
private def cs2_20 : List Cert := [
  ⟨⟨1,1,4,0⟩,1,[],[]⟩,
  ⟨⟨1,1,3,1⟩,1,[],[]⟩,
  ⟨⟨1,1,2,2⟩,1,[],[]⟩,
  ⟨⟨1,1,1,3⟩,1,[],[]⟩
]
private theorem valid_cs2_20 : ∀ c ∈ cs2_20, valid 2 4 f2 c := by decide
private def cs2_21 : List Cert := [
  ⟨⟨1,1,0,4⟩,1,[],[]⟩,
  ⟨⟨0,2,4,0⟩,1,[],[]⟩,
  ⟨⟨0,2,3,1⟩,1,[],[]⟩,
  ⟨⟨0,2,2,2⟩,1,[],[]⟩
]
private theorem valid_cs2_21 : ∀ c ∈ cs2_21, valid 2 4 f2 c := by decide
private def cs2_22 : List Cert := [
  ⟨⟨0,2,1,3⟩,1,[],[]⟩,
  ⟨⟨0,2,0,4⟩,1,[],[]⟩
]
private theorem valid_cs2_22 : ∀ c ∈ cs2_22, valid 2 4 f2 c := by decide
private def cs2 : List Cert := cs2_0 ++ cs2_1 ++ cs2_2 ++ cs2_3 ++ cs2_4 ++ cs2_5 ++ cs2_6 ++ cs2_7 ++ cs2_8 ++ cs2_9 ++ cs2_10 ++ cs2_11 ++ cs2_12 ++ cs2_13 ++ cs2_14 ++ cs2_15 ++ cs2_16 ++ cs2_17 ++ cs2_18 ++ cs2_19 ++ cs2_20 ++ cs2_21 ++ cs2_22
private theorem valid_cs2 : ∀ c ∈ cs2, valid 2 4 f2 c :=
  (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ valid_cs2_0 valid_cs2_1) valid_cs2_2) valid_cs2_3) valid_cs2_4) valid_cs2_5) valid_cs2_6) valid_cs2_7) valid_cs2_8) valid_cs2_9) valid_cs2_10) valid_cs2_11) valid_cs2_12) valid_cs2_13) valid_cs2_14) valid_cs2_15) valid_cs2_16) valid_cs2_17) valid_cs2_18) valid_cs2_19) valid_cs2_20) valid_cs2_21) valid_cs2_22)
private theorem cover2 : ∀ e ∈ allExps 2 4, e ∈ (cs2).map Cert.m := by decide
private def f3 : LP := [(⟨3,0,1,0⟩,(-3,0)),(⟨3,0,0,1⟩,(8,4)),(⟨2,1,0,1⟩,(3,0))]
private def v3 : LP := [(⟨3,0,1,0⟩,(0,1)),(⟨2,1,1,0⟩,(2,-2)),(⟨2,1,0,1⟩,(0,-3)),(⟨1,2,1,0⟩,(-3,0)),(⟨1,2,0,1⟩,(-2,2)),(⟨0,3,0,1⟩,(1,0))]
private def cs3_0 : List Cert := [
  ⟨⟨0,0,0,0⟩,1,[(⟨3,0,1,0⟩,(2,1)),(⟨2,1,0,1⟩,(-2,-1))],[]⟩,
  ⟨⟨0,0,1,0⟩,2,[(⟨2,1,0,0⟩,(1,-2)),(⟨1,2,0,0⟩,(-1,-2))],[(⟨3,0,0,0⟩,(0,-9)),(⟨2,1,0,0⟩,(-3,-3))]⟩,
  ⟨⟨0,0,0,1⟩,6,[(⟨2,1,0,0⟩,(-16,-5)),(⟨1,2,0,0⟩,(0,3))],[(⟨3,0,0,0⟩,(-9,9)),(⟨2,1,0,0⟩,(3,6))]⟩,
  ⟨⟨1,0,0,0⟩,1,[(⟨2,0,1,0⟩,(-1,1)),(⟨2,0,0,1⟩,(-2,-1)),(⟨1,1,1,0⟩,(0,3))],[]⟩
]
private theorem valid_cs3_0 : ∀ c ∈ cs3_0, valid 3 1 f3 c := by decide
private def cs3_1 : List Cert := [
  ⟨⟨0,1,0,0⟩,1,[(⟨2,0,0,1⟩,(-2,-1))],[]⟩,
  ⟨⟨1,0,1,0⟩,1,[(⟨2,0,0,0⟩,(2,1))],[]⟩,
  ⟨⟨1,0,0,1⟩,1,[(⟨2,0,0,0⟩,(-4,-2)),(⟨1,1,0,0⟩,(-1,1))],[]⟩,
  ⟨⟨0,1,1,0⟩,1,[],[]⟩
]
private theorem valid_cs3_1 : ∀ c ∈ cs3_1, valid 3 1 f3 c := by decide
private def cs3_2 : List Cert := [
  ⟨⟨0,1,0,1⟩,1,[(⟨2,0,0,0⟩,(-2,-1))],[]⟩,
  ⟨⟨2,0,0,0⟩,1,[(⟨1,0,1,0⟩,(-1,4)),(⟨0,1,1,0⟩,(3,0))],[(⟨1,0,1,0⟩,(3,-3))]⟩,
  ⟨⟨1,1,0,0⟩,1,[(⟨1,0,1,0⟩,(0,3))],[]⟩,
  ⟨⟨0,2,0,0⟩,1,[],[]⟩
]
private theorem valid_cs3_2 : ∀ c ∈ cs3_2, valid 3 1 f3 c := by decide
private def cs3_3 : List Cert := [
  ⟨⟨2,0,1,0⟩,1,[(⟨1,0,0,0⟩,(1,-1))],[]⟩,
  ⟨⟨2,0,0,1⟩,1,[(⟨1,0,0,0⟩,(-4,0))],[(⟨1,0,0,0⟩,(3,0))]⟩,
  ⟨⟨1,1,1,0⟩,1,[],[]⟩,
  ⟨⟨1,1,0,1⟩,1,[(⟨1,0,0,0⟩,(-1,1))],[]⟩
]
private theorem valid_cs3_3 : ∀ c ∈ cs3_3, valid 3 1 f3 c := by decide
private def cs3_4 : List Cert := [
  ⟨⟨0,2,1,0⟩,1,[],[]⟩,
  ⟨⟨0,2,0,1⟩,1,[],[]⟩,
  ⟨⟨3,0,0,0⟩,2,[(⟨0,0,1,0⟩,(-2,-1))],[(⟨0,0,0,1⟩,(-9,-9))]⟩,
  ⟨⟨2,1,0,0⟩,2,[(⟨0,0,1,0⟩,(-3,0))],[(⟨0,0,0,1⟩,(-6,-3))]⟩
]
private theorem valid_cs3_4 : ∀ c ∈ cs3_4, valid 3 1 f3 c := by decide
private def cs3_5 : List Cert := [
  ⟨⟨1,2,0,0⟩,1,[],[]⟩,
  ⟨⟨0,3,0,0⟩,1,[],[]⟩,
  ⟨⟨3,0,1,0⟩,1,[],[]⟩,
  ⟨⟨3,0,0,1⟩,1,[],[]⟩
]
private theorem valid_cs3_5 : ∀ c ∈ cs3_5, valid 3 1 f3 c := by decide
private def cs3_6 : List Cert := [
  ⟨⟨2,1,1,0⟩,1,[],[]⟩,
  ⟨⟨2,1,0,1⟩,1,[],[]⟩,
  ⟨⟨1,2,1,0⟩,1,[],[]⟩,
  ⟨⟨1,2,0,1⟩,1,[],[]⟩
]
private theorem valid_cs3_6 : ∀ c ∈ cs3_6, valid 3 1 f3 c := by decide
private def cs3_7 : List Cert := [
  ⟨⟨0,3,1,0⟩,1,[],[]⟩,
  ⟨⟨0,3,0,1⟩,1,[],[]⟩
]
private theorem valid_cs3_7 : ∀ c ∈ cs3_7, valid 3 1 f3 c := by decide
private def cs3 : List Cert := cs3_0 ++ cs3_1 ++ cs3_2 ++ cs3_3 ++ cs3_4 ++ cs3_5 ++ cs3_6 ++ cs3_7
private theorem valid_cs3 : ∀ c ∈ cs3, valid 3 1 f3 c :=
  (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ valid_cs3_0 valid_cs3_1) valid_cs3_2) valid_cs3_3) valid_cs3_4) valid_cs3_5) valid_cs3_6) valid_cs3_7)
private theorem cover3 : ∀ e ∈ allExps 3 1, e ∈ (cs3).map Cert.m := by decide
private def f4 : LP := [(⟨5,0,1,0⟩,(0,3)),(⟨5,0,0,1⟩,(3,-3)),(⟨4,1,1,0⟩,(1,2)),(⟨4,1,0,1⟩,(0,-3)),(⟨3,2,0,1⟩,(-1,-2)),(⟨2,3,1,0⟩,(-2,-1)),(⟨1,4,1,0⟩,(-3,0)),(⟨1,4,0,1⟩,(2,1)),(⟨0,5,1,0⟩,(-3,3)),(⟨0,5,0,1⟩,(3,0))]
private def v4 : LP := [(⟨5,0,1,0⟩,(-3,-3)),(⟨5,0,0,1⟩,(-6,-3)),(⟨4,1,1,0⟩,(5,10)),(⟨4,1,0,1⟩,(15,15)),(⟨3,2,0,1⟩,(-10,-20)),(⟨2,3,1,0⟩,(10,-10)),(⟨1,4,1,0⟩,(-15,0)),(⟨1,4,0,1⟩,(-5,5)),(⟨0,5,1,0⟩,(6,3)),(⟨0,5,0,1⟩,(3,0))]
private def cs4_0 : List Cert := [
  ⟨⟨0,0,0,0⟩,3,[(⟨5,0,1,0⟩,(13,-13)),(⟨5,0,0,1⟩,(-6,0)),(⟨4,1,1,0⟩,(0,-9)),(⟨2,3,1,0⟩,(3,3)),(⟨2,3,0,1⟩,(1,2)),(⟨1,4,1,0⟩,(6,3)),(⟨0,5,1,0⟩,(9,0))],[]⟩,
  ⟨⟨0,0,1,0⟩,3,[(⟨5,0,0,0⟩,(43,17)),(⟨4,1,0,0⟩,(15,0)),(⟨2,3,0,0⟩,(0,9)),(⟨1,4,0,0⟩,(3,6))],[(⟨5,0,0,0⟩,(-9,9))]⟩,
  ⟨⟨0,0,0,1⟩,3,[(⟨5,0,0,0⟩,(-19,-20)),(⟨4,1,0,0⟩,(-8,-7)),(⟨2,3,0,0⟩,(4,-1)),(⟨1,4,0,0⟩,(0,-3))],[(⟨5,0,0,0⟩,(9,0))]⟩,
  ⟨⟨1,0,0,0⟩,3,[(⟨4,0,1,0⟩,(3,-3)),(⟨2,2,1,0⟩,(3,3)),(⟨2,2,0,1⟩,(1,2)),(⟨1,3,1,0⟩,(6,3)),(⟨0,4,1,0⟩,(6,3))],[]⟩
]
private theorem valid_cs4_0 : ∀ c ∈ cs4_0, valid 5 1 f4 c := by decide
private def cs4_1 : List Cert := [
  ⟨⟨0,1,0,0⟩,3,[(⟨4,0,1,0⟩,(0,-9)),(⟨2,2,1,0⟩,(3,3)),(⟨2,2,0,1⟩,(1,2)),(⟨1,3,1,0⟩,(6,3)),(⟨0,4,1,0⟩,(9,0))],[]⟩,
  ⟨⟨1,0,1,0⟩,3,[(⟨4,0,0,0⟩,(11,4)),(⟨2,2,0,0⟩,(-4,1)),(⟨1,3,0,0⟩,(0,3))],[(⟨4,0,0,0⟩,(-9,0))]⟩,
  ⟨⟨1,0,0,1⟩,3,[(⟨4,0,0,0⟩,(-4,-5)),(⟨2,2,0,0⟩,(5,4)),(⟨1,3,0,0⟩,(3,0))],[(⟨4,0,0,0⟩,(6,3))]⟩,
  ⟨⟨0,1,1,0⟩,1,[(⟨4,0,0,0⟩,(5,-3)),(⟨2,2,0,0⟩,(0,3)),(⟨1,3,0,0⟩,(1,2))],[(⟨4,0,0,0⟩,(-3,3))]⟩
]
private theorem valid_cs4_1 : ∀ c ∈ cs4_1, valid 5 1 f4 c := by decide
private def cs4_2 : List Cert := [
  ⟨⟨0,1,0,1⟩,3,[(⟨4,0,0,0⟩,(-11,-4)),(⟨2,2,0,0⟩,(4,-1)),(⟨1,3,0,0⟩,(0,-3))],[(⟨4,0,0,0⟩,(9,0))]⟩,
  ⟨⟨2,0,0,0⟩,3,[(⟨2,1,1,0⟩,(0,3)),(⟨2,1,0,1⟩,(-1,1)),(⟨1,2,1,0⟩,(3,6)),(⟨0,3,1,0⟩,(3,6))],[(⟨3,0,0,1⟩,(-3,3))]⟩,
  ⟨⟨1,1,0,0⟩,3,[(⟨2,1,1,0⟩,(3,3)),(⟨2,1,0,1⟩,(1,2)),(⟨1,2,1,0⟩,(6,3)),(⟨0,3,1,0⟩,(6,3))],[]⟩,
  ⟨⟨0,2,0,0⟩,3,[(⟨2,1,1,0⟩,(3,3)),(⟨2,1,0,1⟩,(1,2)),(⟨1,2,1,0⟩,(6,3)),(⟨0,3,1,0⟩,(9,0))],[]⟩
]
private theorem valid_cs4_2 : ∀ c ∈ cs4_2, valid 5 1 f4 c := by decide
private def cs4_3 : List Cert := [
  ⟨⟨2,0,1,0⟩,2,[(⟨2,1,0,0⟩,(-2,-3)),(⟨1,2,0,0⟩,(-2,-1))],[(⟨3,0,0,0⟩,(-1,-5)),(⟨2,1,0,0⟩,(-1,-2))]⟩,
  ⟨⟨2,0,0,1⟩,2,[(⟨2,1,0,0⟩,(1,5)),(⟨1,2,0,0⟩,(3,3))],[(⟨3,0,0,0⟩,(3,6)),(⟨2,1,0,0⟩,(2,1))]⟩,
  ⟨⟨1,1,1,0⟩,6,[(⟨2,1,0,0⟩,(-5,-4)),(⟨1,2,0,0⟩,(-3,0))],[(⟨3,0,0,0⟩,(-18,-27)),(⟨2,1,0,0⟩,(-9,-9))]⟩,
  ⟨⟨1,1,0,1⟩,2,[(⟨2,1,0,0⟩,(2,3)),(⟨1,2,0,0⟩,(2,1))],[(⟨3,0,0,0⟩,(1,5)),(⟨2,1,0,0⟩,(1,2))]⟩
]
private theorem valid_cs4_3 : ∀ c ∈ cs4_3, valid 5 1 f4 c := by decide
private def cs4_4 : List Cert := [
  ⟨⟨0,2,1,0⟩,2,[(⟨2,1,0,0⟩,(-1,1)),(⟨1,2,0,0⟩,(-1,1))],[(⟨3,0,0,0⟩,(-15,-12)),(⟨2,1,0,0⟩,(-6,-3))]⟩,
  ⟨⟨0,2,0,1⟩,6,[(⟨2,1,0,0⟩,(5,4)),(⟨1,2,0,0⟩,(3,0))],[(⟨3,0,0,0⟩,(18,27)),(⟨2,1,0,0⟩,(9,9))]⟩,
  ⟨⟨3,0,0,0⟩,3,[(⟨2,0,1,0⟩,(-3,0)),(⟨2,0,0,1⟩,(1,2)),(⟨1,1,1,0⟩,(-3,3)),(⟨0,2,1,0⟩,(-3,3))],[(⟨2,0,0,1⟩,(-9,0))]⟩,
  ⟨⟨2,1,0,0⟩,3,[(⟨2,0,1,0⟩,(0,3)),(⟨2,0,0,1⟩,(2,1)),(⟨1,1,1,0⟩,(3,6)),(⟨0,2,1,0⟩,(3,6))],[(⟨2,0,0,1⟩,(-3,3))]⟩
]
private theorem valid_cs4_4 : ∀ c ∈ cs4_4, valid 5 1 f4 c := by decide
private def cs4_5 : List Cert := [
  ⟨⟨1,2,0,0⟩,3,[(⟨2,0,1,0⟩,(3,3)),(⟨2,0,0,1⟩,(1,2)),(⟨1,1,1,0⟩,(6,3)),(⟨0,2,1,0⟩,(6,3))],[]⟩,
  ⟨⟨0,3,0,0⟩,3,[(⟨2,0,1,0⟩,(3,3)),(⟨2,0,0,1⟩,(1,2)),(⟨1,1,1,0⟩,(6,3)),(⟨0,2,1,0⟩,(9,0))],[]⟩,
  ⟨⟨3,0,1,0⟩,3,[(⟨2,0,0,0⟩,(-1,-5)),(⟨1,1,0,0⟩,(-3,-3))],[]⟩,
  ⟨⟨3,0,0,1⟩,3,[(⟨2,0,0,0⟩,(-7,4)),(⟨1,1,0,0⟩,(0,3))],[(⟨2,0,0,0⟩,(-3,-6))]⟩
]
private theorem valid_cs4_5 : ∀ c ∈ cs4_5, valid 5 1 f4 c := by decide
private def cs4_6 : List Cert := [
  ⟨⟨2,1,1,0⟩,3,[(⟨2,0,0,0⟩,(-2,-1)),(⟨1,1,0,0⟩,(-3,0))],[(⟨2,0,0,0⟩,(-6,-3))]⟩,
  ⟨⟨2,1,0,1⟩,3,[(⟨2,0,0,0⟩,(1,5)),(⟨1,1,0,0⟩,(3,3))],[]⟩,
  ⟨⟨1,2,1,0⟩,3,[(⟨2,0,0,0⟩,(2,4)),(⟨1,1,0,0⟩,(0,3))],[(⟨2,0,0,0⟩,(-9,0))]⟩,
  ⟨⟨1,2,0,1⟩,3,[(⟨2,0,0,0⟩,(2,1)),(⟨1,1,0,0⟩,(3,0))],[(⟨2,0,0,0⟩,(6,3))]⟩
]
private theorem valid_cs4_6 : ∀ c ∈ cs4_6, valid 5 1 f4 c := by decide
private def cs4_7 : List Cert := [
  ⟨⟨0,3,1,0⟩,1,[(⟨2,0,0,0⟩,(3,3)),(⟨1,1,0,0⟩,(1,2))],[(⟨2,0,0,0⟩,(-3,3))]⟩,
  ⟨⟨0,3,0,1⟩,3,[(⟨2,0,0,0⟩,(-2,-4)),(⟨1,1,0,0⟩,(0,-3))],[(⟨2,0,0,0⟩,(9,0))]⟩,
  ⟨⟨4,0,0,0⟩,1,[(⟨1,0,1,0⟩,(3,3)),(⟨0,1,1,0⟩,(0,-3))],[(⟨1,0,1,0⟩,(-2,-4))]⟩,
  ⟨⟨3,1,0,0⟩,1,[(⟨1,0,1,0⟩,(2,1)),(⟨0,1,1,0⟩,(-1,-2))],[(⟨1,0,1,0⟩,(-3,-3))]⟩
]
private theorem valid_cs4_7 : ∀ c ∈ cs4_7, valid 5 1 f4 c := by decide
private def cs4_8 : List Cert := [
  ⟨⟨2,2,0,0⟩,1,[(⟨1,0,1,0⟩,(2,1))],[(⟨1,0,1,0⟩,(-2,-1))]⟩,
  ⟨⟨1,3,0,0⟩,1,[(⟨1,0,1,0⟩,(2,1)),(⟨0,1,1,0⟩,(2,1))],[]⟩,
  ⟨⟨0,4,0,0⟩,1,[(⟨1,0,1,0⟩,(2,1)),(⟨0,1,1,0⟩,(3,0))],[]⟩,
  ⟨⟨4,0,1,0⟩,1,[(⟨1,0,0,0⟩,(-1,-2))],[(⟨1,0,0,0⟩,(1,2))]⟩
]
private theorem valid_cs4_8 : ∀ c ∈ cs4_8, valid 5 1 f4 c := by decide
private def cs4_9 : List Cert := [
  ⟨⟨4,0,0,1⟩,1,[(⟨1,0,0,0⟩,(0,3))],[(⟨1,0,0,0⟩,(0,-3))]⟩,
  ⟨⟨3,1,1,0⟩,1,[(⟨1,0,0,0⟩,(-1,-1))],[]⟩,
  ⟨⟨3,1,0,1⟩,1,[(⟨1,0,0,0⟩,(1,2))],[(⟨1,0,0,0⟩,(-1,-2))]⟩,
  ⟨⟨2,2,1,0⟩,1,[],[(⟨1,0,0,0⟩,(-2,-1))]⟩
]
private theorem valid_cs4_9 : ∀ c ∈ cs4_9, valid 5 1 f4 c := by decide
private def cs4_10 : List Cert := [
  ⟨⟨2,2,0,1⟩,1,[(⟨1,0,0,0⟩,(1,1))],[]⟩,
  ⟨⟨1,3,1,0⟩,1,[(⟨1,0,0,0⟩,(1,0))],[(⟨1,0,0,0⟩,(-3,0))]⟩,
  ⟨⟨1,3,0,1⟩,1,[],[(⟨1,0,0,0⟩,(2,1))]⟩,
  ⟨⟨0,4,1,0⟩,1,[(⟨1,0,0,0⟩,(1,-1))],[(⟨1,0,0,0⟩,(-3,3))]⟩
]
private theorem valid_cs4_10 : ∀ c ∈ cs4_10, valid 5 1 f4 c := by decide
private def cs4_11 : List Cert := [
  ⟨⟨0,4,0,1⟩,1,[(⟨1,0,0,0⟩,(-1,0))],[(⟨1,0,0,0⟩,(3,0))]⟩,
  ⟨⟨5,0,0,0⟩,1,[],[(⟨0,0,0,1⟩,(-3,0))]⟩,
  ⟨⟨4,1,0,0⟩,1,[],[(⟨0,0,0,1⟩,(-1,1))]⟩,
  ⟨⟨3,2,0,0⟩,2,[(⟨0,0,1,0⟩,(1,2))],[(⟨0,0,0,1⟩,(0,3))]⟩
]
private theorem valid_cs4_11 : ∀ c ∈ cs4_11, valid 5 1 f4 c := by decide
private def cs4_12 : List Cert := [
  ⟨⟨2,3,0,0⟩,2,[(⟨0,0,1,0⟩,(3,3))],[(⟨0,0,0,1⟩,(1,2))]⟩,
  ⟨⟨1,4,0,0⟩,1,[(⟨0,0,1,0⟩,(2,1))],[]⟩,
  ⟨⟨0,5,0,0⟩,1,[(⟨0,0,1,0⟩,(3,0))],[]⟩,
  ⟨⟨5,0,1,0⟩,1,[],[]⟩
]
private theorem valid_cs4_12 : ∀ c ∈ cs4_12, valid 5 1 f4 c := by decide
private def cs4_13 : List Cert := [
  ⟨⟨5,0,0,1⟩,1,[],[]⟩,
  ⟨⟨4,1,1,0⟩,1,[],[]⟩,
  ⟨⟨4,1,0,1⟩,1,[],[]⟩,
  ⟨⟨3,2,1,0⟩,1,[],[]⟩
]
private theorem valid_cs4_13 : ∀ c ∈ cs4_13, valid 5 1 f4 c := by decide
private def cs4_14 : List Cert := [
  ⟨⟨3,2,0,1⟩,1,[],[]⟩,
  ⟨⟨2,3,1,0⟩,1,[],[]⟩,
  ⟨⟨2,3,0,1⟩,1,[],[]⟩,
  ⟨⟨1,4,1,0⟩,1,[],[]⟩
]
private theorem valid_cs4_14 : ∀ c ∈ cs4_14, valid 5 1 f4 c := by decide
private def cs4_15 : List Cert := [
  ⟨⟨1,4,0,1⟩,1,[],[]⟩,
  ⟨⟨0,5,1,0⟩,1,[],[]⟩,
  ⟨⟨0,5,0,1⟩,1,[],[]⟩
]
private theorem valid_cs4_15 : ∀ c ∈ cs4_15, valid 5 1 f4 c := by decide
private def cs4 : List Cert := cs4_0 ++ cs4_1 ++ cs4_2 ++ cs4_3 ++ cs4_4 ++ cs4_5 ++ cs4_6 ++ cs4_7 ++ cs4_8 ++ cs4_9 ++ cs4_10 ++ cs4_11 ++ cs4_12 ++ cs4_13 ++ cs4_14 ++ cs4_15
private theorem valid_cs4 : ∀ c ∈ cs4, valid 5 1 f4 c :=
  (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ valid_cs4_0 valid_cs4_1) valid_cs4_2) valid_cs4_3) valid_cs4_4) valid_cs4_5) valid_cs4_6) valid_cs4_7) valid_cs4_8) valid_cs4_9) valid_cs4_10) valid_cs4_11) valid_cs4_12) valid_cs4_13) valid_cs4_14) valid_cs4_15)
private theorem cover4 : ∀ e ∈ allExps 5 1, e ∈ (cs4).map Cert.m := by decide
private def f5 : LP := [(⟨6,2,0,0⟩,(0,1)),(⟨5,3,0,0⟩,(1,2)),(⟨4,4,0,0⟩,(2,2)),(⟨3,5,0,0⟩,(2,1)),(⟨2,6,0,0⟩,(1,0))]
private def v5 : LP := [(⟨8,0,0,0⟩,(0,3)),(⟨7,1,0,0⟩,(8,-8)),(⟨6,2,0,0⟩,(-28,0)),(⟨5,3,0,0⟩,(48,24)),(⟨4,4,0,0⟩,(-50,-50)),(⟨3,5,0,0⟩,(24,48)),(⟨2,6,0,0⟩,(0,-28)),(⟨1,7,0,0⟩,(-8,8)),(⟨0,8,0,0⟩,(3,0))]
private def cs5_0 : List Cert := [
  ⟨⟨0,0,0,0⟩,9,[(⟨8,0,0,0⟩,(280,140)),(⟨7,1,0,0⟩,(84,0)),(⟨5,3,0,0⟩,(0,21)),(⟨4,4,0,0⟩,(6,12)),(⟨2,6,0,0⟩,(-6,-3))],[]⟩,
  ⟨⟨1,0,0,0⟩,9,[(⟨7,0,0,0⟩,(98,-14)),(⟨5,2,0,0⟩,(3,27)),(⟨4,3,0,0⟩,(9,15)),(⟨2,5,0,0⟩,(-9,-3)),(⟨1,6,0,0⟩,(-3,3))],[]⟩,
  ⟨⟨0,1,0,0⟩,3,[(⟨7,0,0,0⟩,(28,0)),(⟨5,2,0,0⟩,(0,7)),(⟨4,3,0,0⟩,(2,4)),(⟨2,5,0,0⟩,(-2,-1))],[]⟩,
  ⟨⟨2,0,0,0⟩,3,[(⟨5,1,0,0⟩,(-8,1)),(⟨4,2,0,0⟩,(-2,3)),(⟨2,4,0,0⟩,(-2,-3)),(⟨1,5,0,0⟩,(-2,-1))],[(⟨6,0,0,0⟩,(3,0))]⟩
]
private theorem valid_cs5_0 : ∀ c ∈ cs5_0, valid 8 0 f5 c := by decide
private def cs5_1 : List Cert := [
  ⟨⟨1,1,0,0⟩,3,[(⟨5,1,0,0⟩,(1,9)),(⟨4,2,0,0⟩,(3,5)),(⟨2,4,0,0⟩,(-3,-1)),(⟨1,5,0,0⟩,(-1,1))],[]⟩,
  ⟨⟨0,2,0,0⟩,3,[(⟨5,1,0,0⟩,(0,7)),(⟨4,2,0,0⟩,(2,4)),(⟨2,4,0,0⟩,(-2,-1))],[]⟩,
  ⟨⟨3,0,0,0⟩,3,[(⟨5,0,0,0⟩,(-10,-10)),(⟨4,1,0,0⟩,(-5,-2)),(⟨2,3,0,0⟩,(1,-2)),(⟨1,4,0,0⟩,(-1,-2))],[(⟨5,0,0,0⟩,(6,3))]⟩,
  ⟨⟨2,1,0,0⟩,3,[(⟨5,0,0,0⟩,(-10,0)),(⟨4,1,0,0⟩,(-2,3)),(⟨2,3,0,0⟩,(-2,-3)),(⟨1,4,0,0⟩,(-2,-1))],[(⟨5,0,0,0⟩,(3,0))]⟩
]
private theorem valid_cs5_1 : ∀ c ∈ cs5_1, valid 8 0 f5 c := by decide
private def cs5_2 : List Cert := [
  ⟨⟨1,2,0,0⟩,3,[(⟨5,0,0,0⟩,(1,9)),(⟨4,1,0,0⟩,(3,5)),(⟨2,3,0,0⟩,(-3,-1)),(⟨1,4,0,0⟩,(-1,1))],[]⟩,
  ⟨⟨0,3,0,0⟩,3,[(⟨5,0,0,0⟩,(0,7)),(⟨4,1,0,0⟩,(2,4)),(⟨2,3,0,0⟩,(-2,-1))],[]⟩,
  ⟨⟨4,0,0,0⟩,3,[(⟨4,0,0,0⟩,(-6,-8)),(⟨2,2,0,0⟩,(3,1)),(⟨1,3,0,0⟩,(1,-1))],[(⟨4,0,0,0⟩,(6,6))]⟩,
  ⟨⟨3,1,0,0⟩,3,[(⟨4,0,0,0⟩,(-8,-2)),(⟨2,2,0,0⟩,(1,-2)),(⟨1,3,0,0⟩,(-1,-2))],[(⟨4,0,0,0⟩,(6,3))]⟩
]
private theorem valid_cs5_2 : ∀ c ∈ cs5_2, valid 8 0 f5 c := by decide
private def cs5_3 : List Cert := [
  ⟨⟨2,2,0,0⟩,3,[(⟨4,0,0,0⟩,(-3,4)),(⟨2,2,0,0⟩,(-2,-3)),(⟨1,3,0,0⟩,(-2,-1))],[(⟨4,0,0,0⟩,(3,0))]⟩,
  ⟨⟨1,3,0,0⟩,3,[(⟨4,0,0,0⟩,(3,5)),(⟨2,2,0,0⟩,(-3,-1)),(⟨1,3,0,0⟩,(-1,1))],[]⟩,
  ⟨⟨0,4,0,0⟩,3,[(⟨4,0,0,0⟩,(2,4)),(⟨2,2,0,0⟩,(-2,-1))],[]⟩,
  ⟨⟨5,0,0,0⟩,1,[],[(⟨3,0,0,0⟩,(-2,-1)),(⟨2,1,0,0⟩,(-1,0))]⟩
]
private theorem valid_cs5_3 : ∀ c ∈ cs5_3, valid 8 0 f5 c := by decide
private def cs5_4 : List Cert := [
  ⟨⟨4,1,0,0⟩,1,[],[(⟨3,0,0,0⟩,(-1,2)),(⟨2,1,0,0⟩,(0,1))]⟩,
  ⟨⟨3,2,0,0⟩,6,[(⟨2,1,0,0⟩,(-2,-3)),(⟨1,2,0,0⟩,(-2,-1))],[(⟨3,0,0,0⟩,(3,15)),(⟨2,1,0,0⟩,(3,6))]⟩,
  ⟨⟨2,3,0,0⟩,6,[(⟨2,1,0,0⟩,(-5,-4)),(⟨1,2,0,0⟩,(-3,0))],[(⟨3,0,0,0⟩,(6,9)),(⟨2,1,0,0⟩,(3,3))]⟩,
  ⟨⟨1,4,0,0⟩,3,[(⟨2,1,0,0⟩,(-3,-1)),(⟨1,2,0,0⟩,(-1,1))],[]⟩
]
private theorem valid_cs5_4 : ∀ c ∈ cs5_4, valid 8 0 f5 c := by decide
private def cs5_5 : List Cert := [
  ⟨⟨0,5,0,0⟩,3,[(⟨2,1,0,0⟩,(-2,-1))],[]⟩,
  ⟨⟨6,0,0,0⟩,3,[(⟨2,0,0,0⟩,(2,2)),(⟨1,1,0,0⟩,(1,2))],[(⟨2,0,0,0⟩,(0,3))]⟩,
  ⟨⟨5,1,0,0⟩,3,[(⟨2,0,0,0⟩,(2,0)),(⟨1,1,0,0⟩,(2,1))],[(⟨2,0,0,0⟩,(3,6))]⟩,
  ⟨⟨4,2,0,0⟩,3,[(⟨2,0,0,0⟩,(1,-3)),(⟨1,1,0,0⟩,(1,-1))],[(⟨2,0,0,0⟩,(6,6))]⟩
]
private theorem valid_cs5_5 : ∀ c ∈ cs5_5, valid 8 0 f5 c := by decide
private def cs5_6 : List Cert := [
  ⟨⟨3,3,0,0⟩,3,[(⟨2,0,0,0⟩,(-2,-5)),(⟨1,1,0,0⟩,(-1,-2))],[(⟨2,0,0,0⟩,(6,3))]⟩,
  ⟨⟨2,4,0,0⟩,3,[(⟨2,0,0,0⟩,(-4,-4)),(⟨1,1,0,0⟩,(-2,-1))],[(⟨2,0,0,0⟩,(3,0))]⟩,
  ⟨⟨1,5,0,0⟩,3,[(⟨2,0,0,0⟩,(-3,-1)),(⟨1,1,0,0⟩,(-1,1))],[]⟩,
  ⟨⟨0,6,0,0⟩,3,[(⟨2,0,0,0⟩,(-2,-1))],[]⟩
]
private theorem valid_cs5_6 : ∀ c ∈ cs5_6, valid 8 0 f5 c := by decide
private def cs5_7 : List Cert := [
  ⟨⟨7,0,0,0⟩,1,[],[]⟩,
  ⟨⟨6,1,0,0⟩,1,[],[(⟨1,0,0,0⟩,(0,1))]⟩,
  ⟨⟨5,2,0,0⟩,3,[(⟨1,0,0,0⟩,(-1,-2))],[(⟨1,0,0,0⟩,(3,6))]⟩,
  ⟨⟨4,3,0,0⟩,1,[(⟨1,0,0,0⟩,(-1,-1))],[(⟨1,0,0,0⟩,(2,2))]⟩
]
private theorem valid_cs5_7 : ∀ c ∈ cs5_7, valid 8 0 f5 c := by decide
private def cs5_8 : List Cert := [
  ⟨⟨3,4,0,0⟩,3,[(⟨1,0,0,0⟩,(-4,-2))],[(⟨1,0,0,0⟩,(6,3))]⟩,
  ⟨⟨2,5,0,0⟩,1,[(⟨1,0,0,0⟩,(-1,0))],[(⟨1,0,0,0⟩,(1,0))]⟩,
  ⟨⟨1,6,0,0⟩,3,[(⟨1,0,0,0⟩,(-1,1))],[]⟩,
  ⟨⟨0,7,0,0⟩,1,[],[]⟩
]
private theorem valid_cs5_8 : ∀ c ∈ cs5_8, valid 8 0 f5 c := by decide
private def cs5_9 : List Cert := [
  ⟨⟨8,0,0,0⟩,1,[],[]⟩,
  ⟨⟨7,1,0,0⟩,1,[],[]⟩,
  ⟨⟨6,2,0,0⟩,1,[],[]⟩,
  ⟨⟨5,3,0,0⟩,1,[],[]⟩
]
private theorem valid_cs5_9 : ∀ c ∈ cs5_9, valid 8 0 f5 c := by decide
private def cs5_10 : List Cert := [
  ⟨⟨4,4,0,0⟩,1,[],[]⟩,
  ⟨⟨3,5,0,0⟩,1,[],[]⟩,
  ⟨⟨2,6,0,0⟩,1,[],[]⟩,
  ⟨⟨1,7,0,0⟩,1,[],[]⟩
]
private theorem valid_cs5_10 : ∀ c ∈ cs5_10, valid 8 0 f5 c := by decide
private def cs5_11 : List Cert := [
  ⟨⟨0,8,0,0⟩,1,[],[]⟩
]
private theorem valid_cs5_11 : ∀ c ∈ cs5_11, valid 8 0 f5 c := by decide
private def cs5 : List Cert := cs5_0 ++ cs5_1 ++ cs5_2 ++ cs5_3 ++ cs5_4 ++ cs5_5 ++ cs5_6 ++ cs5_7 ++ cs5_8 ++ cs5_9 ++ cs5_10 ++ cs5_11
private theorem valid_cs5 : ∀ c ∈ cs5, valid 8 0 f5 c :=
  (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ (valid_append _ _ _ _ _ valid_cs5_0 valid_cs5_1) valid_cs5_2) valid_cs5_3) valid_cs5_4) valid_cs5_5) valid_cs5_6) valid_cs5_7) valid_cs5_8) valid_cs5_9) valid_cs5_10) valid_cs5_11)
private theorem cover5 : ∀ e ∈ allExps 8 0, e ∈ (cs5).map Cert.m := by decide

private def vecs : Fin 6 → LP := ![v0,v1,v2,v3,v4,v5]
private def duals : Fin 6 → LP := ![f0,f1,f2,f3,f4,f5]

private theorem off (i j : Fin 6) (h : i ≠ j) : dot (duals i) (vecs j) = qzero := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem diag_ne (z : ℂ) (hz : Root z) (i : Fin 6) :
    qv z (dot (duals i) (vecs i)) ≠ 0 := by
  have h0 : z ≠ 0 := by intro h; simp [Root,h] at hz
  have h1 : 1+z ≠ 0 := by
    intro h
    have h' : z = -1 := by linear_combination h
    norm_num [Root,h'] at hz
  fin_cases i
  · change qv z (3,3) ≠ 0
    have h : (3 : ℂ) ≠ 0 := by norm_num
    convert mul_ne_zero h h1 using 1
    simp [qv]; ring
  · change qv z (0,-3) ≠ 0
    simpa [qv] using h0
  · change qv z (12,0) ≠ 0
    norm_num [qv]
  · change qv z (0,-12) ≠ 0
    simpa [qv] using h0
  · change qv z (-36,0) ≠ 0
    norm_num [qv]
  · change qv z (0,-12) ≠ 0
    simpa [qv] using h0

private theorem all_eigen (z : ℂ) (hz : Root z) (i : Fin 6) :
    sAct z (pval z (vecs i)) = z • pval z (vecs i) ∧
    tAct z (pval z (vecs i)) = z • pval z (vecs i) := by
  fin_cases i
  · exact eigen_of_checks z hz 0 4 v0 (by decide) (by decide) (by decide)
  · exact eigen_of_checks z hz 2 2 v1 (by decide) (by decide) (by decide)
  · exact eigen_of_checks z hz 2 4 v2 (by decide) (by decide) (by decide)
  · exact eigen_of_checks z hz 3 1 v3 (by decide) (by decide) (by decide)
  · exact eigen_of_checks z hz 5 1 v4 (by decide) (by decide) (by decide)
  · exact eigen_of_checks z hz 8 0 v5 (by decide) (by decide) (by decide)

private theorem all_ann (z : ℂ) (hz : Root z) (i : Fin 6) (p q : P)
    (hq : positive z q) : form z (duals i) (p*q) = 0 := by
  fin_cases i
  · exact ann_of_certs z hz 0 4 f0 cs0 (by decide) valid_cs0 cover0 p q hq
  · exact ann_of_certs z hz 2 2 f1 cs1 (by decide) valid_cs1 cover1 p q hq
  · exact ann_of_certs z hz 2 4 f2 cs2 (by decide) valid_cs2 cover2 p q hq
  · exact ann_of_certs z hz 3 1 f3 cs3 (by decide) valid_cs3 cover3 p q hq
  · exact ann_of_certs z hz 5 1 f4 cs4 (by decide) valid_cs4 cover4 p q hq
  · exact ann_of_certs z hz 8 0 f5 cs5 (by decide) valid_cs5 cover5 p q hq

/-- Six separating determinant eigenvectors and linear forms for the direct quotient. -/
theorem sep (z : ℂ) (hz : Root z) :
    ∃ (v : Fin 6 → P) (L : Fin 6 → P →ₗ[ℂ] ℂ),
      (∀ i, sAct z (v i) = z • v i ∧ tAct z (v i) = z • v i) ∧
      (∀ i j, L i (v j) = if i = j then 1 else 0) ∧
      ∀ i a b, positive z b → L i (a * b) = 0 := by
  refine ⟨fun i => pval z (vecs i),
    fun i => (qv z (dot (duals i) (vecs i)))⁻¹ • form z (duals i), all_eigen z hz, ?_, ?_⟩
  · intro i j
    simp only [LinearMap.smul_apply,smul_eq_mul,form_pval z hz]
    by_cases h : i=j
    · subst j
      simp [diag_ne z hz i]
    · simp [h,off i j h]
  · intro i a b hb
    simp [all_ann z hz i a b hb]

private lemma pval_bideg (z : ℂ) (a b : ℕ) (p : LP)
    (hp : ∀ t ∈ p, t.1.x0 + t.1.x1 = a ∧ t.1.y0 + t.1.y1 = b) :
    ∀ m ∈ (pval z p).support, m 0 + m 1 = a ∧ m 2 + m 3 = b := by
  induction p with
  | nil => intro m hm; simp [pval] at hm
  | cons t p ih =>
    rcases t with ⟨e, c⟩
    intro m hm
    have he := hp (e, c) (List.mem_cons_self ..)
    have hrest := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    simp only [pval] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · have hm' : m = ex e := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at h1
        by_contra hne
        simp [Ne.symm hne] at h1
      subst hm'
      simpa [ex, Finsupp.single_apply] using he
    · exact hrest m h2

/-- The six witness eigenvectors lie in the exact six bidegrees of `witness.txt`
and are each separated from the Hilbert ideal by a linear functional. -/
theorem sep_bideg (z : ℂ) (hz : Root z) :
    let degs : Fin 6 → ℕ × ℕ := ![(0,4), (2,2), (2,4), (3,1), (5,1), (8,0)]
    ∃ (v : Fin 6 → P) (L : Fin 6 → P →ₗ[ℂ] ℂ),
      (∀ i, ∀ m ∈ (v i).support, m 0 + m 1 = (degs i).1 ∧ m 2 + m 3 = (degs i).2) ∧
      (∀ i, sAct z (v i) = z • v i ∧ tAct z (v i) = z • v i) ∧
      (∀ i, L i (v i) = 1) ∧
      (∀ i a b, positive z b → L i (a * b) = 0) := by
  refine ⟨fun i => pval z (vecs i),
    fun i => (qv z (dot (duals i) (vecs i)))⁻¹ • form z (duals i), ?_, all_eigen z hz, ?_, ?_⟩
  · intro i
    apply pval_bideg z
    fin_cases i <;> decide
  · intro i
    simp [LinearMap.smul_apply, smul_eq_mul, form_pval z hz, diag_ne z hz i]
  · intro i a b hb
    simp [all_ann z hz i a b hb]

end Stump

#print axioms Stump.sep
#print axioms Stump.sep_bideg
