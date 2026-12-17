import Residual
import Square
import Mathlib.Analysis.Complex.Basic

namespace Width
open Matrix Moments
variable {K : Type} [Field K] {n : ℕ}

def Generic (K : Type) [Field K] (n : ℕ) :=
  ∀ p : Poly K, Noncentral n p →
    ∃ (D : Mat K n) (k : Nat), InImage p D ∧ 2 ≤ k ∧ k ≤ n ∧ Blocks D k ∧
      (k = 2 → Binary K n) ∧ (∀ T : Mat K n, Span p T → tr D = 0 → tr T = 0)
def Orbit (K : Type) [Field K] (n : ℕ) :=
  ∀ (D T : Mat K n) k, 2 ≤ k → Blocks D k → (tr D = 0 → tr T = 0) →
    Lin (Similar D) (if k = 2 then 4 else 3) T
def Small (K : Type) [Field K] (n : ℕ) :=
  ∀ (p : Poly K) (D T : Mat K n), n < 8 → InImage p D → Blocks D 2 →
    (tr D = 0 → tr T = 0) → Span p T → Can p T (if n = 2 then 2 else 3)

private lemma tr_eq (A : Mat K n) : tr A = trace (Matrix.of A) := by
  rw [tr, sum_eq_finset]
  rfl

private lemma mul_eq (A B : Mat K n) :
    Matrix.of (prod A B) = Matrix.of A * Matrix.of B := by simp [prod_eq_mul]
private lemma scalar_eq (c : K) :
    Matrix.of (scalar (n:=n) c) = c • (1 : M K n) := by
  ext i j
  simp [scalar, Width.diag, Matrix.one_apply]

lemma balanced {D : Mat K n} {k : ℕ} (hk : 2 ≤ k) (bl : Blocks D k)
    {c : K} (h : prod D D = scalar c) : tr D = 0 ∧ k = 2 ∧ c ≠ 0 := by
  obtain ⟨d,v,b,hd,_,inj,cnt,P,Q,pq,qp,rfl⟩ := bl
  let U := Matrix.of P
  let V := Matrix.of Q
  let L := diagonal (fun i => v (b i))
  have vu : V*U = 1 := by
    unfold V U
    rw [← mul_eq,qp,scalar_eq,one_smul]
  have eq : Matrix.of (prod (prod P (Width.diag fun i => v (b i))) Q) = U*L*V := by
    rw [mul_eq, mul_eq]
    rfl
  have sq := congrArg Matrix.of h
  rw [mul_eq,eq,scalar_eq] at sq
  have lsq : L*L = c • (1 : M K n) := by
    have t := congrArg (fun A => V*A*U) sq
    change V*(U*L*V*(U*L*V))*U = V*(c • (1 : M K n))*U at t
    simp only [← mul_assoc,vu,one_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one] at t
    rw [mul_assoc _ V U, vu,mul_one,mul_assoc _ V U,vu,mul_one] at t
    exact t
  have vsq (i : Fin k) : v i ^ 2 = c := by
    have ex : ∃ j, b j = i := by
      by_contra! bad
      have q := cnt i
      rw [List.filter_eq_nil_iff.mpr (by intro j _; simp [bad j])] at q
      simp at q
      omega
    obtain ⟨j,e⟩ := ex
    unfold L at lsq
    rw [diagonal_mul_diagonal] at lsq
    have t := congrArg (fun A => A j j) lsq
    simpa [e, pow_two] using t
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have sign : v j = - v i :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp ((vsq j).trans (vsq i).symm)).resolve_left
      (fun t => ij (inj _ _ t.symm))
  have two (a : Fin k) : a = i ∨ a = j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((vsq a).trans (vsq i).symm) with e|e
    · exact .inl (inj _ _ e)
    · exact .inr (inj _ _ (e.trans sign.symm))
  constructor
  · rw [tr_eq,eq, trace_mul_cycle,vu,one_mul]
    unfold L
    rw [trace_diagonal, ← Fin.sum_ofFn, List.ofFn_eq_map]
    have f : (fun a => v (b a)) = fun a => if b a = i then v i else v j := by
      funext a
      rcases two (b a) with h | h <;> simp [h,ij.symm]
    have other : (fun a => decide (¬ b a = i)) = (fun a => b a == j) := by
      funext a
      rcases two (b a) with h | h <;> simp [h,ij,ij.symm]
    rw [f,List.sum_map_ite,other, List.map_const', List.map_const',List.sum_replicate,
      List.sum_replicate, cnt j]
    have first : (fun a => decide (b a = i)) = (fun a => b a == i) := by
      funext a
      by_cases b0 : b a = i <;> simp [b0]
    rw [first,cnt i,sign,smul_neg,add_neg_cancel]
  · refine ⟨?_, fun hc => ?_⟩
    · by_contra bad
      rcases two ⟨2,by omega⟩ with r|r <;> simp [i,j] at r

    · have vi := (vsq i).trans hc
      have vj := (vsq j).trans hc
      exact ij (inj _ _ ((sq_eq_zero_iff.mp vi).trans (sq_eq_zero_iff.mp vj).symm))

private lemma singlespan {p : Poly K} {A : Mat K n} (h : InImage p A) : Span p A := by
  refine ⟨1,fun _ => A,fun _ => 1,fun _ => h, ?_⟩
  intro i j
  simp [sum_eq_finset]

lemma gc {g : Poly K} (gen : Generic K n) (nc : Noncentral n g)
    (sq : ∀ A : Mat K n, InImage g A → ∃ c, prod A A = scalar c) :
    (∀ A : Mat K n, InImage g A → tr A = 0) ∧ ∃ d, n = 2*d := by
  obtain ⟨D,k,u,hk,_,bl,_,ht⟩ := gen g nc
  obtain ⟨_,e⟩ := sq D u
  obtain ⟨z,rfl,_⟩ := balanced hk bl e
  obtain ⟨d,_,_,_,hd,_⟩ := bl
  exact ⟨fun _ a => ht _ (singlespan a) z, d, hd⟩

/-- The nonidentity clause of Binary follows already from Generic. -/
lemma square_witness {g : Poly K} (gen : Generic K n) (nc : Noncentral n g) :
    ∃ A : Mat K n, InImage g A ∧ prod A A ≠ scalar 0 := by
  obtain ⟨D,k,u,hk,_,bl,_⟩ := gen g nc
  exact ⟨D,u,fun e => (balanced hk bl e).2.2 rfl⟩

def shift (g : Poly K) := Poly.add (.const 1) g

lemma shift_formula (g : Poly K) (x : Subst K n) :
    Matrix.of (eval x (shift g)) = 1 + Matrix.of (eval x g) := by
  change Matrix.of (scalar 1) + Matrix.of (eval x g) = _
  rw [scalar_eq, one_smul]

lemma shift_nc {g : Poly K} (nc : Noncentral n g) : Noncentral n (shift g) := by
  obtain ⟨_,⟨x,rfl⟩,bad⟩ := nc
  refine ⟨_,⟨x,rfl⟩,?_⟩
  rintro ⟨c,e⟩
  have t := congrArg Matrix.of e
  rw [shift_formula,scalar_eq] at t
  apply bad
  refine ⟨c-1,Matrix.of.injective ?_⟩
  rw [scalar_eq,sub_smul,one_smul,← t,add_comm,add_sub_cancel_right]

private def Term (X : M K n) := trace X = 0 ∧ ∃ a : K, X*X = a • (1 : M K n)
private def Shifted (A : M K n) := ∃ c : K, ∃ X : M K n, Term X ∧ A = c • (1 : M K n) + X

private lemma scale {g : Poly K} (z : ∀ A : Mat K n, InImage g A → tr A = 0)
    (sq : ∀ A : Mat K n, InImage g A → ∃ c, prod A A = scalar c)
    {p : Poly K} (hp : ∀ x : Subst K n, ∃ (a : K) (y : Subst K n),
      Matrix.of (eval x p) = a • (1 : M K n) + Matrix.of (eval y g))
    {A : Mat K n} (hA : InImage p A) (c : K) : Shifted (c • Matrix.of A) := by
  obtain ⟨w,rfl⟩ := hA
  obtain ⟨s,x,hx⟩ := hp w
  have h : InImage g (eval x g) := ⟨x,rfl⟩
  have a := z _ h
  obtain ⟨b,eq⟩ := sq _ h
  have t := congrArg Matrix.of eq
  rw [mul_eq,scalar_eq] at t
  refine ⟨c*s,c • Matrix.of (eval x g),⟨?_,c * (c*b),?_⟩,?_⟩
  · rw [trace_smul,← tr_eq,a,smul_zero]
  · rw [Matrix.smul_mul,Matrix.mul_smul,t,smul_smul,smul_smul,mul_assoc]
  · rw [hx,smul_add,smul_smul]

private lemma pad {p : Poly K} {T : M K n} (h : Can p T 3)
    (all : ∀ A : Mat K n, InImage p A → ∀ c : K, Shifted (c • Matrix.of A)) :
    ∃ U V W : M K n, Shifted U ∧ Shifted V ∧ Shifted W ∧ T = U + V + W := by
  have s : Shifted (0 : M K n) := by
    refine ⟨0,0,⟨by simp,0,by simp⟩,by simp⟩
  obtain ⟨r,hr,A,c,hA,e⟩ := h
  have u (i : Fin r) := all _ (hA i) (c i)
  have rc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases rc with rfl | rfl | rfl | rfl
  · refine ⟨_,_,_,s,s,s,?_⟩
    ext i j
    simpa [sum] using e i j
  · refine ⟨_,_,_,u 0,s,s,?_⟩
    ext i j
    simpa [sum,List.ofFn_succ] using e i j
  · refine ⟨_,_,_,u 0,u 1,s,?_⟩
    ext i j
    simpa [sum,List.ofFn_succ] using e i j
  · refine ⟨_,_,_,u 0,u 1,u 2,?_⟩
    ext i j
    simpa [sum,List.ofFn_succ] using e i j

variable [CharZero K]
private lemma extract {T : M K n} (hn : 0 < n) (ht : trace T = 0)
    (h : ∃ U V W : M K n, Shifted U ∧ Shifted V ∧ Shifted W ∧ T = U + V + W) :
    ∃ X Y Z : M K n, Term X ∧ Term Y ∧ Term Z ∧ T = X + Y + Z := by
  obtain ⟨_,_,_,⟨a,X,tx,rfl⟩,⟨b,Y,ty,rfl⟩,⟨c,Z,tz,rfl⟩,rfl⟩ := h
  refine ⟨X,Y,Z,tx,ty,tz,?_⟩
  rw [add_add_add_comm (a • _) X,add_add_add_comm,← add_smul,← add_smul] at ht ⊢
  simp only [trace_add, tx.1,ty.1,tz.1,add_zero,trace_smul,trace_one,
    Fintype.card_fin,smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (Nat.cast_ne_zero.mpr hn.ne'), zero_smul,zero_add]

/-- The obstruction applies also to a variable scalar summand or none. -/
theorem shifted_obstruction {g p : Poly K} (hn : 8 ≤ n)
    (z : ∀ A : Mat K n, InImage g A → tr A = 0)
    (sq : ∀ A : Mat K n, InImage g A → ∃ c, prod A A = scalar c)
    (hp : ∀ x : Subst K n, ∃ (a : K) (y : Subst K n),
      Matrix.of (eval x p) = a • (1 : M K n) + Matrix.of (eval y g)) :
    ∃ T : Mat K n, tr T = 0 ∧ ¬ Can p T 3 := by
  let i : Fin n := ⟨0,by omega⟩
  let E : M K n := single i i 1
  let T : M K n := 1 - (n:K) • E
  have te : trace E = 1 := trace_single_eq_same i 1
  have ht : trace T = 0 := by simp [T,trace_sub,trace_smul,te]
  refine ⟨T,(tr_eq _).trans ht,?_⟩
  · intro can
    obtain ⟨X,Y,Z,⟨tx,a,xx⟩,⟨ty,b,yy⟩,⟨tz,c,zz⟩,e⟩ :=
      extract (by omega) ht (pad can (fun _ => scale z sq hp))
    exfalso
    apply Residual.noThree (E := E) (z := X i i) (by omega) xx tx yy ty zz tz _ te _ _ e
    · simp [E,single_mul_single_same]
    · simp [E,single_mul_mul_single,smul_single]
    · simp [E,trace_single_mul]

theorem residual (gen : Generic K n) (orb : Orbit K n) (hn : 8 ≤ n) (bin : Binary K n) :
    ∃ (p : Poly K) (T : Mat K n), (∀ A : Mat K n, Span p A) ∧ tr T = 0 ∧
      (Can p T 3 → ∃ m : K → Nat, Counts m n) := by
  obtain ⟨g,nc,sq,_⟩ := bin
  have z := (gc gen nc sq).1
  obtain ⟨T,ht,bad⟩ := shifted_obstruction (p := shift g) hn z sq
    (fun x => ⟨1,x,by rw [shift_formula,one_smul]⟩)
  refine ⟨shift g,T,?_,ht,fun can => (bad can).elim⟩
  · intro A
    obtain ⟨D,k,hd,hk,_,bl,_⟩ := gen _ (shift_nc nc)
    have t : tr D ≠ 0 := by
      obtain ⟨x,rfl⟩ := hd
      have zx := z _ (show InImage g (eval x g) from ⟨x,rfl⟩)
      rw [tr_eq,shift_formula,trace_add,← tr_eq,zx,add_zero,trace_one,Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨B,c,hb,e⟩ := orb D A k hk bl (fun f => (t f).elim)
    exact ⟨_,B,c,fun i => conjugate _ D _ hd (hb i),e⟩

omit [CharZero K] in
theorem even_of_binary (gen : Generic K n) (bin : Binary K n) : ∃ d, n = 2*d := by
  obtain ⟨_,nc,sq,_⟩ := bin
  exact (gc gen nc sq).2

theorem classification (n : ℕ) (hn : 2 ≤ n) (gen : Generic ℂ n) (orb : Orbit ℂ n)
    (sm : Small ℂ n) (ops : TraceOps ℂ n) : Claim ℂ n :=
  main_of_inputs ⟨hn,scalarLine,gen,conjugate,orb,sm,square_nilpotent,
    Moments.traceGraph ops,residual gen orb⟩

def Uniform (h : ℕ) := ∀ n, 2 ≤ n → Upper ℂ n h

theorem uniform_four (all : ∀ n, 2 ≤ n → Claim ℂ n) (ten : Binary ℂ 10) :
    Uniform 4 ∧ ¬ Uniform 3 := by
  constructor
  · intro n hn p T hs
    have raise (h : ℕ) (le : h ≤ 4) (e : Exact ℂ n h) : Can p T 4 := by
      obtain ⟨r,hr,u⟩ := e.1 p T hs
      exact ⟨r, hr.trans le, u⟩
    obtain ⟨two,three,four⟩ := all n hn
    by_cases e : n = 2
    · exact raise 2 (by decide) (two e)
    by_cases b : 8 ≤ n ∧ Binary ℂ n
    · exact raise 4 le_rfl (four b.1 b.2)
    exact raise 3 (by decide) (three (by omega) b)
  · intro h
    exact ((all 10 (by decide)).2.2 (by decide) ten).2 (h 10 (by decide))

-- Uniform sharpness bypasses Small and TraceOps entirely.
theorem uniform_direct (gen : ∀ n, 2 ≤ n → Generic ℂ n)
    (orb : ∀ n, 2 ≤ n → Orbit ℂ n) (ten : Binary ℂ 10) :
    Uniform 4 ∧ ¬ Uniform 3 := by
  constructor
  · intro n hn p T hs
    by_cases nc : Noncentral n p
    · obtain ⟨D,k,hd,hk,_,bl,_,ht⟩ := gen n hn p nc
      obtain ⟨A,c,u,e⟩ := orb n hn D T k hk bl (ht T hs)
      refine ⟨if k = 2 then 4 else 3, ?_, A,c, fun i => conjugate p D _ hd (u i),e⟩
      split <;> decide
    obtain ⟨r,hr,h⟩ := scalarLine p nc T hs
    exact ⟨r,by omega,h⟩
  · intro h
    obtain ⟨p,T,sp,_,bad⟩ := residual (gen 10 (by decide)) (orb 10 (by decide))
      (by decide) ten
    obtain ⟨m,hm⟩ := bad (h 10 (by decide) p T (sp T))
    exact impossible_counts (by decide : 8 ≤ 10) m hm

#print axioms residual
#print axioms classification
#print axioms uniform_four
#print axioms uniform_direct
end Width
