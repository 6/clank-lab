import HomCommonInput

namespace HomHardness.CommonInput.TaggedPost

inductive State (k b M : ℕ)
  | tag (seen : Fin (k+1))
  | ask (i : Fin k)
  | parse (i : Fin k) (answer : Fin (b+1))
  | emitStart (answer : Fin (M+1))
  | emit (answer : Fin (M+1))
  | halt
  | fail
  deriving DecidableEq, Fintype

def program (lookup : Fin k → Fin (b+1) → Fin (M+1)) :
    Program (State k b M) (Fin 1)
  | .tag c => .pop 0 .fail
      (if h : c.val < k then .ask ⟨c.val,h⟩ else .fail)
      (if h : c.val < k then .tag ⟨c.val+1,by omega⟩ else .fail)
  | .ask i => .ask 0 (.parse i 0)
  | .parse i c => .pop 0 .fail (.emitStart (lookup i c))
      (if h : c.val < b then .parse i ⟨c.val+1,by omega⟩ else .fail)
  | .emitStart c => .push 0 false (.emit c)
  | .emit c => if h : c.val=0 then .halt 0 else
      .push 0 true (.emit ⟨c.val-1,by omega⟩)
  | .halt => .halt 0
  | .fail => .halt 0

theorem emit_run (lookup : Fin k → Fin (b+1) → Fin (M+1))
    (o : Word → Option ℕ) (n : ℕ) (hn : n<M+1) (t : Fin 1 → Word) :
    (program lookup).run o (n+1) (.emit ⟨n,hn⟩) t =
      some (List.replicate n true ++ t 0) := by
  induction n generalizing t with
  | zero => simp [Program.run,program]
  | succ n ih =>
    rw [show n+1+1=(n+1)+1 by omega,Program.run,program]
    simp only [Nat.add_eq_zero_iff,Nat.succ_ne_zero,false_and,↓reduceDIte]
    have he : n+1-1=n := by omega
    simp only [he]
    rw [ih (by omega)]
    simp [List.replicate_succ',List.append_assoc]

theorem emitStart_run (lookup : Fin k → Fin (b+1) → Fin (M+1))
    (o : Word → Option ℕ) (a : Fin (M+1)) (t : Fin 1 → Word) (ht : t 0=[]) :
    (program lookup).run o (a.val+2) (.emitStart a) t=some (unary a.val) := by
  rw [show a.val+2=(a.val+1)+1 by omega,Program.run,program]
  dsimp only
  rw [emit_run lookup o a.val a.isLt]
  simp [unary,ht]

theorem parse_run (lookup : Fin k → Fin (b+1) → Fin (M+1))
    (o : Word → Option ℕ) (i : Fin k) (n c : ℕ) (hcn : c+n≤b)
    (t : Fin 1 → Word) (ht : t 0=unary n) :
    (program lookup).run o (n+1+(lookup i ⟨c+n,by omega⟩).val+2)
      (.parse i ⟨c,by omega⟩) t =
      some (unary (lookup i ⟨c+n,by omega⟩).val) := by
  induction n generalizing c t with
  | zero =>
    rw [show 0+1+(lookup i ⟨c+0,by omega⟩).val+2 =
      ((lookup i ⟨c+0,by omega⟩).val+2)+1 by omega,Program.run,program]
    dsimp only
    rw [ht]
    simp only [unary,List.replicate_zero,List.nil_append,List.singleton_append,
      Bool.false_eq_true,↓reduceIte]
    apply emitStart_run
    simp
  | succ n ih =>
    rw [show n+1+1+(lookup i ⟨c+(n+1),by omega⟩).val+2 =
      (n+1+(lookup i ⟨c+(n+1),by omega⟩).val+2)+1 by omega,Program.run,program]
    dsimp only
    rw [ht]
    simp only [unary,List.replicate_succ,List.cons_append,↓reduceIte]
    rw [dif_pos (show c<b by omega)]
    have hc : c+1+n=c+(n+1) := by omega
    simpa only [hc] using ih (c+1) (by omega)
      (Function.update t 0 (unary n)) (by simp)

theorem tag_run (lookup : Fin k → Fin (b+1) → Fin (M+1))
    (o : Word → Option ℕ) (r c : ℕ) (hcr : c+r<k)
    (w : Word) (t : Fin 1 → Word) (ht : t 0=unary r++w)
    (f : ℕ) (out : Word)
    (hcont : (program lookup).run o f (.ask ⟨c+r,hcr⟩)
      (Function.update t 0 w)=some out) :
    (program lookup).run o (r+1+f) (.tag ⟨c,by omega⟩) t=some out := by
  induction r generalizing c t with
  | zero =>
    rw [show 0+1+f=f+1 by omega,Program.run,program]
    dsimp only
    rw [ht]
    simp only [unary,List.replicate_zero,List.nil_append,List.singleton_append,
      Bool.false_eq_true,↓reduceIte]
    rw [dif_pos (by omega)]
    simpa only [Nat.add_zero] using hcont
  | succ r ih =>
    rw [show r+1+1+f=(r+1+f)+1 by omega,Program.run,program]
    dsimp only
    rw [ht]
    simp only [unary,List.replicate_succ,List.cons_append,↓reduceIte]
    rw [dif_pos (by omega)]
    apply ih (c+1) (by omega) (Function.update t 0 (unary r++w)) (by simp)
    have hc : c+1+r=c+(r+1) := by omega
    simpa only [Function.update_idem,hc] using hcont

noncomputable def machine (lookup : Fin k → Fin (b+1) → Fin (M+1)) : Machine :=
  (program lookup).lower (.tag 0) 0

theorem machine_execute (lookup : Fin k → Fin (b+1) → Fin (M+1))
    (o : Word → Option ℕ) (i : Fin k) (w : Word)
    (n : Fin (b+1)) (ho : o w=some n.val) :
    (machine lookup).execute o (k+b+M+5) (query i.val w) =
      some (unary (lookup i n).val) := by
  let t : Fin 1 → Word := fun _ => query i.val w
  let u := Function.update t 0 w
  let v := Function.update u 0 (unary n.val)
  have hp := parse_run lookup o i n.val 0 (by omega) v (by simp [v])
  have hp' : (program lookup).run o (n.val+(lookup i n).val+3)
      (.parse i 0) v=some (unary (lookup i n).val) := by
    simp only [Nat.zero_add, Fin.eta] at hp
    have he : n.val+1+(lookup i n).val+2=n.val+(lookup i n).val+3 := by omega
    rw [he] at hp
    exact hp
  have ha : (program lookup).run o (n.val+(lookup i n).val+4)
      (.ask i) u=some (unary (lookup i n).val) := by
    rw [show n.val+(lookup i n).val+4=(n.val+(lookup i n).val+3)+1 by omega,
      Program.run,program]
    simp only [show u 0=w by simp [u],ho,Option.bind_some]
    exact hp'
  have hr := tag_run lookup o i.val 0 (by omega) w t (by rfl)
    (n.val+(lookup i n).val+4) (unary (lookup i n).val) (by simpa [u] using ha)
  have hr' : (program lookup).run o (i.val+n.val+(lookup i n).val+5)
      (.tag 0) t=some (unary (lookup i n).val) := by
    have he : i.val+1+(n.val+(lookup i n).val+4)=
      i.val+n.val+(lookup i n).val+5 := by omega
    rw [he] at hr
    exact hr
  have hb : i.val+n.val+(lookup i n).val+5≤k+b+M+5 := by
    have := i.isLt
    have := n.isLt
    have := (lookup i n).isLt
    omega
  have hpad := (program lookup).run_mono o _ ((k+b+M+5)-
    (i.val+n.val+(lookup i n).val+5)) _ t _ hr'
  rw [Nat.add_sub_of_le hb] at hpad
  have ht : t ∘ (indexAtZero (0 : Fin 1)).symm =
      Function.update (fun _ => []) 0 (query i.val w) := by
    funext j
    have hj : j=0 := Fin.eq_zero j
    subst j
    simp [t]
  have hl := (program lookup).lower_run (.tag 0) (0 : Fin 1) o
    (k+b+M+5) (.tag 0) t
  rw [indexAtZero_apply,ht] at hl
  exact hl.trans hpad

end HomHardness.CommonInput.TaggedPost

namespace HomHardness.CommonInput

/-- A literal bounded unary-tag parser, one untagged ask on the original
tail, and finite return lookup. Constant fuel depends on the fixed family. -/
theorem polyTuringLe_taggedPost (A : CountingProblem) (B : Fin k → CountingProblem)
    (hA : Function.Injective A.encode)
    (f : ∀ i, (B i).Input → A.Input)
    (he : ∀ i x, A.encode (f i x)=(B i).encode x)
    (values : ∀ i, (B i).Input → Fin (b+1))
    (hv : ∀ i x, A.value (f i x)=(values i x).val)
    (lookup : Fin k → Fin (b+1) → Fin (M+1))
    (hlookup : ∀ i x, (lookup i (values i x)).val=(B i).value x) :
    PolyTuringLe (taggedFamily B) A := by
  refine ⟨givesAnswers_of_injective A hA,TaggedPost.machine lookup,k+b+M+5,0,?_⟩
  intro x
  simp only [pow_zero,mul_one]
  change (TaggedPost.machine lookup).execute (standardOracle A) (k+b+M+5)
    (query x.1.val ((B x.1).encode x.2))=some (unary ((B x.1).value x.2))
  rw [← hlookup x.1 x.2]
  apply TaggedPost.machine_execute
  exact (givesAnswers_of_injective A hA _ _).mpr
    ⟨f x.1 x.2,he x.1 x.2,hv x.1 x.2⟩

end HomHardness.CommonInput
