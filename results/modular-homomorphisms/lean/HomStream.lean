import HomTokenMacros
import HomBoundedExpr
import Mathlib.Tactic.DeriveFintype

namespace HomHardness.Stream
open HomBoundedExpr

inductive Cmd (u a : ℕ)
  | update (i : Fin u)
  | ask (i : Fin a) (q : Word)

def escape : Word → Word
  | [] => [false]
  | c :: cs => true :: c :: escape cs

@[simp] theorem escape_length (w : Word) : (escape w).length=2*w.length+1 := by
  induction w <;> simp_all [escape]; omega

def Cmd.encode : Cmd u a → Word
  | .update i => false :: unary i.val
  | .ask i q => true :: (unary i.val ++ escape q)

def encode (xs : List (Cmd u a)) : Word := xs.flatMap Cmd.encode

def Cmd.work : Cmd u a → ℕ
  | .update _ => 1
  | .ask _ q => q.length+1

def work (xs : List (Cmd u a)) : ℕ := (xs.map Cmd.work).sum

def Cmd.eval (updates : Fin u → S → S) (asks : Fin a → S → Val b → S)
    (values : Word → Val b) (s : S) : Cmd u a → S
  | .update i => updates i s
  | .ask i q => asks i s (values q)

def eval (updates : Fin u → S → S) (asks : Fin a → S → Val b → S)
    (values : Word → Val b) (s : S) (xs : List (Cmd u a)) : S :=
  xs.foldl (Cmd.eval updates asks values) s

def Valid (o : Word → Option ℕ) (values : Word → Val b) (xs : List (Cmd u a)) : Prop :=
  ∀ i q, Cmd.ask i q ∈ xs → o q=some (values q).val

inductive State (S : Type) (u a b M : ℕ)
  | ready (s : S)
  | scanU (s : S) (n : Fin (u+1))
  | scanA (s : S) (n : Fin (a+1))
  | read (s : S) (i : Fin a)
  | bit (s : S) (i : Fin a)
  | pushBit (s : S) (i : Fin a) (bit : Bool)
  | move (s : S) (i : Fin a)
  | moveBit (s : S) (i : Fin a) (bit : Bool)
  | ask (s : S) (i : Fin a)
  | reply (s : S) (i : Fin a) (n : Val b)
  | emitStart (n : Fin (M+1))
  | emit (n : Fin (M+1))
  | halt
  | fail
  deriving DecidableEq, Fintype

abbrev Tapes := Fin 3

def program (updates : Fin u → S → S) (asks : Fin a → S → Val b → S)
    (lookup : S → Fin (M+1)) : Program (State S u a b M) Tapes
  | .ready s => .pop 0 (.emitStart (lookup s)) (.scanU s 0) (.scanA s 0)
  | .scanU s n => .pop 0 .fail
      (if h : n.val<u then .ready (updates ⟨n.val,h⟩ s) else .fail)
      (if h : n.val<u then .scanU s ⟨n.val+1,by omega⟩ else .fail)
  | .scanA s n => .pop 0 .fail
      (if h : n.val<a then .read s ⟨n.val,h⟩ else .fail)
      (if h : n.val<a then .scanA s ⟨n.val+1,by omega⟩ else .fail)
  | .read s i => .pop 0 .fail (.move s i) (.bit s i)
  | .bit s i => .pop 0 .fail (.pushBit s i false) (.pushBit s i true)
  | .pushBit s i c => .push 1 c (.read s i)
  | .move s i => .pop 1 (.ask s i) (.moveBit s i false) (.moveBit s i true)
  | .moveBit s i c => .push 2 c (.move s i)
  | .ask s i => .ask 2 (.reply s i 0)
  | .reply s i n => .pop 2 .fail (.ready (asks i s n))
      (if h : n.val<b then .reply s i ⟨n.val+1,by omega⟩ else .fail)
  | .emitStart n => .push 2 false (.emit n)
  | .emit n => if h : 0<n.val then .push 2 true (.emit ⟨n.val-1,by omega⟩) else .halt 2
  | .halt | .fail => .halt 2

/-- Consume a bounded unary counter, leaving its suffix and all other tapes exactly. -/
theorem boundedParse_run {limit : ℕ} [DecidableEq T] (P : Program Q T) (o : Word → Option ℕ)
    (scan done : Fin (limit+1) → Q) (fail : Q) (src : T)
    (hp : ∀ c, P (scan c)=.pop src fail (done c)
      (if h:c.val<limit then scan ⟨c.val+1,by omega⟩ else fail))
    (n : ℕ) (c : Fin (limit+1)) (hc:c.val+n≤limit)
    (suffix : Word) (t : T→Word) (hw:t src=unary n++suffix)
    (f : ℕ) (out : Word)
    (hcont:P.run o f (done ⟨c.val+n,by omega⟩) (Function.update t src suffix)=some out) :
    P.run o (n+1+f) (scan c) t=some out := by
  induction n generalizing c t with
  | zero =>
    rw [show 0+1+f=f+1 by omega,Program.run,hp]
    simp only [unary,List.replicate_zero,List.nil_append,List.singleton_append] at hw
    dsimp only
    rw [hw]
    simpa using hcont
  | succ n ih =>
    have hlt:c.val<limit := by omega
    let c' : Fin (limit+1) := ⟨c.val+1,by omega⟩
    let t' := Function.update t src (unary n++suffix)
    have he : (⟨c'.val+n,by dsimp [c']; omega⟩:Fin (limit+1))=⟨c.val+(n+1),by omega⟩ := by
      apply Fin.ext; dsimp [c']; omega
    have hi:=ih c' (by dsimp [c']; omega) t' (by simp [t'])
      (by simpa only [he,t',Function.update_idem] using hcont)
    rw [show n+1+1+f=(n+1+f)+1 by omega,Program.run,hp]
    have hw':t src=true::(unary n++suffix) := by
      simpa [unary,List.replicate_succ,List.append_assoc] using hw
    dsimp only
    rw [hw']
    simpa only [if_true,dif_pos hlt] using hi

variable (updates : Fin u → S → S) (asks : Fin a → S → Val b → S)
  (lookup : S → Fin (M+1))

 theorem emit_run (o : Word→Option ℕ) (n : Fin (M+1)) (t : Tapes→Word) :
    (program updates asks lookup).run o (n.val+1) (.emit n) t =
      some (List.replicate n.val true++t 2) := by
  generalize hn:n.val=v
  induction v generalizing n t with
  | zero => simp [Program.run,program,hn]
  | succ v ih =>
    have hv:0<n.val := by omega
    rw [show (v+1)+1=(v+1)+1 by rfl,Program.run,program,dif_pos hv]
    have hh:(⟨n.val-1,by omega⟩:Fin (M+1)).val=v := by simp; omega
    simpa [List.replicate_succ',List.append_assoc] using ih ⟨n.val-1,by omega⟩
      (Function.update t 2 (true::t 2)) hh

theorem read_run (o : Word→Option ℕ) (s : S) (i : Fin a)
    (w suffix : Word) (t : Tapes→Word) (hw:t 0=escape w++suffix)
    (f : ℕ) (out : Word)
    (hcont:(program updates asks lookup).run o f (.move s i)
      (Function.update (Function.update t 0 suffix) 1 (w.reverse++t 1))=some out) :
    (program updates asks lookup).run o (3*w.length+1+f) (.read s i) t=some out := by
  induction w generalizing t with
  | nil =>
    have ht:Function.update (Function.update t 0 suffix) 1 (t 1)=Function.update t 0 suffix := by
      funext k; by_cases h:k=1
      · subst k; simp
      · simp [Function.update_of_ne h]
    rw [show 3*[].length+1+f=f+1 by simp; omega,Program.run,program]
    dsimp only
    rw [show t 0=false::suffix by simpa [escape] using hw]
    simpa only [Bool.false_eq_true,if_false,List.reverse_nil,List.nil_append,ht] using hcont
  | cons c cs ih =>
    let t':=Function.update (Function.update t 0 (escape cs++suffix)) 1 (c::t 1)
    have ht:Function.update (Function.update t' 0 suffix) 1 (cs.reverse++t' 1)=
      Function.update (Function.update t 0 suffix) 1 ((c::cs).reverse++t 1) := by
      funext k
      by_cases h:k=1
      · subst k; simp [t',List.reverse_cons,List.append_assoc]
      · by_cases h':k=0
        · subst k; simp
        · simp [t',Function.update_of_ne h,Function.update_of_ne h']
    have hi:=ih t' (by simp [t',Function.update_of_ne]) (by simpa only [ht] using hcont)
    rw [show 3*(c::cs).length+1+f=(3*cs.length+1+f)+1+1+1 by simp; omega,
      Program.run,program]
    dsimp only
    rw [show t 0=true::c::(escape cs++suffix) by simpa [escape] using hw]
    simp only [if_true]
    rw [Program.run,program]
    dsimp only
    simp only [Function.update_self]
    cases c <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      rw [Program.run,program] <;> simpa [t',Function.update_of_ne] using hi


theorem scanU_run (o : Word→Option ℕ) (s : S) (i : Fin u)
    (suffix : Word) (t : Tapes→Word) (hw:t 0=unary i.val++suffix)
    (f : ℕ) (out : Word)
    (hcont:(program updates asks lookup).run o f (.ready (updates i s))
      (Function.update t 0 suffix)=some out) :
    (program updates asks lookup).run o (i.val+1+f) (.scanU s 0) t=some out := by
  have h := boundedParse_run (program updates asks lookup) o
    (State.scanU s) (fun c => if h:c.val<u then State.ready (updates ⟨c.val,h⟩ s) else .fail)
    .fail 0 (by intro c; rfl) i.val 0 (by simp only [Fin.val_zero]; have := i.isLt; omega)
    suffix t hw f out (by simpa [i.isLt] using hcont)
  exact h

theorem scanA_run (o : Word→Option ℕ) (s : S) (i : Fin a)
    (suffix : Word) (t : Tapes→Word) (hw:t 0=unary i.val++suffix)
    (f : ℕ) (out : Word)
    (hcont:(program updates asks lookup).run o f (.read s i)
      (Function.update t 0 suffix)=some out) :
    (program updates asks lookup).run o (i.val+1+f) (.scanA s 0) t=some out := by
  exact boundedParse_run (program updates asks lookup) o
    (State.scanA s) (fun c => if h:c.val<a then State.read s ⟨c.val,h⟩ else .fail)
    .fail 0 (by intro c; rfl) i.val 0 (by simp only [Fin.val_zero]; have := i.isLt; omega)
    suffix t hw f out (by simpa [i.isLt] using hcont)

theorem reply_run (o : Word→Option ℕ) (s : S) (i : Fin a) (n : Val b)
    (t : Tapes→Word) (hw:t 2=unary n.val)
    (f : ℕ) (out : Word)
    (hcont:(program updates asks lookup).run o f (.ready (asks i s n))
      (Function.update t 2 [])=some out) :
    (program updates asks lookup).run o (n.val+1+f) (.reply s i 0) t=some out := by
  exact boundedParse_run (program updates asks lookup) o
    (State.reply s i) (fun c => State.ready (asks i s c))
    .fail 2 (by intro c; rfl) n.val 0 (by simp only [Fin.val_zero]; have := n.isLt; omega)
    [] t (by simpa using hw) f out (by simpa using hcont)

theorem update_run (o : Word→Option ℕ) (s : S) (i : Fin u)
    (suffix : Word) (t : Tapes→Word) (hw:t 0=Cmd.encode (a:=a) (.update i)++suffix)
    (f : ℕ) (out : Word)
    (hcont:(program updates asks lookup).run o f (.ready (updates i s))
      (Function.update t 0 suffix)=some out) :
    (program updates asks lookup).run o (i.val+2+f) (.ready s) t=some out := by
  have h := scanU_run updates asks lookup o s i suffix
    (Function.update t 0 (unary i.val++suffix)) (by simp) f out (by simpa using hcont)
  rw [show i.val+2+f=(i.val+1+f)+1 by omega,Program.run,program]
  dsimp only
  rw [show t 0=false::(unary i.val++suffix) by simpa [Cmd.encode] using hw]
  exact h

theorem ask_run (o : Word→Option ℕ) (s : S) (i : Fin a) (q : Word) (n : Val b)
    (suffix : Word) (t : Tapes→Word) (hw:t 0=Cmd.encode (u:=u) (.ask i q)++suffix)
    (h1:t 1=[]) (h2:t 2=[]) (ho:o q=some n.val)
    (f : ℕ) (out : Word)
    (hcont:(program updates asks lookup).run o f (.ready (asks i s n))
      (Function.update t 0 suffix)=some out) :
    (program updates asks lookup).run o (5*q.length+i.val+n.val+6+f) (.ready s) t=some out := by
  let t0:=Function.update t 0 suffix
  let tr:=Function.update t0 1 q.reverse
  let tq:=Function.update (Function.update tr 1 []) 2 q
  let tn:=Function.update tq 2 (unary n.val)
  have ht:Function.update tn 2 []=t0 := by
    funext k
    by_cases hk:k=2
    · subst k; simp [t0,h2]
    · by_cases hk':k=1
      · subst k; simp [tn,tq,tr,t0,h1]
      · simp [tn,tq,tr,Function.update_of_ne hk,Function.update_of_ne hk']
  have hr:=reply_run updates asks lookup o s i n tn (by simp [tn]) f out
    (by simpa only [ht] using hcont)
  have ha:(program updates asks lookup).run o (n.val+1+f+1) (.ask s i) tq=some out := by
    rw [Program.run,program]
    have hq:tq 2=q := by simp [tq]
    simp only [hq,ho,Option.bind_some]
    exact hr
  have hm: (program updates asks lookup).run o (2*q.length+1+(n.val+1+f+1))
      (.move s i) tr=some out := by
    have hh:= (program updates asks lookup).move_run o (.move s i)
      (.moveBit s i false) (.moveBit s i true) (.ask s i) 1 2 (by decide)
      rfl rfl rfl q.reverse tr (by simp [tr]) (n.val+1+f+1) out ?_
    · simpa using hh
    · simpa [tr,tq,t0,h2] using ha
  let ts:=Function.update t 0 (escape q++suffix)
  have hread: (program updates asks lookup).run o
      (3*q.length+1+(2*q.length+1+(n.val+1+f+1))) (.read s i) ts=some out := by
    exact read_run updates asks lookup o s i q suffix ts (by simp [ts])
      (2*q.length+1+(n.val+1+f+1)) out (by simpa [ts,tr,t0,h1] using hm)
  have hs:=scanA_run updates asks lookup o s i (escape q++suffix)
    (Function.update t 0 (unary i.val++(escape q++suffix))) (by simp)
    (3*q.length+1+(2*q.length+1+(n.val+1+f+1))) out (by simpa [ts] using hread)
  rw [show 5*q.length+i.val+n.val+6+f=
    (i.val+1+(3*q.length+1+(2*q.length+1+(n.val+1+f+1))))+1 by omega,
    Program.run,program]
  dsimp only
  rw [show t 0=true::(unary i.val++(escape q++suffix)) by
    simpa [Cmd.encode,List.append_assoc] using hw]
  exact hs


def fuel (values : Word→Val b) : S → List (Cmd u a) → ℕ
  | s, [] => (lookup s).val+3
  | s, .update i::xs => i.val+2+fuel values (updates i s) xs
  | s, .ask i q::xs => 5*q.length+i.val+(values q).val+6+fuel values (asks i s (values q)) xs

theorem run_correct (o : Word→Option ℕ) (values : Word→Val b)
    (xs : List (Cmd u a)) (s : S) (t : Tapes→Word) (hw:t 0=encode xs)
    (h1:t 1=[]) (h2:t 2=[]) (ho:Valid o values xs) :
    (program updates asks lookup).run o (fuel updates asks lookup values s xs) (.ready s) t=
      some (unary (lookup (eval updates asks values s xs)).val) := by
  induction xs generalizing s t with
  | nil =>
    simp only [fuel,eval,List.foldl_nil]
    rw [show (lookup s).val+3=((lookup s).val+1)+1+1 by omega,Program.run,program]
    dsimp only
    rw [show t 0=[] by simpa [encode] using hw]
    rw [Program.run,program]
    simpa [unary,h2] using emit_run updates asks lookup o (lookup s)
      (Function.update t 2 (false::t 2))
  | cons c cs ih =>
    have hv:Valid o values cs := fun i q h => ho i q (List.mem_cons_of_mem _ h)
    have hi:=ih (Cmd.eval updates asks values s c) (Function.update t 0 (encode cs))
      (by simp) (by simpa using h1) (by simpa using h2) hv
    cases c with
    | update i =>
      exact update_run updates asks lookup o s i (encode cs) t
        (by simpa [encode] using hw) _ _ hi
    | ask i q =>
      exact ask_run updates asks lookup o s i q (values q) (encode cs) t
        (by simpa [encode] using hw) h1 h2 (ho i q List.mem_cons_self) _ _ hi

theorem fuel_le_work (values : Word→Val b) (xs : List (Cmd u a)) (s : S) :
    fuel updates asks lookup values s xs ≤ (u+a+b+8)*work xs+M+3 := by
  induction xs generalizing s with
  | nil => simp only [fuel,work,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.zero_add]
           have := (lookup s).isLt; omega
  | cons c cs ih =>
    cases c with
    | update i =>
      have hi:=ih (updates i s)
      have hstep:i.val+2≤u+a+b+8 := by have := i.isLt; omega
      simp only [fuel,work,List.map_cons,List.sum_cons,Cmd.work,Nat.mul_add,Nat.mul_one]
      dsimp [work] at hi
      omega
    | ask i q =>
      have hi:=ih (asks i s (values q))
      have hcoef:5*q.length≤(u+a+b+8)*q.length :=
        Nat.mul_le_mul_right _ (by omega)
      have hstep:5*q.length+i.val+(values q).val+6≤(u+a+b+8)*(q.length+1) := by
        rw [Nat.mul_add,Nat.mul_one]
        have := i.isLt
        have := (values q).isLt
        omega
      simp only [fuel,work,List.map_cons,List.sum_cons,Cmd.work,Nat.mul_add]
      dsimp [work] at hi
      omega

theorem work_le_length (xs : List (Cmd u a)) : work xs≤(encode xs).length := by
  induction xs with
  | nil => simp [work,encode]
  | cons c cs ih =>
    have hc:Cmd.work c≤(Cmd.encode c).length := by
      cases c with
      | update i => simp [Cmd.work,Cmd.encode,unary]
      | ask i q => simp [Cmd.work,Cmd.encode,unary]; omega
    simp only [work,List.map_cons,List.sum_cons,encode,List.flatMap_cons,List.length_append] at *
    omega

theorem encode_length_le (xs : List (Cmd u a)) :
    (encode xs).length≤(u+a+3)*work xs := by
  induction xs with
  | nil => simp [work,encode]
  | cons c cs ih =>
    have hc:(Cmd.encode c).length≤(u+a+3)*Cmd.work c := by
      cases c with
      | update i => simp [Cmd.encode,Cmd.work,unary]; have := i.isLt; omega
      | ask i q =>
        have hcoef:2*q.length≤(u+a+3)*q.length := Nat.mul_le_mul_right _ (by omega)
        simp only [Cmd.encode,Cmd.work,List.length_cons,List.length_append,escape_length,
          unary,List.length_append,List.length_replicate,List.length_singleton,List.length_nil,Nat.mul_add,Nat.mul_one]
        have := i.isLt
        omega
    simp only [work,List.map_cons,List.sum_cons,encode,List.flatMap_cons,List.length_append,
      Nat.mul_add] at *
    omega

noncomputable def machine [Fintype S] (initial : S) : Machine :=
  (program updates asks lookup).lower (.ready initial) 0

theorem machine_execute [Fintype S] (o : Word→Option ℕ) (values : Word→Val b)
    (xs : List (Cmd u a)) (initial : S) (ho:Valid o values xs) :
    (machine updates asks lookup initial).execute o
      ((u+a+b+8)*(encode xs).length+M+3) (encode xs)=
      some (unary (lookup (eval updates asks values initial xs)).val) := by
  let t:Tapes→Word := Function.update (fun _=>[]) 0 (encode xs)
  have hr:=run_correct updates asks lookup o values xs initial t (by simp [t])
    (by simp [t]) (by simp [t]) ho
  have hbound:fuel updates asks lookup values initial xs≤(u+a+b+8)*(encode xs).length+M+3 := by
    have hf:=fuel_le_work updates asks lookup values xs initial
    have hw:=Nat.mul_le_mul_left (u+a+b+8) (work_le_length xs)
    omega
  have hr':=(program updates asks lookup).run_mono o _
    (((u+a+b+8)*(encode xs).length+M+3)-fuel updates asks lookup values initial xs)
    (.ready initial) t _ hr
  rw [Nat.add_sub_of_le hbound] at hr'
  have ht:t ∘ (indexAtZero (0:Tapes)).symm=Function.update (fun _=>[]) 0 (encode xs) := by
    rw [← update_relabel]
    simp [Function.comp_def]
  have hl:=(program updates asks lookup).lower_run (.ready initial) 0 o
    ((u+a+b+8)*(encode xs).length+M+3) (.ready initial) t
  rw [indexAtZero_apply,ht] at hl
  exact hl.trans hr'

end HomHardness.Stream
