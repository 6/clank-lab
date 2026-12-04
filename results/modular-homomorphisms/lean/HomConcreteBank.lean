import HomNestedCleanup
import HomEnumerationLeaf

namespace HomHardness.Blocks.CounterScan.BankFold
open Function QueryLeaf HomDigitLabels HomDigitLabels.CopyTable

abbrev Outer (b : ℕ) := Fin 5 ⊕ (Fin b ⊕ Unit)
abbrev T (b : ℕ) := QueryLeaf.Tape b (Outer b)
def saved {b} : Outer b := .inl 0
def vertex {b} : Outer b := .inl 1
def bad {b} : Outer b := .inl 2
def rem {b} : Outer b := .inl 3
def acc {b} : Outer b := .inl 4
def pending {b} (i : Fin b) : Outer b := .inr (.inl i)
def temp {b} : Outer b := .inr (.inr ())

def coord {b} (i : Fin b) : CopyTable.T b := .inl (.inl (.boundary i))
def core {b} (c : Fin b → Word) : Store (CopyTable.T b)
  | .inl (.inl (.boundary i)) => c i
  | _ => []
def name {b} : Control b → T b
  | .master => .inr vertex | .tmp => .inr temp
  | .pending i => .inr (pending i) | .coordinate i => .inl (coord i)

theorem name_injective {b} : Injective (@name b) := by
  intro q r h; cases q <;> cases r <;> simp_all [name,vertex,temp,pending,coord]

theorem core_ones {b} (u : Fin b → ℕ) :
    core (fun i=>Physical.ones (u i))=σ u [] [] 0 [] 0 := by
  funext q; rcases q with (q|q)|q <;> cases q <;>
    rfl

theorem core_update {b} (c : Fin b → Word) (i : Fin b) (w : Word) :
    update (core c) (coord i) w=core (update c i w) := by
  funext q; rcases q with (q|q)|q <;> cases q <;>
    simp [core,coord,Function.update_apply]

/-- Metadata constraints leave pending counters and the reusable scratch free. -/
def Meta {b} (word : Word) (n : ℕ) (f : Store (Outer b)) : Prop :=
  f saved=word ∧ f vertex=Physical.ones n ∧ f bad=[] ∧ f rem=[]

def Inv {b} (word : Word) (n p : ℕ) (s : Store (T b)) : Prop :=
  ∃ c f a,a<p ∧ Meta word n f ∧ f acc=unary a ∧ s=frame (core c) f

def read {b} (s : Store (T b)) : ℕ := (s (.inr acc)).length-1

variable {b : ℕ}
theorem meta_pending (word : Word) (n : ℕ) (f : Store (Outer b))
    (h : Meta word n f) (i : Fin b) (w : Word) :
    Meta word n (update f (pending i) w) := by
  simpa [Meta,saved,vertex,bad,rem,pending,Function.update_apply] using h

theorem meta_acc (word : Word) (n : ℕ) (f : Store (Outer b))
    (h : Meta word n f) (w : Word) : Meta word n (update f acc w) := by
  simpa [Meta,saved,vertex,bad,rem,acc,Function.update_apply] using h

theorem inv_pending (word : Word) (n p : ℕ) (i : Fin b) (s : Store (T b)) (w : Word)
    (h : Inv word n p s) : Inv word n p (update s (name (.pending i)) w) := by
  obtain ⟨c,f,a,ha,hf,hacc,rfl⟩ := h
  refine ⟨c,update f (pending i) w,a,ha,meta_pending word n f hf i w,?_,?_⟩
  · simpa [acc,pending] using hacc
  · exact frame_update_right _ _ _ _

theorem inv_coordinate (word : Word) (n p : ℕ) (i : Fin b) (s : Store (T b)) (w : Word)
    (h : Inv word n p s) : Inv word n p (update s (name (.coordinate i)) w) := by
  obtain ⟨c,f,a,ha,hf,hacc,rfl⟩ := h
  refine ⟨update c i w,f,a,ha,hf,hacc,?_⟩
  rw [show name (.coordinate i)=.inl (coord i) from rfl,frame_update,core_update]

theorem read_pending (i : Fin b) (s : Store (T b)) (w : Word) :
    read (update s (name (.pending i)) w)=read s := by simp [read,name,acc,pending]
theorem read_coordinate (i : Fin b) (s : Store (T b)) (w : Word) :
    read (update s (name (.coordinate i)) w)=read s := by simp [read,name]

theorem read_frame (u : Fin b → ℕ) (f : Store (Outer b)) (a : ℕ)
    (ha : f acc=unary a) : read (frame (σ u [] [] 0 [] 0) f)=a := by
  simp [read,frame,ha,unary]

/-- Concrete protected finite-bank layer. The sole remaining premise is the
actual physical leaf execution on its normalized frame. -/
theorem concrete_fold {X : Type} {o : Word → Option ℕ} (pairs : List X)
    (n p C : ℕ) (word : Word) (callback : (Fin b → X) → Block (T b))
    (effect : (Fin b → ℕ) → (Fin b → X) → ℕ → ℕ)
    (heffect : ∀ u r a,a<p→effect u r a<p)
    (hleaf : ∀ (u : Fin b → ℕ),(∀ i,u i<n)→∀ r (f : Store (Outer b)) a,
      a<p→Meta word n f→f acc=unary a→
      ∃ k≤C,Executes o (callback r) (frame (σ u [] [] 0 [] 0) f) k
        (frame (σ u [] [] 0 [] 0) (update f acc (unary (effect u r a)))))
    (f : Store (Outer b)) (a : ℕ) (ha : a<p) (hf : Meta word n f)
    (hacc : f acc=unary a) (hp : ∀ i,f (pending i)=[]) (ht : f temp=[]) :
    ∃ k≤nestedBudget pairs n C b+b*(2*n+1)+1,∃ t,
      Executes o (nestedCleared pairs b name callback)
        (frame (σ (fun _=>0) [] [] 0 [] 0) f) k t ∧
      Inv word n p t ∧ t (name .master)=Physical.ones n ∧ t (name .tmp)=[] ∧
      (∀ i,t (name (.pending i))=[]) ∧ (∀ i,t (name (.coordinate i))=[]) ∧
      read t=nestedEffect pairs n b effect a := by
  let s := frame (σ (fun _ : Fin b=>0) [] [] 0 [] 0) f
  have hIs : Inv word n p s :=
    ⟨fun _=>[],f,a,ha,hf,hacc,by dsimp only [s]; rw [←core_ones]; rfl⟩
  have hRs : Ready n name s := ⟨hf.2.1,ht,hp,fun _=>⟨0,by omega,rfl⟩⟩
  have hcb : ∀ (u : Fin b → ℕ) (r : Fin b → X) (s : Store (T b)),
      Inv word n p s→s (name .master)=List.replicate n true→s (name .tmp)=[]→
      (∀ i,u i<n)→(∀ i,s (name (.coordinate i))=List.replicate (u i) true)→
      ∃ k≤C,∃ t,Executes o (callback r) s k t ∧ Inv word n p t ∧
        (∀ q,t (name q)=s (name q)) ∧ read t=effect u r (read s) := by
    intro u r s hI _ _ hu hc
    obtain ⟨c,z,d,hd,hz,hzacc,rfl⟩ := hI
    have hc' : c=fun i=>Physical.ones (u i) := by
      funext i; exact hc i
    subst c
    rw [core_ones] at *
    obtain ⟨k,hk,he⟩ := hleaf u hu r z d hd hz hzacc
    refine ⟨k,hk,_,he,?_,?_,?_⟩
    · refine ⟨fun i=>Physical.ones (u i),update z acc (unary (effect u r d)),
        effect u r d,heffect u r d hd,meta_acc word n z hz _,by simp,?_⟩
      rw [core_ones]
    · intro q; cases q <;> simp [frame,name,vertex,temp,pending,acc]
    · rw [read_frame u z d hzacc]
      exact read_frame u _ _ (by simp)
  obtain ⟨k,hk,t,he,hI,hm,hw,hpend,hcoord,hr⟩ := nested_fold_cleared b pairs n C name
    name_injective callback (Inv word n p) read (inv_pending word n p)
    (inv_coordinate word n p) read_pending read_coordinate effect hcb s hIs hRs
  rw [read_frame (fun _=>0) f a hacc] at hr
  exact ⟨k,hk,t,he,hI,hm,hw,hpend,hcoord,hr⟩


/-- Complete normal form: the outer layer receives exactly its initial store,
with only the bounded digit register replaced. -/
theorem final_frame (word : Word) (n p : ℕ) (f : Store (Outer b))
    (hf : Meta word n f) (hp : ∀ i,f (pending i)=[]) (ht : f temp=[])
    (t : Store (T b)) (hI : Inv word n p t)
    (hw : t (name .tmp)=[]) (hpend : ∀ i,t (name (.pending i))=[])
    (hcoord : ∀ i,t (name (.coordinate i))=[]) :
    t=frame (σ (fun _=>0) [] [] 0 [] 0) (update f acc (unary (read t))) := by
  obtain ⟨c,z,d,_,hz,hzacc,rfl⟩ := hI
  have hc : c=fun _=>[] := by funext i; exact hcoord i
  subst c
  have hcore : core (fun _ : Fin b=>[])=σ (fun _=>0) [] [] 0 [] 0 := by
    simpa [Physical.ones] using core_ones (fun _ : Fin b=>0)
  rw [hcore] at *
  have hread := read_frame (fun _ : Fin b=>0) z d hzacc
  rw [hread]
  apply congrArg (frame (σ (fun _ : Fin b=>0) [] [] 0 [] 0))
  funext q
  rcases q with q|q
  · fin_cases q <;>
      simp_all [Meta,saved,vertex,bad,rem,acc,Function.update_apply]
  · rcases q with i|q
    · simpa [name,pending,frame,acc] using (hpend i).trans (hp i).symm
    · cases q
      simpa [name,temp,frame,acc] using hw.trans ht.symm


/-- Actual reusable finite-bank execution, restoring every physical tape except
the stated bounded accumulator. -/
theorem concrete_run {X : Type} {o : Word → Option ℕ} (pairs : List X)
    (n p C : ℕ) (word : Word) (callback : (Fin b → X) → Block (T b))
    (effect : (Fin b → ℕ) → (Fin b → X) → ℕ → ℕ)
    (heffect : ∀ u r a,a<p→effect u r a<p)
    (hleaf : ∀ (u : Fin b → ℕ),(∀ i,u i<n)→∀ r (f : Store (Outer b)) a,
      a<p→Meta word n f→f acc=unary a→
      ∃ k≤C,Executes o (callback r) (frame (σ u [] [] 0 [] 0) f) k
        (frame (σ u [] [] 0 [] 0) (update f acc (unary (effect u r a)))))
    (f : Store (Outer b)) (a : ℕ) (ha : a<p) (hf : Meta word n f)
    (hacc : f acc=unary a) (hp : ∀ i,f (pending i)=[]) (ht : f temp=[]) :
    ∃ k≤nestedBudget pairs n C b+b*(2*n+1)+1,
      Executes o (nestedCleared pairs b name callback)
        (frame (σ (fun _=>0) [] [] 0 [] 0) f) k
        (frame (σ (fun _=>0) [] [] 0 [] 0)
          (update f acc (unary (nestedEffect pairs n b effect a)))) := by
  obtain ⟨k,hk,t,he,hI,_,hw,hpend,hcoord,hr⟩ := concrete_fold pairs n p C word callback
    effect heffect hleaf f a ha hf hacc hp ht
  have ht' := final_frame word n p f hf hp ht t hI hw hpend hcoord
  rw [hr] at ht'
  exact ⟨k,hk,ht' ▸ he⟩


end HomHardness.Blocks.CounterScan.BankFold
