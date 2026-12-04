import HomProtectedScan

namespace HomHardness.Blocks.CounterScan
open Function

/-- Names for the finite bank of protected enumeration controls. -/
inductive Control (b : ℕ) where
  | master | tmp | pending (i : Fin b) | coordinate (i : Fin b)
  deriving DecidableEq

def Control.tail {b : ℕ} : Control b → Control (b+1)
  | .master => .master | .tmp => .tmp
  | .pending i => .pending i.succ | .coordinate i => .coordinate i.succ

theorem Control.tail_injective {b : ℕ} : Injective (@Control.tail b) := by
  intro x y h
  cases x <;> cases y <;> simp_all [Control.tail]

/-- Empty pending stacks and bounded unary coordinates are reusable loop state. -/
def Ready {T : Type} (n : ℕ) {b : ℕ} (name : Control b → T) (s : Store T) : Prop :=
  s (name .master)=List.replicate n true ∧ s (name .tmp)=[] ∧
  (∀ i,s (name (.pending i))=[]) ∧
  (∀ i,∃ j≤n,s (name (.coordinate i))=List.replicate j true)

/-- Canonical effect of the explicit ascending-coordinate, fixed-host-table
traversal. This definition contains no input-dependent labeling choice. -/
def nestedEffect {A X : Type} (pairs : List X) (n : ℕ) :
    (b : ℕ) → ((Fin b → ℕ) → (Fin b → X) → A → A) → A → A
  | 0,F => F Fin.elim0 Fin.elim0
  | b+1,F => sweep n 0 (fun i a=>pairs.foldl (fun a x=>
      nestedEffect pairs n b (fun u r=>F (Fin.cons i u) (Fin.cons x r)) a) a)

variable {T A X : Type} [DecidableEq T] {o : Word → Option ℕ}

/-- Automatic physical nested traversal from leaf executions. Unlike
`certified_sound`, this root constructs every actual intermediate store. The
leaf premise is local: read live unary coordinates, execute the callback, and
restore all protected controls. The bank's final value is the specified fold. -/
theorem nested_fold (b : ℕ) (pairs : List X) (n C : ℕ)
    (name : Control b → T) (hinj : Injective name)
    (callback : (Fin b → X) → Block T)
    (I : Store T → Prop) (read : Store T → A)
    (hIp : ∀ i s w,I s→I (update s (name (.pending i)) w))
    (hIc : ∀ i s w,I s→I (update s (name (.coordinate i)) w))
    (hrp : ∀ i s w,read (update s (name (.pending i)) w)=read s)
    (hrc : ∀ i s w,read (update s (name (.coordinate i)) w)=read s)
    (effect : (Fin b → ℕ) → (Fin b → X) → A → A)
    (hcb : ∀ (u : Fin b → ℕ) (r : Fin b → X) (s : Store T),
      I s → s (name .master)=List.replicate n true → s (name .tmp)=[] →
      (∀ i,u i<n) → (∀ i,s (name (.coordinate i))=List.replicate (u i) true) →
      ∃ k≤C, ∃ t, Executes o (callback r) s k t ∧ I t ∧
        (∀ q,t (name q)=s (name q)) ∧ read t=effect u r (read s))
    (s : Store T) (hI : I s) (hs : Ready n name s) :
    ∃ k≤nestedBudget pairs n C b, ∃ t,
      Executes o (nested pairs b (name .master) (fun i=>name (.pending i))
        (fun i=>name (.coordinate i)) (name .tmp) callback) s k t ∧
      I t ∧ Ready n name t ∧ read t=nestedEffect pairs n b effect (read s) := by
  induction b generalizing I s with
  | zero =>
    obtain ⟨k,hk,t,ht,hIt,hctl,hrt⟩ := hcb Fin.elim0 Fin.elim0 s hI hs.1 hs.2.1
      (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
    refine ⟨k,hk,t,ht,hIt,?_,hrt⟩
    exact ⟨(hctl .master).trans hs.1,(hctl .tmp).trans hs.2.1,
      fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ b ih =>
    let tail : Control b → T := name ∘ Control.tail
    have htail : Injective tail := hinj.comp Control.tail_injective
    let J : Store T → Prop := fun z=>I z ∧ Ready n tail z
    have neq (q r : Control (b+1)) (h : q≠r) : name q≠name r := fun e=>h (hinj e)
    have hJp : ∀ z w,J z→J (update z (name (.pending 0)) w) := by
      intro z w hz
      refine ⟨hIp 0 z w hz.1,?_,?_,?_,?_⟩
      · simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hz.2.1
      · simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hz.2.2.1
      · intro i; simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hz.2.2.2.1 i
      · intro i; simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hz.2.2.2.2 i
    have hJc : ∀ z w,J z→J (update z (name (.coordinate 0)) w) := by
      intro z w hz
      refine ⟨hIc 0 z w hz.1,?_,?_,?_,?_⟩
      · simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hz.2.1
      · simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hz.2.2.1
      · intro i; simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hz.2.2.2.1 i
      · intro i; simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hz.2.2.2.2 i
    have hJs : J s := ⟨hI,hs.1,hs.2.1,fun i=>hs.2.2.1 i.succ,
      fun i=>hs.2.2.2 i.succ⟩
    have hb : (s (name (.coordinate 0))).length≤n := by
      obtain ⟨j,hj,hj'⟩ := hs.2.2.2 0
      simpa [hj'] using hj
    let inner := nestedBudget pairs n C b
    obtain ⟨k,hk,t,ht,hJt,hpt,hct,hrt⟩ := reset_fold (o:=o)
      (name .master) (name (.pending 0)) (name (.coordinate 0)) (name .tmp)
      (neq _ _ (by simp)) (neq _ _ (by simp)) (neq _ _ (by simp))
      (neq _ _ (by simp)) (neq _ _ (by simp)) (neq _ _ (by simp))
      (each pairs (fun x=>nested pairs b (tail .master) (fun i=>tail (.pending i))
        (fun i=>tail (.coordinate i)) (tail .tmp) (fun r=>callback (Fin.cons x r))))
      J read hJp hJc (hrp 0) (hrc 0) n (pairs.length*inner+1)
      (fun i a=>pairs.foldl (fun a x=>
        nestedEffect pairs n b (fun u r=>effect (Fin.cons i u) (Fin.cons x r)) a) a)
      s hJs hs.1 (hs.2.2.1 0) hs.2.1 hb (by
        intro i hi z hJz hpz hcz
        let K : Store T → Prop := fun v=>I v ∧
          v (name (.pending 0))=z (name (.pending 0)) ∧
          v (name (.coordinate 0))=List.replicate i true
        have hKp : ∀ j v w,K v→K (update v (tail (.pending j)) w) := by
          intro j v w hv
          refine ⟨hIp j.succ v w hv.1,?_,?_⟩
          · simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hv.2.1
          · simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hv.2.2
        have hKc : ∀ j v w,K v→K (update v (tail (.coordinate j)) w) := by
          intro j v w hv
          refine ⟨hIc j.succ v w hv.1,?_,?_⟩
          · simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hv.2.1
          · simpa [tail,Control.tail,Function.update_apply,hinj.eq_iff] using hv.2.2
        obtain ⟨l,hl,v,hv,hKv,hrv⟩ := each_fold (o:=o) pairs
          (fun x=>nested pairs b (tail .master) (fun j=>tail (.pending j))
            (fun j=>tail (.coordinate j)) (tail .tmp) (fun r=>callback (Fin.cons x r)))
          (fun v=>K v ∧ Ready n tail v) read
          (fun x=>nestedEffect pairs n b
            (fun u r=>effect (Fin.cons i u) (Fin.cons x r))) inner z
          (by exact ⟨⟨hJz.1,rfl,hcz⟩,hJz.2⟩) (by
            intro x _ v hv
            obtain ⟨a,ha,y,hy,hKy,hRy,hry⟩ := ih tail htail
              (fun r=>callback (Fin.cons x r)) K hKp hKc
              (fun j=>hrp j.succ) (fun j=>hrc j.succ)
              (fun u r=>effect (Fin.cons i u) (Fin.cons x r))
              (by
                intro u r w hKw hm hw hu hc
                have hu' : ∀ j : Fin (b+1),(Fin.cons i u : Fin (b+1) → ℕ) j<n := by
                  intro j; refine Fin.cases ?_ (fun k=>?_) j
                  · exact hi
                  · exact hu k
                have hc' : ∀ j : Fin (b+1),w (name (.coordinate j))=
                    List.replicate ((Fin.cons i u : Fin (b+1) → ℕ) j) true :=
                  Fin.cases hKw.2.2 hc
                obtain ⟨a,ha,y,hy,hIy,hcy,hry⟩ :=
                  hcb (Fin.cons i u) (Fin.cons x r) w hKw.1 hm hw hu' hc'
                refine ⟨a,ha,y,hy,⟨hIy,?_,?_⟩,?_,hry⟩
                · exact (hcy (.pending 0)).trans hKw.2.1
                · exact (hcy (.coordinate 0)).trans hKw.2.2
                · intro q; exact hcy (Control.tail q)) v hv.1 hv.2
            exact ⟨a,ha,y,hy,⟨hKy,hRy⟩,hry⟩)
        exact ⟨l,hl,v,hv,⟨hKv.1.1,hKv.2⟩,hKv.1.2.1,
          hKv.1.2.2.trans hcz.symm,hrv⟩)
    refine ⟨k,?_,t,ht,hJt.1,?_,hrt⟩
    · simpa only [inner,nestedBudget,Nat.add_assoc] using hk
    · refine ⟨hJt.2.1,hJt.2.2.1,?_,?_⟩
      · exact Fin.cases hpt hJt.2.2.2.1
      · exact Fin.cases ⟨n,le_rfl,hct⟩ hJt.2.2.2.2

end HomHardness.Blocks.CounterScan
#print axioms HomHardness.Blocks.CounterScan.nested_fold
