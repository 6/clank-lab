import HomProtectedNested

namespace HomHardness.Blocks.CounterScan
open Function
variable {T A X : Type} [DecidableEq T] {o : Word → Option ℕ}

/-- Erase a fixed finite list of physical tapes. -/
def clearMany : List T → Block T
  | [] => .skip
  | q::qs => .seq (.erase q) (clearMany qs)

/-- Actual bounded cleanup, preserving a bank invariant and its observable. -/
theorem clearMany_fold (xs : List T) (n : ℕ) (I : Store T → Prop)
    (read : Store T → A)
    (hI : ∀ q∈xs,∀ s w,I s→I (update s q w))
    (hr : ∀ q∈xs,∀ s w,read (update s q w)=read s)
    (s : Store T) (hs : I s) (hlen : ∀ q∈xs,(s q).length≤n) :
    ∃ k≤xs.length*(2*n+1)+1,∃ t,Executes o (clearMany xs) s k t ∧
      I t ∧ read t=read s ∧ ∀ q,t q=if q∈xs then [] else s q := by
  induction xs generalizing s with
  | nil => exact ⟨1,by simp,s,Executes.skip s,hs,rfl,by simp⟩
  | cons q qs ih =>
    let u := update s q []
    have hIu : I u := hI q (by simp) s [] hs
    obtain ⟨k,hk,t,ht,hIt,hrt,hst⟩ := ih
      (fun r h=>hI r (by simp [h])) (fun r h=>hr r (by simp [h])) u hIu (by
        intro r h
        by_cases e:r=q
        · simp [u,e]
        · simpa [u,e] using hlen r (by simp [h]))
    have hjrun := erase_exec (o:=o) q (s q) s rfl
    refine ⟨(2*(s q).length+1)+k,?_,t,Executes.seq hjrun ht,hIt,hrt.trans (hr q (by simp) s []),?_⟩
    · have hqn := hlen q (by simp)
      simp only [List.length_cons,Nat.succ_mul] at *
      omega
    · intro r
      rw [hst]
      by_cases e:r=q <;> by_cases h:r∈qs <;> simp [u,e,h,Function.update_apply]

/-- Coordinate cleanup is linear in the fixed number of controls and n. -/
theorem clear_coordinates {b : ℕ} (name : Control b → T) (hinj : Injective name)
    (n : ℕ) (I : Store T → Prop) (read : Store T → A)
    (hIc : ∀ i s w,I s→I (update s (name (.coordinate i)) w))
    (hrc : ∀ i s w,read (update s (name (.coordinate i)) w)=read s)
    (s : Store T) (hI : I s) (hs : Ready n name s) :
    ∃ k≤b*(2*n+1)+1,∃ t,
      Executes o (clearMany (List.ofFn (fun i=>name (.coordinate i)))) s k t ∧
      I t ∧ read t=read s ∧
      t (name .master)=List.replicate n true ∧ t (name .tmp)=[] ∧
      (∀ i,t (name (.pending i))=[]) ∧ (∀ i,t (name (.coordinate i))=[]) ∧
      (∀ q,(∀ i,q≠name (.coordinate i))→t q=s q) := by
  obtain ⟨k,hk,t,ht,hIt,hrt,hst⟩ := clearMany_fold (o:=o)
    (List.ofFn (fun i=>name (.coordinate i))) n I read
    (by intro q h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact hIc i)
    (by intro q h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact hrc i)
    s hI (by
      intro q h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      obtain ⟨j,hj,hji⟩ := hs.2.2.2 i
      simpa [hji] using hj)
  refine ⟨k,by simpa using hk,t,ht,hIt,hrt,?_,?_,?_,?_,?_⟩
  · simpa [hinj.eq_iff,hs.1] using hst (name .master)
  · simpa [hinj.eq_iff,hs.2.1] using hst (name .tmp)
  · intro i; simpa [hinj.eq_iff,hs.2.2.1 i] using hst (name (.pending i))
  · intro i; simpa using hst (name (.coordinate i))
  · intro q h
    have hn : q∉List.ofFn (fun i=>name (.coordinate i)) := by
      simp only [List.mem_ofFn]; rintro ⟨i,hi⟩; exact h i hi.symm
    simpa [hn] using hst q

/-- The actual nested program with reusable empty coordinate controls. -/
def nestedCleared {X : Type} (pairs : List X) (b : ℕ) (name : Control b → T)
    (callback : (Fin b → X) → Block T) : Block T :=
  .seq (nested pairs b (name .master) (fun i=>name (.pending i))
      (fun i=>name (.coordinate i)) (name .tmp) callback)
    (clearMany (List.ofFn (fun i=>name (.coordinate i))))

/-- Automatic physical fold followed by actual coordinate erasure. It needs no
trace or supplied intermediate stores, and restores the complete control bank. -/
theorem nested_fold_cleared (b : ℕ) (pairs : List X) (n C : ℕ)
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
    ∃ k≤nestedBudget pairs n C b+b*(2*n+1)+1,∃ t,
      Executes o (nestedCleared pairs b name callback) s k t ∧
      I t ∧ t (name .master)=List.replicate n true ∧ t (name .tmp)=[] ∧
      (∀ i,t (name (.pending i))=[]) ∧ (∀ i,t (name (.coordinate i))=[]) ∧
      read t=nestedEffect pairs n b effect (read s) := by
  obtain ⟨k,hk,u,hu,hIu,hRu,hru⟩ := nested_fold b pairs n C name hinj callback I read
    hIp hIc hrp hrc effect hcb s hI hs
  obtain ⟨l,hl,t,ht,hIt,hrt,hm,hw,hp,hc,_⟩ :=
    clear_coordinates name hinj n I read hIc hrc u hIu hRu
  exact ⟨k+l,by omega,t,Executes.seq hu ht,hIt,hm,hw,hp,hc,hrt.trans hru⟩


end HomHardness.Blocks.CounterScan
