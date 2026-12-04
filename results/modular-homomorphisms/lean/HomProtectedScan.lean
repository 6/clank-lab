import HomFixedTraversal

namespace HomHardness.Blocks.CounterScan
open Function
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

/-- Invariant-driven physical scan. In contrast to a supplied trace, each
callback execution is obtained for its actual live store at the current index. -/
theorem scan_total (pending coordinate : T) (hpc : pending≠coordinate)
    (callback : Block T) (I : Store T → Prop)
    (hIp : ∀ s w, I s → I (update s pending w))
    (hIc : ∀ s w, I s → I (update s coordinate w))
    (n start C : ℕ) (s : Store T) (hI : I s)
    (hp : s pending=List.replicate n true) (hc : s coordinate=List.replicate start true)
    (hcb : ∀ i<n, ∀ u : Store T, I u →
      u pending=List.replicate (n-i-1) true →
      u coordinate=List.replicate (start+i) true →
      ∃ k≤C, ∃ v, Executes o callback u k v ∧ I v ∧
        v pending=u pending ∧ v coordinate=u coordinate) :
    ∃ k≤(C+2)*n+1, ∃ t, Executes o (scan pending coordinate callback) s k t ∧
      I t ∧ t pending=[] ∧ t coordinate=List.replicate (start+n) true := by
  induction n generalizing start s with
  | zero =>
    refine ⟨1,by omega,s,Executes.done hp,hI,hp,?_⟩
    simpa using hc
  | succ n ih =>
    let u := update s pending (List.replicate n true)
    have hIu : I u := hIp s _ hI
    have hpu : u pending=List.replicate n true := by simp [u]
    have hcu : u coordinate=List.replicate (start+0) true := by simp [u,Ne.symm hpc,hc]
    obtain ⟨j,hj,v,hv,hIv,hpv,hcv⟩ := hcb 0 (by omega) u hIu
      (by simpa using hpu) hcu
    let v' := update v coordinate (true::v coordinate)
    have hIv' : I v' := hIc v _ hIv
    have hpv' : v' pending=List.replicate n true := by simp [v',hpc,hpv,hpu]
    have hcv' : v' coordinate=List.replicate (start+1) true := by
      simp [v',hcv,hcu,List.replicate_succ]
    obtain ⟨l,hl,t,ht,hIt,hpt,hct⟩ := ih (start+1) v' hIv' hpv' hcv' (by
      intro i hi z hIz hpz hcz
      apply hcb (i+1) (by omega) z hIz
      · convert hpz using 1; congr 1; omega
      · convert hcz using 1; congr 1; omega)
    refine ⟨1+((j+1)+l),by rw [Nat.mul_succ]; omega,t,?_,hIt,hpt,?_⟩
    · have hpush := Executes.push (o:=o) coordinate true v
      exact Executes.loopOne (by simpa only [List.replicate_succ] using hp)
        (Executes.seq hv hpush) ht
    · convert hct using 1; congr 1; omega


/-- Ascending coordinate sweep, including the empty vertex set. -/
def sweep {A : Type} : ℕ → ℕ → (ℕ → A → A) → A → A
  | 0,_,_,a => a
  | n+1,start,f,a => sweep n (start+1) f (f start a)

/-- The exact semantic effect of the literal scan. The observable bank may be
arbitrary; counter writes do not affect it. -/
theorem scan_fold {A : Type} (pending coordinate : T) (hpc : pending≠coordinate)
    (callback : Block T) (I : Store T → Prop) (read : Store T → A)
    (hIp : ∀ s w, I s → I (update s pending w))
    (hIc : ∀ s w, I s → I (update s coordinate w))
    (hrp : ∀ s w, read (update s pending w)=read s)
    (hrc : ∀ s w, read (update s coordinate w)=read s)
    (n start C : ℕ) (effect : ℕ → A → A) (s : Store T) (hI : I s)
    (hp : s pending=List.replicate n true) (hc : s coordinate=List.replicate start true)
    (hcb : ∀ i<n, ∀ u : Store T, I u →
      u pending=List.replicate (n-i-1) true →
      u coordinate=List.replicate (start+i) true →
      ∃ k≤C, ∃ v, Executes o callback u k v ∧ I v ∧
        v pending=u pending ∧ v coordinate=u coordinate ∧
        read v=effect (start+i) (read u)) :
    ∃ k≤(C+2)*n+1, ∃ t, Executes o (scan pending coordinate callback) s k t ∧
      I t ∧ t pending=[] ∧ t coordinate=List.replicate (start+n) true ∧
      read t=sweep n start effect (read s) := by
  induction n generalizing start s with
  | zero =>
    refine ⟨1,by omega,s,Executes.done hp,hI,hp,?_,rfl⟩
    simpa using hc
  | succ n ih =>
    let u := update s pending (List.replicate n true)
    have hIu : I u := hIp s _ hI
    have hpu : u pending=List.replicate n true := by simp [u]
    have hcu : u coordinate=List.replicate (start+0) true := by simp [u,Ne.symm hpc,hc]
    obtain ⟨j,hj,v,hv,hIv,hpv,hcv,hrv⟩ := hcb 0 (by omega) u hIu
      (by simpa using hpu) hcu
    let v' := update v coordinate (true::v coordinate)
    have hIv' : I v' := hIc v _ hIv
    have hpv' : v' pending=List.replicate n true := by simp [v',hpc,hpv,hpu]
    have hcv' : v' coordinate=List.replicate (start+1) true := by
      simp [v',hcv,hcu,List.replicate_succ]
    obtain ⟨l,hl,t,ht,hIt,hpt,hct,hrt⟩ := ih (start+1) v' hIv' hpv' hcv' (by
      intro i hi z hIz hpz hcz
      have h₁ : z pending=List.replicate (n+1-(i+1)-1) true := by
        convert hpz using 1; congr 1; omega
      have h₂ : z coordinate=List.replicate (start+(i+1)) true := by
        convert hcz using 1; congr 1; omega
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        hcb (i+1) (by omega) z hIz h₁ h₂)
    refine ⟨1+((j+1)+l),by rw [Nat.mul_succ]; omega,t,?_,hIt,hpt,?_,?_⟩
    · exact Executes.loopOne (by simpa only [List.replicate_succ] using hp)
        (Executes.seq hv (Executes.push (o:=o) coordinate true v)) ht
    · convert hct using 1; congr 1; omega
    · rw [hrt,sweep]
      congr 1
      simpa only [v',hrc,u,hrp,Nat.add_zero] using hrv

/-- Compile-time traversal of a fixed table preserves the bank's exact fold. -/
theorem each_fold {A X : Type} (xs : List X) (callback : X → Block T)
    (I : Store T → Prop) (read : Store T → A) (effect : X → A → A)
    (C : ℕ) (s : Store T) (hI : I s)
    (hcb : ∀ x∈xs, ∀ u, I u → ∃ k≤C, ∃ v,
      Executes o (callback x) u k v ∧ I v ∧ read v=effect x (read u)) :
    ∃ k≤xs.length*C+1, ∃ t, Executes o (each xs callback) s k t ∧
      I t ∧ read t=xs.foldl (fun a x=>effect x a) (read s) := by
  induction xs generalizing s with
  | nil => exact ⟨1,by simp,s,Executes.skip _,hI,rfl⟩
  | cons x xs ih =>
    obtain ⟨j,hj,v,hv,hIv,hrv⟩ := hcb x (by simp) s hI
    obtain ⟨l,hl,t,ht,hIt,hrt⟩ := ih v hIv (fun y hy=>hcb y (by simp [hy]))
    refine ⟨j+l,?_,t,Executes.seq hv ht,hIt,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega
    · simpa only [List.foldl_cons,hrv] using hrt


/-- Reset/copy/scan with an automatically assembled trace and exact bank effect. -/
theorem reset_fold {A : Type} (master pending coordinate tmp : T)
    (hmp : master≠pending) (hmc : master≠coordinate) (hmt : master≠tmp)
    (hpc : pending≠coordinate) (hpt : pending≠tmp) (hct : coordinate≠tmp)
    (callback : Block T) (I : Store T → Prop) (read : Store T → A)
    (hIp : ∀ s w, I s → I (update s pending w))
    (hIc : ∀ s w, I s → I (update s coordinate w))
    (hrp : ∀ s w, read (update s pending w)=read s)
    (hrc : ∀ s w, read (update s coordinate w)=read s)
    (n C : ℕ) (effect : ℕ → A → A) (s : Store T) (hI : I s)
    (hm : s master=List.replicate n true) (hp : s pending=[]) (ht : s tmp=[])
    (hlen : (s coordinate).length≤n)
    (hcb : ∀ i<n, ∀ u : Store T, I u →
      u pending=List.replicate (n-i-1) true → u coordinate=List.replicate i true →
      ∃ k≤C, ∃ v, Executes o callback u k v ∧ I v ∧
        v pending=u pending ∧ v coordinate=u coordinate ∧ read v=effect i (read u)) :
    ∃ k≤(C+9)*n+4, ∃ t,
      Executes o (reset master pending coordinate tmp callback) s k t ∧
      I t ∧ t pending=[] ∧ t coordinate=List.replicate n true ∧
      read t=sweep n 0 effect (read s) := by
  let s₁ := update s coordinate []
  let s₂ := update s₁ pending (List.replicate n true)
  have he := erase_exec (o:=o) coordinate (s coordinate) s rfl
  have hc' := copy_exec (o:=o) master pending tmp hmp hmt hpt s₁
    (by simp [s₁,Ne.symm hct,ht])
  have hm' : s₁ master=List.replicate n true := by simp [s₁,hmc,hm]
  have hp' : s₁ pending=[] := by simp [s₁,hpc,hp]
  rw [hm',hp',List.append_nil,List.length_replicate] at hc'
  have hI₂ : I s₂ := hIp _ _ (hIc _ _ hI)
  have hp₂ : s₂ pending=List.replicate n true := by simp [s₂]
  have hc₂ : s₂ coordinate=List.replicate 0 true := by simp [s₂,s₁,Ne.symm hpc]
  obtain ⟨k,hk,t,hext,hIt,hpt,hct,hrt⟩ :=
    scan_fold pending coordinate hpc callback I read hIp hIc hrp hrc n 0 C effect
      s₂ hI₂ hp₂ hc₂ (by simpa using hcb)
  refine ⟨2*(s coordinate).length+1+(5*n+2+k),?_,t,
    Executes.seq he (Executes.seq hc' hext),hIt,hpt,?_,?_⟩
  · simp only [Nat.add_mul] at hk ⊢; omega
  · simpa using hct
  · simpa only [s₂,s₁,hrp,hrc] using hrt

end HomHardness.Blocks.CounterScan
#print axioms HomHardness.Blocks.CounterScan.scan_total
#print axioms HomHardness.Blocks.CounterScan.scan_fold
#print axioms HomHardness.Blocks.CounterScan.each_fold

#print axioms HomHardness.Blocks.CounterScan.reset_fold
