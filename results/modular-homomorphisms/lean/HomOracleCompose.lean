import HomStoreRun
import Mathlib.Tactic.DeriveFintype

namespace HomHardness

abbrev WorkTape (M N : Machine) := Fin (M.tapes+1) ⊕ Fin (N.tapes+1)

def localTape (M N : Machine) (k : Fin (M.tapes+1)) (j : Fin (N.tapes+1)) : WorkTape M N :=
  if j=0 then .inl k else .inr j

def outerPack (M N : Machine) (t : Fin (M.tapes+1) → Word) : WorkTape M N → Word
  | .inl k => t k
  | .inr _ => []

def localPack (M N : Machine) (t : Fin (M.tapes+1) → Word) (k : Fin (M.tapes+1))
    (u : Fin (N.tapes+1) → Word) : WorkTape M N → Word
  | .inl j => if j=k then u 0 else t j
  | .inr j => if j=0 then [] else u j

@[simp] theorem localPack_local (M N : Machine) (t : Fin (M.tapes+1) → Word)
    (k : Fin (M.tapes+1)) (u : Fin (N.tapes+1) → Word) (j : Fin (N.tapes+1)) :
    localPack M N t k u (localTape M N k j) = u j := by
  by_cases h : j=0 <;> simp [localTape, localPack, h]

@[simp] theorem localPack_temp (M N : Machine) (t : Fin (M.tapes+1) → Word)
    (k : Fin (M.tapes+1)) (u : Fin (N.tapes+1) → Word) :
    localPack M N t k u (.inr 0) = [] := by simp [localPack]

theorem localTape_ne_temp (M N : Machine) (k : Fin (M.tapes+1)) (j : Fin (N.tapes+1)) :
    localTape M N k j ≠ .inr 0 := by
  by_cases h : j=0 <;> simp [localTape, h]

theorem localPack_update (M N : Machine) (t : Fin (M.tapes+1) → Word)
    (k : Fin (M.tapes+1)) (u : Fin (N.tapes+1) → Word) (j : Fin (N.tapes+1)) (w : Word) :
    localPack M N t k (Function.update u j w) =
      Function.update (localPack M N t k u) (localTape M N k j) w := by
  funext a
  cases a with
  | inl i =>
    by_cases hj : j=0
    · subst j; by_cases hi : i=k
      · subst i; simp [localPack,localTape]
      · simp [localPack,localTape,hi]
    · by_cases hi : i=k <;> simp [localPack,localTape,hj,hi,Function.update_of_ne (Ne.symm hj)]
  | inr i =>
    by_cases hj : j=0
    · subst j; by_cases hi : i=0 <;> simp [localPack,localTape,hi]
    · by_cases hi : i=0
      · subst i; simp [localPack,localTape,hj,Ne.symm hj]
      · by_cases he : i=j
        · subst i
          change (if j=0 then [] else Function.update u j w j) =
            Function.update (localPack M N t k u) (localTape M N k j) w (.inr j)
          rw [if_neg hj, Function.update_self, localTape, if_neg hj, Function.update_self]
        · simp [localPack,localTape,hj,hi,he]

theorem localPack_zero (M N : Machine) (t : Fin (M.tapes+1) → Word)
    (k : Fin (M.tapes+1)) (w : Word) :
    localPack M N t k (Function.update (fun _ => []) 0 w) =
      outerPack M N (Function.update t k w) := by
  funext a
  cases a with
  | inl i =>
    by_cases hi : i=k
    · subst i; simp [localPack,outerPack]
    · simp [localPack,outerPack,hi]
  | inr i => by_cases hi : i=0 <;> simp [localPack,outerPack,hi]

/-- All control choices are in a finite type. The inner ask remains a literal ask. -/
inductive CallPhase (N : Machine)
  | inner (pc : Fin (N.states+1))
  | sweep (output : Fin (N.tapes+1)) (index : Fin (N.tapes+2))
  | pushFirst (output : Fin (N.tapes+1)) (bit : Bool)
  | moveSecond
  | pushSecond (bit : Bool)
  deriving DecidableEq, Fintype

abbrev ComposeState (M N : Machine) :=
  Fin (M.states+1) ⊕ (Fin (M.tapes+1) × Fin (M.states+1) × CallPhase N)

def composeProgram (M N : Machine) : Program (ComposeState M N) (WorkTape M N)
  | .inl pc => match M.program pc with
    | .push k b q => .push (.inl k) b (.inl q)
    | .pop k q₀ q₁ q₂ => .pop (.inl k) (.inl q₀) (.inl q₁) (.inl q₂)
    | .halt k => .halt (.inl k)
    | .ask k next => .pop (.inr 0)
        (.inr (k,next,.inner 0)) (.inr (k,next,.inner 0)) (.inr (k,next,.inner 0))
  | .inr (k,next,.inner pc) => match N.program pc with
    | .push j b q => .push (localTape M N k j) b (.inr (k,next,.inner q))
    | .pop j q₀ q₁ q₂ => .pop (localTape M N k j)
        (.inr (k,next,.inner q₀)) (.inr (k,next,.inner q₁)) (.inr (k,next,.inner q₂))
    | .ask j q => .ask (localTape M N k j) (.inr (k,next,.inner q))
    | .halt j => .pop (.inr 0)
        (.inr (k,next,.sweep j 0)) (.inr (k,next,.sweep j 0)) (.inr (k,next,.sweep j 0))
  | .inr (k,next,.sweep output index) =>
    if h : index.val < N.tapes+1 then
      let j : Fin (N.tapes+1) := ⟨index.val,h⟩
      let cont : ComposeState M N := .inr (k,next,.sweep output ⟨index.val+1, by omega⟩)
      if j=output then .pop (.inr 0) cont cont cont else
        .pop (localTape M N k j) cont (.inr (k,next,.sweep output index)) (.inr (k,next,.sweep output index))
    else .pop (localTape M N k output) (.inr (k,next,.moveSecond))
      (.inr (k,next,.pushFirst output false)) (.inr (k,next,.pushFirst output true))
  | .inr (k,next,.pushFirst output b) => .push (.inr 0) b
      (.inr (k,next,.sweep output ⟨N.tapes+1,by omega⟩))
  | .inr (k,next,.moveSecond) => .pop (.inr 0) (.inl next)
      (.inr (k,next,.pushSecond false)) (.inr (k,next,.pushSecond true))
  | .inr (k,next,.pushSecond b) => .push (.inl k) b (.inr (k,next,.moveSecond))

noncomputable def Machine.compose (M N : Machine) : Machine :=
  (composeProgram M N).lower (.inl 0) (.inl 0)


def clearFrom (N : Machine) (u : Fin (N.tapes+1) → Word)
    (output : Fin (N.tapes+1)) (start : ℕ) : Fin (N.tapes+1) → Word :=
  fun j => if start ≤ j.val ∧ j ≠ output then [] else u j

theorem clearFrom_end (N : Machine) (u : Fin (N.tapes+1) → Word)
    (output : Fin (N.tapes+1)) : clearFrom N u output (N.tapes+1) = u := by
  funext j
  simp only [clearFrom]
  have h : ¬ (N.tapes+1 ≤ j.val ∧ j ≠ output) := by have := j.isLt; omega
  simp [h]

theorem clearFrom_zero (N : Machine) (u : Fin (N.tapes+1) → Word)
    (output : Fin (N.tapes+1)) : clearFrom N u output 0 =
      Function.update (fun _ => []) output (u output) := by
  funext j
  by_cases h : j=output
  · subst j; simp [clearFrom]
  · simp [clearFrom,h,Function.update_of_ne h]

theorem clearFrom_step (N : Machine) (u : Fin (N.tapes+1) → Word)
    (output j : Fin (N.tapes+1)) (hne : j ≠ output) :
    clearFrom N (Function.update u j []) output (j.val+1) = clearFrom N u output j.val := by
  funext i
  by_cases hi : i=j
  · subst i; simp [clearFrom,hne]
  · have hv : i.val ≠ j.val := by intro hv;apply hi;exact Fin.ext hv
    by_cases ho : i=output
    · subst i; simp [clearFrom,Function.update_of_ne hi]
    · by_cases hj : j.val ≤ i.val <;>
        simp [clearFrom,ho,Function.update_of_ne hi,show (j.val+1 ≤ i.val) ↔ (j.val ≤ i.val) by omega,hj]

theorem clearFrom_skip (N : Machine) (u : Fin (N.tapes+1) → Word)
    (output : Fin (N.tapes+1)) :
    clearFrom N u output (output.val+1) = clearFrom N u output output.val := by
  funext i
  by_cases hi : i=output
  · subst i;simp [clearFrom]
  · have hv : i.val ≠ output.val := by intro hv;apply hi;exact Fin.ext hv
    simp only [clearFrom]
    simp only [show (output.val+1 ≤ i.val) ↔ (output.val ≤ i.val) by omega]

/-- Sweep all local tapes except the answer tape; each tape has an actual
pop loop and the uniform cost is (number of remaining tapes)*(K+1). -/
theorem compose_sweep_run (M N : Machine) (o : Word → Option ℕ)
    (k : Fin (M.tapes+1)) (next : Fin (M.states+1)) (output : Fin (N.tapes+1))
    (K f : ℕ) (out : Word) (t : Fin (M.tapes+1) → Word)
    (remaining start : ℕ) (hs : start+remaining=N.tapes+1)
    (u : Fin (N.tapes+1) → Word) (hu : ∀ j, (u j).length ≤ K)
    (hcont : (composeProgram M N).run o f
      (.inr (k,next,.sweep output ⟨N.tapes+1,by omega⟩))
      (localPack M N t k (clearFrom N u output start)) = some out) :
    (composeProgram M N).run o (remaining*(K+1)+f)
      (.inr (k,next,.sweep output ⟨start,by omega⟩))
      (localPack M N t k u) = some out := by
  induction remaining generalizing start u with
  | zero =>
    have he : start=N.tapes+1 := by omega
    subst start
    simpa only [Nat.zero_mul,Nat.zero_add,clearFrom_end] using hcont
  | succ r ih =>
    have hj : start<N.tapes+1 := by omega
    let j : Fin (N.tapes+1) := ⟨start,hj⟩
    let q : ComposeState M N := .inr (k,next,.sweep output ⟨start,by omega⟩)
    let q' : ComposeState M N := .inr (k,next,.sweep output ⟨start+1,by omega⟩)
    have he : (r+1)*(K+1)+f = (r*(K+1)+f)+(K+1) := by rw [Nat.succ_mul];omega
    by_cases hjo : j=output
    · have hc : clearFrom N u output (start+1)=clearFrom N u output start := by
        have hs' : start=output.val := by simpa only [j] using congrArg Fin.val hjo
        rw [hs'];exact clearFrom_skip N u output
      have hi := ih (start+1) (by omega) u hu (by simpa only [hc] using hcont)
      have hp : composeProgram M N q = .pop (.inr 0) q' q' q' := by
        simp only [q,q',composeProgram,dif_pos hj]
        exact if_pos hjo
      have hx : (composeProgram M N).run o (r*(K+1)+f+1) q (localPack M N t k u) = some out := by
        rw [Program.run,hp]
        simpa only [localPack_temp] using hi
      have hz := Program.run_mono (composeProgram M N) o _ K q _ out hx
      simpa only [he,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz
    · let u' := Function.update u j []
      have hu' : ∀ i, (u' i).length ≤ K := by
        intro i;by_cases hi : i=j
        · subst i;simp [u']
        · simpa [u',Function.update_of_ne hi] using hu i
      have hc : clearFrom N u' output (start+1)=clearFrom N u output start := by
        simpa only [u',j] using clearFrom_step N u output j hjo
      have hi := ih (start+1) (by omega) u' hu' (by simpa only [hc] using hcont)
      have hp : composeProgram M N q = .pop (localTape M N k j) q' q q := by
        simp only [q,q',composeProgram,dif_pos hj]
        exact if_neg hjo
      have hx := Program.clear_run (composeProgram M N) o q q' (localTape M N k j) hp
        (u j) (localPack M N t k u) (by simp) (r*(K+1)+f) out
        (by simpa only [← localPack_update] using hi)
      have hz := Program.run_mono (composeProgram M N) o _ (K-(u j).length) q _ out hx
      have hl := hu j
      have hcst : (u j).length+1+(r*(K+1)+f)+(K-(u j).length) = (r+1)*(K+1)+f := by
        rw [Nat.succ_mul];omega
      simpa only [hcst] using hz


/-- Reverse twice to put the answer on the original query tape, clearing
the answer tape and the fresh temporary tape in literal bounded loops. -/
theorem compose_finish_run (M N : Machine) (o : Word → Option ℕ)
    (k : Fin (M.tapes+1)) (next : Fin (M.states+1)) (output : Fin (N.tapes+1))
    (t : Fin (M.tapes+1) → Word) (w : Word) (f : ℕ) (out : Word)
    (hcont : (composeProgram M N).run o f (.inl next)
      (outerPack M N (Function.update t k w)) = some out) :
    (composeProgram M N).run o (4*w.length+2+f)
      (.inr (k,next,.sweep output ⟨N.tapes+1,by omega⟩))
      (localPack M N t k (Function.update (fun _ => []) output w)) = some out := by
  let base := outerPack M N (Function.update t k [])
  let v := localPack M N t k (Function.update (fun _ => []) output w)
  let src := localTape M N k output
  let temp : WorkTape M N := .inr 0
  let dst : WorkTape M N := .inl k
  let first : ComposeState M N := .inr (k,next,.sweep output ⟨N.tapes+1,by omega⟩)
  let second : ComposeState M N := .inr (k,next,.moveSecond)
  have hs : v src = w := by simp [v,src]
  have ht : v temp = [] := by simp [v,temp]
  have hv : Function.update v src [] = base := by
    rw [show Function.update v src [] = localPack M N t k
      (Function.update (Function.update (fun _ => []) output w) output []) from
        (localPack_update M N t k _ output []).symm]
    simp only [Function.update_idem]
    rw [show Function.update (fun _ : Fin (N.tapes+1) => ([] : Word)) output [] = (fun _ => []) from
      Function.update_eq_self output (fun _ => [])]
    change localPack M N t k (fun _ => []) = base
    have hzero := localPack_zero M N t k []
    simpa only [Function.update_eq_self] using hzero
  have hp : composeProgram M N first = .pop src second
      (.inr (k,next,.pushFirst output false)) (.inr (k,next,.pushFirst output true)) := by
    simp [first,src,second,composeProgram]
  have hz : composeProgram M N (.inr (k,next,.pushFirst output false)) = .push temp false first := rfl
  have ho : composeProgram M N (.inr (k,next,.pushFirst output true)) = .push temp true first := rfl
  have hsecond : (composeProgram M N).run o (2*w.length+1+f) second
      (Function.update base temp w.reverse) = some out := by
    have hsrc : Function.update base temp w.reverse temp = w.reverse := by simp
    have hdest : Function.update base temp w.reverse dst = [] := by simp [base,temp,dst,outerPack]
    have hstore : Function.update (Function.update (Function.update base temp w.reverse) temp []) dst
        (w.reverse.reverse ++ Function.update base temp w.reverse dst) =
        outerPack M N (Function.update t k w) := by
      simp only [Function.update_idem,List.reverse_reverse,hdest,List.append_nil]
      have hb : Function.update base temp [] = base := by
        have hbt : base temp = [] := rfl
        rw [← hbt]
        exact Function.update_eq_self _ _
      rw [hb]
      funext a
      cases a with
      | inl i =>
        by_cases hi : i=k
        · subst i;simp [base,dst,outerPack]
        · simp [base,dst,outerPack,hi]
      | inr i => simp [base,dst,outerPack]
    have hx := Program.move_run (composeProgram M N) o second
      (.inr (k,next,.pushSecond false)) (.inr (k,next,.pushSecond true)) (.inl next)
      temp dst (by simp [temp,dst]) rfl rfl rfl
      w.reverse (Function.update base temp w.reverse) hsrc f out (by simpa only [hstore] using hcont)
    simpa only [List.length_reverse] using hx
  have hc : (composeProgram M N).run o (2*w.length+1+f) second
      (Function.update (Function.update v src []) temp (w.reverse ++ v temp)) = some out := by
    simpa only [hv,ht,List.append_nil] using hsecond
  have hx := Program.move_run (composeProgram M N) o first
    (.inr (k,next,.pushFirst output false)) (.inr (k,next,.pushFirst output true)) second
    src temp (localTape_ne_temp M N k output) hp hz ho w v hs (2*w.length+1+f) out hc
  have he : 2*w.length+1+(2*w.length+1+f) = 4*w.length+2+f := by omega
  simpa only [he] using hx

theorem compose_cleanup_run (M N : Machine) (o : Word → Option ℕ)
    (k : Fin (M.tapes+1)) (next : Fin (M.states+1)) (output : Fin (N.tapes+1))
    (K f : ℕ) (out : Word) (t : Fin (M.tapes+1) → Word)
    (u : Fin (N.tapes+1) → Word) (hu : ∀ j, (u j).length ≤ K)
    (hcont : (composeProgram M N).run o f (.inl next)
      (outerPack M N (Function.update t k (u output))) = some out) :
    (composeProgram M N).run o ((N.tapes+1)*(K+1)+4*(u output).length+2+f)
      (.inr (k,next,.sweep output 0)) (localPack M N t k u) = some out := by
  have ht := compose_finish_run M N o k next output t (u output) f out hcont
  have hx := compose_sweep_run M N o k next output K (4*(u output).length+2+f) out t
    (N.tapes+1) 0 (by omega) u hu (by simpa only [clearFrom_zero] using ht)
  simpa only [Nat.add_assoc] using hx


/-- Simulation of every inner instruction, including adaptive literal calls
to the final oracle. The complete final tape store is exposed to cleanup. -/
theorem compose_inner_run (M N : Machine) (o : Word → Option ℕ)
    (k : Fin (M.tapes+1)) (next : Fin (M.states+1))
    (t : Fin (M.tapes+1) → Word) (g f : ℕ) (out : Word)
    (npc : Fin (N.states+1)) (u : Fin (N.tapes+1) → Word)
    (output : Fin (N.tapes+1)) (v : Fin (N.tapes+1) → Word)
    (hN : N.runStore o g npc u = some (output,v))
    (hfinal : (composeProgram M N).run o f (.inr (k,next,.sweep output 0))
      (localPack M N t k v) = some out) :
    (composeProgram M N).run o (g+f) (.inr (k,next,.inner npc))
      (localPack M N t k u) = some out := by
  induction g generalizing npc u with
  | zero => simp [Machine.runStore] at hN
  | succ g ih =>
    rw [Nat.succ_add,Program.run]
    simp only [composeProgram]
    cases hp : N.program npc with
    | halt j =>
      simp only [Machine.runStore,hp,Option.some.injEq,Prod.mk.injEq] at hN
      rcases hN with ⟨rfl,rfl⟩
      have hz := Program.run_mono (composeProgram M N) o f g _ _ out hfinal
      simpa only [localPack_temp,Nat.add_comm] using hz
    | push j b q =>
      simp only [Machine.runStore,hp] at hN
      have hi := ih q (Function.update u j (b::u j)) hN
      rw [localPack_update] at hi
      simpa only [localPack_local] using hi
    | pop j q₀ q₁ q₂ =>
      cases hu : u j with
      | nil =>
        simp only [Machine.runStore,hp,hu] at hN
        simpa only [localPack_local,hu] using ih q₀ u hN
      | cons b bs =>
        simp only [Machine.runStore,hp,hu] at hN
        have hi := ih (if b then q₂ else q₁) (Function.update u j bs) hN
        rw [localPack_update] at hi
        cases b <;> simpa only [localPack_local,hu,Bool.false_eq_true,if_false,if_true] using hi
    | ask j q =>
      cases ho : o (u j) with
      | none => simp [Machine.runStore,hp,ho] at hN
      | some n =>
        simp only [Machine.runStore,hp,ho,Option.bind_some] at hN
        have hi := ih q (Function.update u j (unary n)) hN
        rw [localPack_update] at hi
        simpa only [localPack_local,ho,Option.bind_some] using hi

/-- One substituted call with a uniform query-length cap and explicit cost.
No part of the inner machine's scratch state survives the call. -/
theorem compose_call_run (M N : Machine) (o : Word → Option ℕ)
    (k : Fin (M.tapes+1)) (next : Fin (M.states+1))
    (t : Fin (M.tapes+1) → Word) (g f b cap : ℕ) (out answer : Word)
    (hb : ∀ q n, o q = some n → n ≤ b) (hlen : (t k).length ≤ cap)
    (hN : N.execute o g (t k) = some answer)
    (hcont : (composeProgram M N).run o f (.inl next)
      (outerPack M N (Function.update t k answer)) = some out) :
    (composeProgram M N).run o
      (g+(N.tapes+1)*(cap+g*(b+1)+1)+4*answer.length+2+f)
      (.inr (k,next,.inner 0)) (outerPack M N t) = some out := by
  let u : Fin (N.tapes+1) → Word := Function.update (fun _ => []) 0 (t k)
  obtain ⟨output,v,hstore,hw⟩ := N.runStore_of_run o g 0 u answer hN
  have hu : ∀ j, (u j).length ≤ cap := by
    intro j
    by_cases hj : j=0
    · subst j;simpa [u] using hlen
    · simp [u,Function.update_of_ne hj]
  have hv := N.runStore_length o b hb g 0 u cap hu output v hstore
  have hclean := compose_cleanup_run M N o k next output (cap+g*(b+1)) f out t v hv
    (by simpa only [hw] using hcont)
  have hsim := compose_inner_run M N o k next t g
    ((N.tapes+1)*(cap+g*(b+1)+1)+4*answer.length+2+f) out 0 u output v hstore
    (by simpa only [hw] using hclean)
  have he : localPack M N t k u = outerPack M N t := by
    rw [show localPack M N t k u = outerPack M N (Function.update t k (t k)) from
      localPack_zero M N t k (t k)]
    rw [Function.update_eq_self]
  simpa only [he,Nat.add_assoc] using hsim


theorem outerPack_update (M N : Machine) (t : Fin (M.tapes+1) → Word)
    (k : Fin (M.tapes+1)) (w : Word) :
    outerPack M N (Function.update t k w) = Function.update (outerPack M N t) (.inl k) w := by
  funext a
  cases a with
  | inl i =>
    by_cases hi : i=k
    · subst i;simp [outerPack]
    · simp [outerPack,hi]
  | inr i => simp [outerPack]

theorem store_update_bound [DecidableEq T] (t : T → Word) (L L' : ℕ)
    (ht : ∀ j, (t j).length ≤ L) (hL : L ≤ L') (k : T) (w : Word) (hw : w.length ≤ L') :
    ∀ j, (Function.update t k w j).length ≤ L' := by
  intro j
  by_cases hj : j=k
  · subst j;simpa using hw
  · simpa [Function.update_of_ne hj] using (ht j).trans hL

/-- Uniform adaptive composition of the actual word machines. The inner
machine may itself make arbitrarily adaptive calls to the literal oracle o'. -/
theorem compose_outer_run (M N : Machine) (o o' : Word → Option ℕ)
    (b b' cap g : ℕ)
    (hb : ∀ w n, o w = some n → n ≤ b)
    (hb' : ∀ w n, o' w = some n → n ≤ b')
    (hmap : ∀ w n, w.length ≤ cap → o w = some n → N.execute o' g w = some (unary n))
    (f : ℕ) (pc : Fin (M.states+1)) (t : Fin (M.tapes+1) → Word)
    (L : ℕ) (ht : ∀ j, (t j).length ≤ L) (hcap : L+f*(b+1) ≤ cap)
    (out : Word) (hM : M.run o f pc t = some out) :
    (composeProgram M N).run o'
      (f*(g+(N.tapes+1)*(cap+g*(b'+1)+1)+4*(b+1)+3)) (.inl pc)
      (outerPack M N t) = some out := by
  let H := g+(N.tapes+1)*(cap+g*(b'+1)+1)+4*(b+1)+3
  change (composeProgram M N).run o' (f*H) (.inl pc) (outerPack M N t) = some out
  have hH : 1 ≤ H := by dsimp [H];omega
  induction f generalizing pc t L with
  | zero => simp [Machine.run] at hM
  | succ f ih =>
    have hcap' : (L+(b+1))+f*(b+1) ≤ cap := by rw [Nat.succ_mul] at hcap;omega
    have hL : L ≤ L+(b+1) := by omega
    have hmain : ∀ q t', (∀ j, (t' j).length ≤ L+(b+1)) →
        M.run o f q t' = some out →
        (composeProgram M N).run o' (f*H) (.inl q) (outerPack M N t') = some out :=
      fun q t' ht' h' => ih q t' (L+(b+1)) ht' hcap' h'
    have pad : ∀ q v, (composeProgram M N).run o' (f*H+1) q v = some out →
        (composeProgram M N).run o' ((f+1)*H) q v = some out := by
      intro q v hv
      have hz := Program.run_mono (composeProgram M N) o' (f*H+1) (H-1) q v out hv
      have he : f*H+1+(H-1)=(f+1)*H := by rw [Nat.succ_mul];omega
      simpa only [he] using hz
    cases hp : M.program pc with
    | halt k =>
      simp only [Machine.run,hp,Option.some.injEq] at hM
      subst out
      have hs : (composeProgram M N).run o' 1 (.inl pc) (outerPack M N t) = some (t k) := by
        simp [Program.run,composeProgram,hp,outerPack]
      have hn : 1 ≤ (f+1)*H := by
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hz := Program.run_mono (composeProgram M N) o' 1 ((f+1)*H-1) _ _ _ hs
      simpa only [Nat.add_sub_of_le hn] using hz
    | push k bit q =>
      simp only [Machine.run,hp] at hM
      have ht' := store_update_bound t L (L+(b+1)) ht hL k (bit::t k)
        (by simp only [List.length_cons];have := ht k;omega)
      apply pad
      rw [Program.run]
      simp only [composeProgram,hp]
      rw [← outerPack_update]
      exact hmain q _ ht' hM
    | pop k q₀ q₁ q₂ =>
      apply pad
      rw [Program.run]
      simp only [composeProgram,hp,outerPack]
      cases htk : t k with
      | nil =>
        simp only [Machine.run,hp,htk] at hM
        simpa only [htk] using hmain q₀ t (fun j => (ht j).trans hL) hM
      | cons bit bs =>
        simp only [Machine.run,hp,htk] at hM
        have hbs : bs.length ≤ L+(b+1) := by have := ht k;simp only [htk,List.length_cons] at this;omega
        have ht' := store_update_bound t L (L+(b+1)) ht hL k bs hbs
        have hi := hmain (if bit then q₂ else q₁) (Function.update t k bs) ht' hM
        rw [outerPack_update] at hi
        cases bit <;> simpa only [htk,Bool.false_eq_true,if_false,if_true] using hi
    | ask k q =>
      cases ho : o (t k) with
      | none => simp [Machine.run,hp,ho] at hM
      | some n =>
        simp only [Machine.run,hp,ho,Option.bind_some] at hM
        have hn := hb _ _ ho
        have hlen : (t k).length ≤ cap := (ht k).trans (by omega)
        have hN := hmap (t k) n hlen ho
        have ht' := store_update_bound t L (L+(b+1)) ht hL k (unary n)
          (by simp [unary];omega)
        have hc := hmain q _ ht' hM
        have hcall := compose_call_run M N o' k q t g (f*H) b' cap out (unary n)
          hb' hlen hN hc
        have hs : (composeProgram M N).run o'
            (g+(N.tapes+1)*(cap+g*(b'+1)+1)+4*(unary n).length+2+f*H+1)
            (.inl pc) (outerPack M N t) = some out := by
          rw [Program.run]
          simpa only [composeProgram,hp,outerPack] using hcall
        have hlen' : (unary n).length ≤ b+1 := by simp [unary];omega
        let cost := g+(N.tapes+1)*(cap+g*(b'+1)+1)+4*(unary n).length+2+f*H+1
        have hcost : cost ≤ (f+1)*H := by
          rw [Nat.succ_mul]
          have hHdef : H = g+(N.tapes+1)*(cap+g*(b'+1)+1)+4*(b+1)+3 := rfl
          dsimp only [cost]
          omega
        have hz := Program.run_mono (composeProgram M N) o' cost ((f+1)*H-cost) _ _ _ hs
        simpa only [Nat.add_sub_of_le hcost] using hz


theorem Program.lower_execute [Fintype S] [Fintype T] [DecidableEq T]
    (P : Program S T) (s₀ : S) (t₀ : T) (o : Word → Option ℕ) (f : ℕ) (w : Word) :
    (P.lower s₀ t₀).execute o f w =
      P.run o f s₀ (Function.update (fun _ => []) t₀ w) := by
  have he : (Function.update (fun _ => []) t₀ w) ∘ (indexAtZero t₀).symm =
      Function.update (fun _ => []) 0 w := by
    rw [← update_relabel (indexAtZero t₀) (fun _ => []) t₀ w]
    simp only [indexAtZero_apply]
    rfl
  have hi := P.lower_run s₀ t₀ o f s₀ (Function.update (fun _ => []) t₀ w)
  simpa only [Machine.execute,indexAtZero_apply,he] using hi

theorem Machine.compose_execute (M N : Machine) (o o' : Word → Option ℕ)
    (b b' cap g f : ℕ)
    (hb : ∀ w n, o w = some n → n ≤ b)
    (hb' : ∀ w n, o' w = some n → n ≤ b')
    (hmap : ∀ w n, w.length ≤ cap → o w = some n → N.execute o' g w = some (unary n))
    (w out : Word) (hcap : w.length+f*(b+1) ≤ cap)
    (hM : M.execute o f w = some out) :
    (M.compose N).execute o'
      (f*(g+(N.tapes+1)*(cap+g*(b'+1)+1)+4*(b+1)+3)) w = some out := by
  rw [Machine.compose,Program.lower_execute]
  have ht : ∀ j, (Function.update (fun _ : Fin (M.tapes+1) => []) 0 w j).length ≤ w.length := by
    intro j;by_cases hj : j=0
    · subst j;simp
    · simp [Function.update_of_ne hj]
  have hi := compose_outer_run M N o o' b b' cap g hb hb' hmap f 0
    (Function.update (fun _ => []) 0 w) w.length ht hcap out hM
  have he : outerPack M N (Function.update (fun _ => []) 0 w) =
      Function.update (fun _ => []) (.inl 0) w := by
    rw [outerPack_update]
    have hzero : outerPack M N (fun _ => []) = (fun _ => []) := by
      funext a;cases a <;> rfl
    rw [hzero]
  simpa only [he] using hi

/-- An explicit polynomial for the literal simulation cost. The constants
include clearing every scratch tape and both physical answer transfers. -/
theorem compose_cost_bound (a r b c d b' R L : ℕ) :
    let f := a*(1+L)^r
    let cap := L+f*(b+1)
    let g := c*(1+cap)^d
    f*(g+R*(cap+g*(b'+1)+1)+4*(b+1)+3) ≤
      (a*(c*(a*(b+1)+2)^d+R*((a*(b+1)+2)+c*(a*(b+1)+2)^d*(b'+1)+1)+4*(b+1)+3)) *
        (1+L)^(r+(r+1)*(d+1)) := by
  dsimp only
  let P := 1+L
  let Q := P^(r+1)
  let D := a*(b+1)+2
  let Z := Q^(d+1)
  have hP : 1 ≤ P := by dsimp [P];omega
  have hQ : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hZ : 1 ≤ Z := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hPr : P^r ≤ Q := by
    dsimp only [Q]
    rw [pow_succ]
    simpa using Nat.mul_le_mul_left (P^r) hP
  have hL : L ≤ Q := by
    have hp : P ≤ Q := by
      dsimp only [Q]
      rw [pow_succ]
      have hn : 1 ≤ P^r := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
      simpa using Nat.mul_le_mul_right P hn
    dsimp only [P] at hp
    omega
  have hF : a*P^r*(b+1) ≤ (a*(b+1))*Q := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_left a hPr)
  have hcap : 1+(L+a*P^r*(b+1)) ≤ D*Q := by
    dsimp only [D]
    rw [Nat.add_mul]
    omega
  have hQZ : Q ≤ Z := by
    dsimp only [Z]
    rw [pow_succ]
    have hn : 1 ≤ Q^d := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    simpa using Nat.mul_le_mul_right Q hn
  have hQdZ : Q^d ≤ Z := by
    dsimp only [Z]
    rw [pow_succ]
    simpa using Nat.mul_le_mul_left (Q^d) hQ
  have hc : L+a*P^r*(b+1) ≤ D*Z :=
    (by omega : L+a*P^r*(b+1) ≤ D*Q).trans (Nat.mul_le_mul_left D hQZ)
  have hg₀ : c*(1+(L+a*P^r*(b+1)))^d ≤ (c*D^d)*Q^d := by
    simpa only [Nat.mul_pow,Nat.mul_assoc] using
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hcap d)
  have hg : c*(1+(L+a*P^r*(b+1)))^d ≤ (c*D^d)*Z :=
    hg₀.trans (Nat.mul_le_mul_left (c*D^d) hQdZ)
  have hgb := Nat.mul_le_mul_right (b'+1) hg
  have h1 : 1 ≤ 1*Z := by simpa using hZ
  have hinside : (L+a*P^r*(b+1))+c*(1+(L+a*P^r*(b+1)))^d*(b'+1)+1 ≤
      (D+c*D^d*(b'+1)+1)*Z := by
    simp only [Nat.add_mul]
    have hgb' : c*(1+(L+a*P^r*(b+1)))^d*(b'+1) ≤ (c*D^d*(b'+1))*Z := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hgb
    omega
  have hRi := Nat.mul_le_mul_left R hinside
  have hconst : 4*(b+1)+3 ≤ (4*(b+1)+3)*Z := by
    simpa using Nat.mul_le_mul_left (4*(b+1)+3) hZ
  have hH : c*(1+(L+a*P^r*(b+1)))^d +
      R*((L+a*P^r*(b+1))+c*(1+(L+a*P^r*(b+1)))^d*(b'+1)+1)+4*(b+1)+3 ≤
      (c*D^d+R*(D+c*D^d*(b'+1)+1)+4*(b+1)+3)*Z := by
    simpa only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] using
      Nat.add_le_add (Nat.add_le_add hg hRi) hconst
  have hh := Nat.mul_le_mul_left (a*P^r) hH
  have hp : P^r*Z = P^(r+(r+1)*(d+1)) := by
    dsimp only [Z,Q]
    rw [← pow_mul,← pow_add]
  have he : (a*P^r)*((c*D^d+R*(D+c*D^d*(b'+1)+1)+4*(b+1)+3)*Z) =
      (a*(c*D^d+R*(D+c*D^d*(b'+1)+1)+4*(b+1)+3))*P^(r+(r+1)*(d+1)) := by
    rw [← hp]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  exact hh.trans_eq he

/-- Genuine transitivity in the literal finite-control oracle model, for
counting oracles with fixed bounded answers (e.g. fixed counting moduli).
The theorem compiles the two witnessed machines; it does not assume a cost
witness for a black-box composite evaluator. -/
theorem PolyTuringLe.trans_bounded (A B C : CountingProblem)
    (hAB : PolyTuringLe A B) (hBC : PolyTuringLe B C)
    (b b' : ℕ) (hb : ∀ y, B.value y ≤ b) (hb' : ∀ z, C.value z ≤ b') :
    PolyTuringLe A C := by
  obtain ⟨hB,M,a,r,hM⟩ := hAB
  obtain ⟨hC,N,c,d,hN⟩ := hBC
  refine ⟨hC,M.compose N,
    a*(c*(a*(b+1)+2)^d+(N.tapes+1)*((a*(b+1)+2)+c*(a*(b+1)+2)^d*(b'+1)+1)+4*(b+1)+3),
    r+(r+1)*(d+1),?_⟩
  intro x
  let L := (A.encode x).length
  let f := a*(1+L)^r
  let cap := L+f*(b+1)
  let g := c*(1+cap)^d
  have ho : ∀ w n, standardOracle B w=some n → n ≤ b := by
    intro w n hn
    obtain ⟨y,_,hy⟩ := (hB w n).mp hn
    simpa only [hy] using hb y
  have ho' : ∀ w n, standardOracle C w=some n → n ≤ b' := by
    intro w n hn
    obtain ⟨z,_,hz⟩ := (hC w n).mp hn
    simpa only [hz] using hb' z
  have hmap : ∀ w n, w.length ≤ cap → standardOracle B w=some n →
      N.execute (standardOracle C) g w=some (unary n) := by
    intro w n hlen hn
    obtain ⟨y,he,hy⟩ := (hB w n).mp hn
    have hs : c*(1+(B.encode y).length)^d ≤ g := by
      dsimp only [g]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      simpa only [he] using Nat.add_le_add_left hlen 1
    have hh := N.execute_mono (standardOracle C) (c*(1+(B.encode y).length)^d)
      (g-c*(1+(B.encode y).length)^d) _ _ (hN y)
    rw [Nat.add_sub_of_le hs] at hh
    simpa only [he,hy] using hh
  let cost := f*(g+(N.tapes+1)*(cap+g*(b'+1)+1)+4*(b+1)+3)
  have hs := M.compose_execute N (standardOracle B) (standardOracle C) b b' cap g f
    ho ho' hmap (A.encode x) (unary (A.value x)) (by dsimp only [cap,L];omega) (hM x)
  have hbound := compose_cost_bound a r b c d b' (N.tapes+1) L
  have hh := (M.compose N).execute_mono (standardOracle C) cost
    (a*(c*(a*(b+1)+2)^d+(N.tapes+1)*((a*(b+1)+2)+c*(a*(b+1)+2)^d*(b'+1)+1)+4*(b+1)+3)*
      (1+L)^(r+(r+1)*(d+1))-cost) _ _ hs
  have hbnd : cost ≤ a*(c*(a*(b+1)+2)^d+(N.tapes+1)*((a*(b+1)+2)+c*(a*(b+1)+2)^d*(b'+1)+1)+4*(b+1)+3)*
      (1+L)^(r+(r+1)*(d+1)) := hbound
  rw [Nat.add_sub_of_le hbnd] at hh
  exact hh


end HomHardness
#print axioms HomHardness.Machine.compose

#print axioms HomHardness.compose_outer_run
#print axioms HomHardness.Machine.compose_execute
#print axioms HomHardness.compose_cost_bound
#print axioms HomHardness.PolyTuringLe.trans_bounded
