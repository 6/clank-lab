import HomPathSchedule

namespace HomHardness.Blocks.Serialize
open Function
inductive Tape (C W : Type) | count (c : C) | word (w : W) | scratch
  deriving DecidableEq, Fintype
variable {C W : Type} [DecidableEq C] [DecidableEq W]
open Tape

def state (v : C → ℕ) (ws : W → Word) : Store (Tape C W)
  | count c => List.replicate (v c) true
  | word w => ws w
  | scratch => []
def value (v : C → ℕ) (cs : List C) := (cs.map v).sum
def copies (dst : W) : List C → Block (Tape C W)
  | [] => .skip
  | c::cs => .seq (.copy (count c) (word dst) scratch) (copies dst cs)
variable {o : Word → Option ℕ}

theorem copies_exec (v : C → ℕ) (ws : W → Word) (dst : W) (cs : List C) :
    Executes o (copies dst cs) (state v ws) (5*value v cs+2*cs.length+1)
      (state v (update ws dst (List.replicate (value v cs) true ++ ws dst))) := by
  induction cs generalizing ws with
  | nil => simpa [copies,value] using Executes.skip (o := o) (state v ws)
  | cons c cs ih =>
    have hc := copy_exec (o := o) (count c) (word dst) scratch (by intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) (state v ws) rfl
    have hs : update (state v ws) (word dst) (state v ws (count c) ++ state v ws (word dst)) =
        state v (update ws dst (List.replicate (v c) true ++ ws dst)) := by
      funext t; cases t <;> simp [state,update_apply]
    rw [hs] at hc
    have h := Executes.seq hc (ih (update ws dst (List.replicate (v c) true ++ ws dst)))
    have he : state v (update (update ws dst (List.replicate (v c) true ++ ws dst)) dst
      (List.replicate (value v cs) true ++ (update ws dst (List.replicate (v c) true ++ ws dst)) dst)) =
        state v (update ws dst (List.replicate (value v (c::cs)) true ++ ws dst)) := by
      simp only [update_self,update_idem,value,List.map_cons,List.sum_cons]
      rw [Nat.add_comm (v c),List.replicate_add,List.append_assoc]
    rw [he] at h
    convert h using 1
    simp only [state,List.length_replicate,value,List.map_cons,List.sum_cons,List.length_cons]
    omega

def address (dst : W) (cs : List C) : Block (Tape C W) :=
  .seq (.push (word dst) false) (copies dst cs)

theorem literal (v : C → ℕ) (ws : W → Word) (dst : W) (w : Word) :
    Executes o (.literal (word dst) w) (state v ws) (w.length+1)
      (state v (update ws dst (w ++ ws dst))) := by
  have h := literal_exec (o := o) (state v ws) (word dst) w
  convert h using 1
  funext t; cases t <;> simp [state,update_apply]

theorem address_exec (v : C → ℕ) (ws : W → Word) (dst : W) (cs : List C) :
    Executes o (address dst cs) (state v ws) (5*value v cs+2*cs.length+2)
      (state v (update ws dst (unary (value v cs) ++ ws dst))) := by
  have hp' : Executes o (.push (word dst) false) (state v ws) 1
      (state v (update ws dst (false::ws dst))) := by
    convert Executes.push (word dst) false (state v ws) using 1
    funext t; cases t <;> simp [state,update_apply]
  have h := Executes.seq hp' (copies_exec (o := o) v (update ws dst (false::ws dst)) dst cs)
  convert h using 1
  · omega
  · simp [update_idem,unary,List.append_assoc]

def load (dst : C) : List C → Block (Tape C W)
  | [] => .skip
  | c::cs => .seq (.copy (count c) (count dst) scratch) (load dst cs)

theorem load_exec (v : C → ℕ) (ws : W → Word) (dst : C) (cs : List C)
    (hd : dst ∉ cs) :
    Executes o (load (W := W) dst cs) (state v ws) (5*value v cs+2*cs.length+1)
      (state (update v dst (value v cs+v dst)) ws) := by
  induction cs generalizing v with
  | nil => simpa [load,value] using Executes.skip (o := o) (state v ws)
  | cons c cs ih =>
    have hc : dst≠c := by simpa using (show dst≠c from fun he => hd (by simp [he]))
    have htail := (show dst∉cs from fun he => hd (by simp [he]))
    have h := copy_exec (o := o) (count c) (count dst) scratch
      (by intro h; exact hc (Tape.count.inj h).symm)
      (by intro h; cases h) (by intro h; cases h) (state v ws) rfl
    have hs : update (state v ws) (count dst)
        (state v ws (count c) ++ state v ws (count dst)) =
        state (update v dst (v c+v dst)) ws := by
      funext t; cases t with
      | count x =>
        by_cases hx : x=dst
        · subst x; simp only [update_self,state]; exact (List.replicate_add _ _ _).symm
        · simp only [state,update_of_ne hx,update_of_ne (show Tape.count x ≠ Tape.count dst from fun h => hx (Tape.count.inj h))]
      | word w => simp [state]
      | scratch => simp [state]
    rw [hs] at h
    have hrec := ih (update v dst (v c+v dst)) htail
    have hv : value (update v dst (v c+v dst)) cs=value v cs := by
      unfold value
      congr 1
      apply List.map_congr_left
      intro x hx
      exact update_of_ne (fun he : x=dst => htail (he ▸ hx)) _ _
    rw [hv] at hrec
    have he := Executes.seq h hrec
    convert he using 1
    · simp [load,value,state,List.length_replicate]; omega
    · simp [value,update_idem,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem erase_counter (v : C → ℕ) (ws : W → Word) (c : C) :
    Executes o (.erase (count c)) (state v ws) (2*v c+1) (state (update v c 0) ws) := by
  have h := erase_exec (o := o) (count c) (List.replicate (v c) true) (state v ws) rfl
  convert h using 1
  · simp
  · funext t; cases t with
    | count x => by_cases hx : x=c <;> simp [state,update_apply,hx]
    | word w => simp [state]
    | scratch => simp [state]


theorem read_exec (v : C → ℕ) (ws : W → Word) (src : W) (dst : C) (n : ℕ) (tail : Word)
    (hs : ws src=unary n++tail) (hd : v dst=0) :
    Executes o (.token (word src) (count dst) scratch) (state v ws) (4*n+5)
      (state (update v dst n) (update ws src tail)) := by
  have h := token_exec (o := o) (word src) (count dst) scratch
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    n tail (state v ws) hs rfl
  convert h using 1
  funext t
  cases t with
  | count c => by_cases hc : c=dst <;> simp [state,update_apply,hc,hd]
  | word w => simp [state,update_apply]
  | scratch => simp [state]

def loopCost (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1+(f k+loopCost f k)
def loopWord (f : ℕ → Word) : ℕ → Word
  | 0 => []
  | k+1 => loopWord f k++f k

theorem loop_exec (v : C → ℕ) (dst : W) (idx : C) (body : Block (Tape C W))
    (f : ℕ → Word) (cost : ℕ → ℕ)
    (hb : ∀ k ws, Executes o body (state (update v idx k) ws) (cost k)
      (state (update v idx k) (update ws dst (f k++ws dst)))) (k : ℕ) (ws : W → Word) :
    Executes o (.loop (count idx) body body) (state (update v idx k) ws) (loopCost cost k)
      (state (update v idx 0) (update ws dst (loopWord f k++ws dst))) := by
  induction k generalizing ws with
  | zero => simpa [loopCost,loopWord] using
      (Executes.done (o := o) (a := body) (b := body)
        (s := state (update v idx 0) ws) (by simp [state]))
  | succ k ih =>
    have hp : update (state (update v idx (k+1)) ws) (count idx) (List.replicate k true) =
        state (update v idx k) ws := by
      funext t
      cases t with
      | count c => by_cases hc : c=idx <;> simp [state,update_apply,hc]
      | word w => simp [state]
      | scratch => simp [state]
    have he := Executes.loopOne (o := o) (t := count idx)
      (by simp [state,List.replicate_succ]) (hp ▸ hb k ws)
      (ih (update ws dst (f k++ws dst)))
    simpa only [loopCost,loopWord,update_self,update_idem,List.append_assoc] using he

theorem loopWord_eq (f : ℕ → Word) (k : ℕ) :
    loopWord f k = (List.ofFn (fun i : Fin k => f i.val)).flatten := by
  induction k with
  | zero => simp [loopWord]
  | succ k ih => rw [loopWord,ih,List.ofFn_succ']; simp

theorem loopCost_bound (f : ℕ → ℕ) (k M : ℕ) (hf : ∀ i<k, f i≤M) :
    loopCost f k≤1+k*(M+1) := by
  induction k with
  | zero => simp [loopCost]
  | succ k ih =>
    have h := ih (fun i hi => hf i (by omega))
    have hlast := hf k (by omega)
    simp only [loopCost]
    nlinarith

end HomHardness.Blocks.Serialize
