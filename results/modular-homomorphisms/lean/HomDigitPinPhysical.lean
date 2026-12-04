import HomDigitPinArray
import HomPhysicalLabels
import HomBlockFrame

namespace HomDigitLabels.PinPhysical
open HomHardness HomHardness.Blocks Function HomDigits
open Physical (ones)
variable {b h n : ℕ} {o : Word → Option ℕ}

abbrev Tape (b : ℕ) := Physical.Tape b ⊕ Fin 3
def embed : Physical.Tape b → Tape b := Sum.inl
def state (x : ℕ) (c : Fin b → ℕ) (w src bad rem : Word) (l : ℕ := 0) : Store (Tape b)
  | .inl t => Physical.state x c w l 0 t
  | .inr j => if j=0 then src else if j=1 then bad else rem

theorem diff_exec (x : ℕ) (c : Fin b → ℕ) (w src bad rem : Word)
    (j : Fin b) (reverse : Bool) :
    Executes o
      ((if reverse then Physical.diff .x (.boundary j) else Physical.diff (.boundary j) .x).reindex embed)
      (state x c w src bad rem)
      (if reverse then Physical.termFuel x (c j) else Physical.termFuel (c j) x)
      (state x c w src bad rem (if reverse then x-c j else c j-x)) := by
  have he : Injective (embed : Physical.Tape b → Tape b) := Sum.inl_injective
  have frame (k : ℕ) : extend embed (Physical.state x c w k 0)
      (state x c w src bad rem) = state x c w src bad rem k := by
    funext t
    rcases t with t|t
    · exact he.extend_apply _ _ t
    · exact extend_apply' _ _ _ (by rintro ⟨a,ha⟩; cases ha)
  cases reverse
  · have hh := (Physical.diff_exec (o:=o) x c w j (.boundary j) .x (c j) x
      (.inr rfl) (.inl rfl) rfl rfl).reindex embed he (state x c w src bad rem)
    simpa only [Bool.false_eq_true,if_false,Physical.termFuel,frame] using hh
  · have hh := (Physical.diff_exec (o:=o) x c w j .x (.boundary j) x (c j)
      (.inl rfl) (.inr rfl) rfl rfl).reindex embed he (state x c w src bad rem)
    simpa only [if_true,Physical.termFuel,frame] using hh

def le (j : Fin b) (reverse : Bool) (yes no : Block (Tape b)) : Block (Tape b) :=
  .seq ((if reverse then Physical.diff .x (.boundary j) else Physical.diff (.boundary j) .x).reindex embed)
    (.branch (embed .left) yes
      (.seq (.erase (embed .left)) no) (.seq (.erase (embed .left)) no))

theorem le_exec (j : Fin b) (reverse : Bool) (yes no : Block (Tape b))
    (x : ℕ) (c : Fin b → ℕ) (w src bad rem : Word) (K : ℕ) (out : Store (Tape b))
    (hy : (if reverse then x≤c j else c j≤x) → ∃ k≤K, Executes o yes (state x c w src bad rem) k out)
    (hn : ¬(if reverse then x≤c j else c j≤x) → ∃ k≤K, Executes o no (state x c w src bad rem) k out) :
    ∃ k≤20*(x+c j+1)+K,
      Executes o (le j reverse yes no) (state x c w src bad rem) k out := by
  let a := if reverse then x else c j
  let d := if reverse then c j else x
  have hd := diff_exec (o:=o) x c w src bad rem j reverse
  have hc : (if reverse then Physical.termFuel x (c j) else Physical.termFuel (c j) x)
      ≤ 13*(x+c j+1) := by cases reverse <;> simp [Physical.termFuel] <;> omega
  have hz : (if reverse then x-c j else c j-x)=a-d := by cases reverse <;> rfl
  rw [hz] at hd
  by_cases hh : a≤d
  · have hh' : a-d=0 := by omega
    rw [hh'] at hd
    obtain ⟨k,hk,he⟩ := hy (by cases reverse <;> simpa [a,d] using hh)
    have hb := Executes.empty (o:=o) (t:=embed (Physical.Tape.left : Physical.Tape b))
      (b:=Block.seq (.erase (embed .left)) no) (c:=Block.seq (.erase (embed .left)) no)
      (show state x c w src bad rem 0 (embed .left)=[] by rfl) he
    exact ⟨_,by omega,Executes.seq hd hb⟩
  · let z := a-d-1
    have hp : a-d=z+1 := by omega
    let s := update (state x c w src bad rem (a-d)) (embed .left) (ones z)
    have hs : state x c w src bad rem (a-d) (embed .left)=true::ones z := by
      change ones (a-d)=_
      rw [hp]
      simp [ones,List.replicate_succ]
    have he := erase_exec (o:=o) (embed (Physical.Tape.left : Physical.Tape b)) (ones z) s
      (by simp [s])
    have hout : update s (embed .left) []=state x c w src bad rem := by
      funext t
      rcases t with t|t
      · cases t <;> simp [s,embed,state,Physical.state,ones]
      · simp [s,embed,state]
    rw [hout,Physical.ones_length] at he
    obtain ⟨k,hk,he'⟩ := hn (by cases reverse <;> simpa [a,d] using hh)
    have hbody := Executes.seq he he'
    have hb := Executes.one (o:=o) (a:=yes)
      (b:=Block.seq (.erase (embed .left)) no) hs hbody
    refine ⟨_,?_,Executes.seq hd hb⟩
    have hz' : z≤x+c j := by dsimp [z,a,d]; cases reverse <;> simp <;> omega
    omega

/-- Both comparisons are actual unary tape computations; the branch history is
finite control. Held coordinates, source suffix and all other tapes are preserved. -/
def dispatch (js : List (Fin b)) (next : List (Bool × Bool) → Block (Tape b)) : Block (Tape b) :=
  match js with
  | [] => next []
  | j::js => le j false
      (le j true (dispatch js (fun ms => next ((true,true)::ms)))
        (dispatch js (fun ms => next ((true,false)::ms))))
      (le j true (dispatch js (fun ms => next ((false,true)::ms)))
        (dispatch js (fun ms => next ((false,false)::ms))))

def mask (x : ℕ) (c : Fin b → ℕ) (js : List (Fin b)) : List (Bool × Bool) :=
  js.map fun j => (decide (c j≤x),decide (x≤c j))

theorem dispatch_exec (js : List (Fin b)) (next : List (Bool × Bool) → Block (Tape b))
    (x : ℕ) (c : Fin b → ℕ) (w src bad rem : Word) (K m : ℕ)
    (hx : x≤m) (hc : ∀ j∈js,c j≤m) (out : Store (Tape b))
    (hn : ∃ k≤K, Executes o (next (mask x c js)) (state x c w src bad rem) k out) :
    ∃ k≤js.length*(80*(m+1))+K,
      Executes o (dispatch js next) (state x c w src bad rem) k out := by
  induction js generalizing next with
  | nil => simpa [dispatch,mask] using hn
  | cons j js ih =>
    have hj := hc j (by simp)
    have htail : ∀ z∈js,c z≤m := fun z hz => hc z (by simp [hz])
    have step (q r : Bool) (h₁ : decide (c j≤x)=q) (h₂ : decide (x≤c j)=r) :
        ∃ k≤js.length*(80*(m+1))+K,
          Executes o (dispatch js (fun ms => next ((q,r)::ms))) (state x c w src bad rem) k out := by
      apply ih _ htail
      simpa [mask,h₁,h₂] using hn
    have one (q : Bool) (hq : decide (c j≤x)=q) :
        ∃ k≤20*(x+c j+1)+(js.length*(80*(m+1))+K),
          Executes o
            (le j true (dispatch js (fun ms=>next ((q,true)::ms)))
              (dispatch js (fun ms=>next ((q,false)::ms))))
            (state x c w src bad rem) k out := by
      apply le_exec
      · intro h; simp only [if_true] at h; exact step q true hq (by simp [h])
      · intro h; simp only [if_true] at h; exact step q false hq (by simp [h])
    obtain ⟨k,hk,he⟩ := le_exec (o:=o) j false
      (le j true (dispatch js (fun ms=>next ((true,true)::ms))) (dispatch js (fun ms=>next ((true,false)::ms))))
      (le j true (dispatch js (fun ms=>next ((false,true)::ms))) (dispatch js (fun ms=>next ((false,false)::ms))))
      x c w src bad rem _ out
      (fun hh=>one true (by simpa using hh)) (fun hh=>one false (by simpa using hh))
    refine ⟨k,?_,he⟩
    simp only [List.length_cons]
    nlinarith

def maskCoord (ms : List (Bool × Bool)) (i : ℕ) : ℕ :=
  if (ms[i]?.getD (false,false)).1 then 0 else 2

def localColours (pairs : Fin b → Fin h × Fin h) (ms : List (Bool × Bool))
    (p : Option (Fin h)) (r : ℕ) : List (Fin h) :=
  p.toList ++ (List.ofFn fun i : Fin b => i).flatMap fun (i : Fin b) =>
    if (ms[i.val]?.getD (false,false))=(true,true) then
      (if cuts (maskCoord ms) 1 i=r then [(pairs i).1] else []) ++
      (if cuts (maskCoord ms) 1 i.succ=r then [(pairs i).2] else [])
    else []

def localWord (pairs : Fin b → Fin h × Fin h) (ms : List (Bool × Bool))
    (p : Option (Fin h)) : Option Word :=
  PinArray.wordFold (List.ofFn fun r : Fin (cuts (maskCoord ms) 1 b+1) =>
    (PinArray.colourResult (localColours pairs ms p r)).map HomRelCode.optCode)

theorem mask_get (x : ℕ) (c : Fin b → ℕ) (i : Fin b) :
    ((mask x c (List.ofFn id))[i.val]?.getD (false,false)) =
      (decide (c i≤x),decide (x≤c i)) := by
  simp [mask,List.map_ofFn]

theorem cuts_mask (x : ℕ) (c : Fin b → ℕ) (k : ℕ) (hk : k≤b) :
    cuts (maskCoord (mask x c (List.ofFn id))) 1 k =
      cuts (fun j => if hj:j<b then c ⟨j,hj⟩ else 0) x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cuts,cuts,ih (by omega)]
    have hh := mask_get x c (⟨k,by omega⟩ : Fin b)
    dsimp [maskCoord]
    rw [hh]
    simp only [dif_pos (show k<b by omega)]
    by_cases he : c ⟨k,by omega⟩≤x <;> simp [he]

theorem localColours_eq (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (x : Fin n) (r : Fin (cuts (coords g) x b+1)) :
    localColours (fun i => ((g i).low,(g i).high))
      (mask x (fun i => (g i).coordinate) (List.ofFn id)) (v x) r =
      PinArray.colours g v x r := by
  unfold localColours PinArray.colours
  congr 1
  congr 1
  funext i
  rw [mask_get]
  have hc (k : ℕ) (hk : k≤b) :
      cuts (maskCoord (mask x (fun i => (g i).coordinate) (List.ofFn id))) 1 k =
        cuts (coords g) x k := cuts_mask x (fun i => (g i).coordinate) k hk
  rw [hc i (by omega),hc i.succ (by omega)]
  have he : (decide ((g i).coordinate.val≤x.val),decide (x.val≤(g i).coordinate.val))=(true,true)
      ↔ (g i).coordinate=x := by
    simp only [Prod.mk.injEq,decide_eq_true_eq,Fin.ext_iff]
    omega
  simp only [he]



theorem ofFn_congr_size {A : Type} {k l : ℕ} (f : Fin k → A) (g : Fin l → A)
    (he : k=l) (hf : ∀ i, f i=g (Fin.cast he i)) : List.ofFn f=List.ofFn g := by
  subst l
  congr 1
  funext i
  exact hf i

theorem localWord_eq (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (x : Fin n) :
    localWord (fun i => ((g i).low,(g i).high))
      (mask x (fun i => (g i).coordinate) (List.ofFn id)) (v x) =
      PinArray.segmentWord g v x := by
  unfold localWord PinArray.segmentWord
  congr 1
  have he := congrArg (·+1) (cuts_mask x (fun i => (g i).coordinate) b le_rfl)
  apply ofFn_congr_size _ _ he
  intro i
  congr 2
  exact localColours_eq g v x (Fin.cast he i)

def result (q : Option Word) (w bad : Word) : Word × Word :=
  match q with | none => (w,true::bad) | some u => (u.reverse++w,bad)

def emit (q : Option Word) : Block (Tape b) :=
  match q with
  | none => .push (.inr 1) true
  | some u => .literal (embed .output) u.reverse

def emitCost (q : Option Word) : ℕ :=
  match q with | none => 1 | some u => u.length+1

theorem emit_exec (q : Option Word) (x : ℕ) (c : Fin b → ℕ) (w src bad rem : Word) :
    Executes o (emit q) (state x c w src bad rem) (emitCost q)
      (state x c (result q w bad).1 src (result q w bad).2 rem) := by
  cases q with
  | none =>
    have he := Executes.push (o:=o) (Sum.inr (1 : Fin 3) : Tape b) true (state x c w src bad rem)
    convert he using 1
    funext t; rcases t with t|t
    · rfl
    · fin_cases t <;> simp [state,result]
  | some u =>
    have he := literal_exec (o:=o) (state x c w src bad rem) (embed .output) u.reverse
    rw [List.length_reverse] at he
    convert he using 1
    funext t; rcases t with t|t
    · cases t <;> simp [state,embed,Physical.state,result]
    · rfl

def selector : List (Option Word) → Block (Tape b)
  | [] => .skip
  | q::qs => .branch (.inr 0) .skip (emit q) (selector qs)

theorem selector_exec (qs : List (Option Word)) (i : Fin qs.length)
    (x : ℕ) (c : Fin b → ℕ) (w tail bad rem : Word) :
    Executes o (selector qs) (state x c w (unary i.val++tail) bad rem)
      (i.val+1+emitCost qs[i])
      (state x c (result qs[i] w bad).1 tail (result qs[i] w bad).2 rem) := by
  induction qs with
  | nil => exact Fin.elim0 i
  | cons q qs ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      have he := emit_exec (o:=o) q x c w tail bad rem
      have hu : update (state x c w (unary 0++tail) bad rem) (.inr 0) tail =
          state x c w tail bad rem := by
        funext t; rcases t with t|t
        · rfl
        · fin_cases t <;> simp [state]
      have hh := Executes.zero (o:=o) (a:=Block.skip) (c:=selector qs)
        (show state x c w (unary 0++tail) bad rem 0 (.inr 0)=false::tail by rfl)
        (by rw [hu]; exact he)
      simpa [selector] using hh
    | succ i =>
      let j : Fin qs.length := ⟨i,by simpa using hi⟩
      have he := ih j
      have hu : update (state x c w (unary (i+1)++tail) bad rem) (.inr 0) (unary i++tail) =
          state x c w (unary i++tail) bad rem := by
        funext t; rcases t with t|t
        · rfl
        · fin_cases t <;> simp [state]
      have hh := Executes.one (o:=o) (a:=Block.skip) (b:=emit q)
        (show state x c w (unary (i+1)++tail) bad rem 0 (.inr 0)=true::(unary i++tail)
          by simp [state,unary,List.replicate_succ])
        (by rw [hu]; exact he)
      convert hh using 1
      simp [selector,j]
      omega

def decode (lookup : Option (Fin h) → Option Word) : Block (Tape b) :=
  .branch (.inr 0) .skip (emit (lookup none))
    (selector (List.ofFn fun a => lookup (some a)))

def decodeCost (lookup : Option (Fin h) → Option Word) : Option (Fin h) → ℕ
  | none => 1+emitCost (lookup none)
  | some a => a.val+2+emitCost (lookup (some a))

theorem decode_exec (lookup : Option (Fin h) → Option Word) (p : Option (Fin h))
    (x : ℕ) (c : Fin b → ℕ) (w tail bad rem : Word) :
    Executes o (decode lookup) (state x c w (HomRelCode.optCode p++tail) bad rem)
      (decodeCost lookup p)
      (state x c (result (lookup p) w bad).1 tail (result (lookup p) w bad).2 rem) := by
  have hu (src tail : Word) :
      update (state x c w src bad rem) (.inr 0) tail=state x c w tail bad rem := by
    funext t; rcases t with t|t
    · rfl
    · fin_cases t <;> simp [state]
  cases p with
  | none =>
    have hh := Executes.zero (o:=o) (a:=Block.skip)
      (c:=selector (List.ofFn fun a => lookup (some a)))
      (show state x c w (HomRelCode.optCode (none : Option (Fin h))++tail) bad rem 0 (.inr 0)
        =false::tail by rfl)
      (by rw [hu]; exact emit_exec (lookup none) x c w tail bad rem)
    exact hh
  | some a =>
    let i : Fin (List.ofFn fun a => lookup (some a)).length := ⟨a.val,by simp⟩
    have hs := selector_exec (o:=o) (List.ofFn fun a => lookup (some a)) i x c w tail bad rem
    have hh := Executes.one (o:=o) (a:=Block.skip) (b:=emit (lookup none))
      (show state x c w (HomRelCode.optCode (some a)++tail) bad rem 0 (.inr 0)
        =true::(unary a.val++tail) by rfl)
      (by rw [hu]; simpa [i] using hs)
    convert hh using 1
    simp [decode,decodeCost,i]
    omega

theorem wordFold_length (ws : List (Option Word)) (L : ℕ)
    (hw : ∀ q∈ws,∀ u,q=some u → u.length≤L) (u : Word)
    (hu : PinArray.wordFold ws=some u) : u.length≤ws.length*L := by
  induction ws generalizing u with
  | nil => simp [PinArray.wordFold] at hu; subst u; simp
  | cons q qs ih =>
    cases q with
    | none => simp [PinArray.wordFold] at hu
    | some v =>
      cases hr : PinArray.wordFold qs with
      | none => simp [PinArray.wordFold,hr] at hu
      | some z =>
        have he : v++z=u := by simpa [PinArray.wordFold,hr] using hu
        subst u
        have hv := hw (some v) (by simp) v rfl
        have hz := ih (fun q hq => hw q (by simp [hq])) z hr
        simp only [List.length_append,List.length_cons]
        nlinarith

theorem localWord_length (pairs : Fin b → Fin h × Fin h) (ms : List (Bool × Bool))
    (p : Option (Fin h)) (u : Word) (hu : localWord pairs ms p=some u) :
    u.length≤(b+1)*(h+2) := by
  have hh := wordFold_length _ (h+2) (fun q hq v hv => ?_) u hu
  · simp only [List.length_ofFn] at hh
    have hc := PinArray.cuts_le (maskCoord ms) 1 b
    nlinarith
  · obtain ⟨r,hr⟩ := List.mem_ofFn.mp hq
    cases hc : PinArray.colourResult (localColours pairs ms p r) with
    | none => simp [hc] at hr; subst q; simp_all
    | some a =>
      simp only [hc,Option.map_some] at hr
      have he : HomRelCode.optCode a=v := Option.some.inj (hr.trans hv)
      subst v
      cases a with
      | none => simp [HomRelCode.optCode]
      | some a => have ha := a.isLt; simp [HomRelCode.optCode,HomRelCode.vertexCode,unary]

def column (pairs : Fin b → Fin h × Fin h) : Block (Tape b) :=
  dispatch (List.ofFn id) (fun ms => decode (localWord pairs ms))

theorem column_exec (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (x : Fin n) (w tail bad rem : Word) :
    ∃ k≤80*b*(n+1)+h+3+(b+1)*(h+2),
      Executes o (column (fun i => ((g i).low,(g i).high)))
        (state x (fun i=>(g i).coordinate) w (HomRelCode.optCode (v x)++tail) bad rem) k
        (state x (fun i=>(g i).coordinate) (result (PinArray.segmentWord g v x) w bad).1
          tail (result (PinArray.segmentWord g v x) w bad).2 rem) := by
  let lookup := localWord (fun i => ((g i).low,(g i).high))
    (mask x (fun i => (g i).coordinate) (List.ofFn id))
  have he := decode_exec (o:=o) lookup (v x) x (fun i=>(g i).coordinate) w tail bad rem
  have hl : lookup (v x)=PinArray.segmentWord g v x := localWord_eq g v x
  rw [hl] at he
  have hb : decodeCost lookup (v x)≤h+3+(b+1)*(h+2) := by
    have hh : emitCost (lookup (v x))≤(b+1)*(h+2)+1 := by
      cases hu : lookup (v x) with
      | none => simp [emitCost]
      | some u =>
        have hz := localWord_length (fun i => ((g i).low,(g i).high)) _ (v x) u hu
        simp only [emitCost]
        omega
    cases hv : v x with
    | none => simp [decodeCost,hv] at *; omega
    | some a => have ha:=a.isLt; simp [decodeCost,hv] at *; omega
  obtain ⟨k,hk,he'⟩ := dispatch_exec (o:=o) (List.ofFn id)
    (fun ms => decode (localWord (fun i => ((g i).low,(g i).high)) ms))
    x (fun i=>(g i).coordinate) w (HomRelCode.optCode (v x)++tail) bad rem
    (h+3+(b+1)*(h+2)) n (by omega) (fun j _ => Nat.le_of_lt (g j).coordinate.isLt)
    _ ⟨_,hb,he⟩
  refine ⟨k,?_,he'⟩
  simp only [List.length_ofFn] at hk
  nlinarith

def scan (pairs : Fin b → Fin h × Fin h) : Block (Tape b) :=
  .loop (.inr 2) .skip (.seq (column pairs) (.push (embed .x) true))

def batchResult : List (Option Word) → Word → Word → Word × Word
  | [],w,bad => (w,bad)
  | q::qs,w,bad => batchResult qs (result q w bad).1 (result q w bad).2

def columnBound (b h n : ℕ) : ℕ := 80*b*(n+1)+h+3+(b+1)*(h+2)

theorem scan_exec (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (xs : List (Fin n)) (x : ℕ)
    (hx : ∀ i : Fin xs.length,(xs[i]).val=x+i.val)
    (w tail bad : Word) :
    ∃ k≤xs.length*(columnBound b h n+2)+1,
      Executes o (scan (fun i => ((g i).low,(g i).high)))
        (state x (fun i=>(g i).coordinate) w
          (xs.flatMap (fun y => HomRelCode.optCode (v y))++tail) bad (ones xs.length)) k
        (state (x+xs.length) (fun i=>(g i).coordinate)
          (batchResult (xs.map (PinArray.segmentWord g v)) w bad).1 tail
          (batchResult (xs.map (PinArray.segmentWord g v)) w bad).2 []) := by
  induction xs generalizing x w bad with
  | nil =>
    refine ⟨1,by simp,?_⟩
    simpa [scan,batchResult,ones] using
      (Executes.done (o:=o) (a:=Block.skip)
        (b:=Block.seq (column (fun i => ((g i).low,(g i).high))) (.push (embed .x) true))
        (show state x (fun i=>(g i).coordinate) w tail bad (ones 0) 0 (.inr 2)=[] by rfl))
  | cons y ys ih =>
    have hy : y.val=x := by simpa using hx ⟨0,by simp⟩
    have htail : ∀ i : Fin ys.length,(ys[i]).val=(x+1)+i.val := by
      intro i
      have hh := hx ⟨i.val+1,by simp⟩
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
    let c := fun i => (g i).coordinate.val
    let src := ys.flatMap (fun y => HomRelCode.optCode (v y))++tail
    let a := result (PinArray.segmentWord g v y) w bad
    obtain ⟨k,hk,he⟩ := column_exec (o:=o) g v y w src bad (ones ys.length)
    rw [hy] at he
    have hp := Executes.push (o:=o) (embed (Physical.Tape.x : Physical.Tape b)) true
      (state x c a.1 src a.2 (ones ys.length))
    have hu : update (state x c a.1 src a.2 (ones ys.length)) (embed .x)
        (true::ones x)=state (x+1) c a.1 src a.2 (ones ys.length) := by
      funext t; rcases t with t|t
      · cases t <;> simp [embed,state,Physical.state,ones,List.replicate_succ]
      · rfl
    change Executes _ _ _ _ (update _ (embed .x) (true::ones x)) at hp
    rw [hu] at hp
    have hb := Executes.seq he hp
    obtain ⟨j,hj,hr⟩ := ih (x+1) htail a.1 a.2
    let s := state x c w ((y::ys).flatMap (fun z=>HomRelCode.optCode (v z))++tail)
      bad (ones (y::ys).length)
    have hs : s (.inr 2)=true::ones ys.length := by
      simp [s,state,ones,List.replicate_succ]
    have hs' : update s (.inr 2) (ones ys.length) =
        state x c w (HomRelCode.optCode (v y)++src) bad (ones ys.length) := by
      funext t; rcases t with t|t
      · cases t <;> simp [s,state,Physical.state,src,List.append_assoc]
      · fin_cases t <;> simp [s,state,src,List.append_assoc]
    rw [←hs'] at hb
    have hh := Executes.loopOne (o:=o) (a:=Block.skip) hs hb hr
    refine ⟨1+(k+1+j),?_,?_⟩
    · change 1+(k+1+j)≤_
      unfold columnBound at *
      simp only [List.length_cons]
      nlinarith
    · simpa [scan,s,src,c,a,batchResult,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem batchResult_some (qs : List (Option Word)) (u w bad : Word)
    (hq : PinArray.wordFold qs=some u) :
    batchResult qs w bad=(u.reverse++w,bad) := by
  induction qs generalizing u w bad with
  | nil => simp [PinArray.wordFold] at hq; subst u; rfl
  | cons q qs ih =>
    cases q with
    | none => simp [PinArray.wordFold] at hq
    | some v =>
      cases hh : PinArray.wordFold qs with
      | none => simp [PinArray.wordFold,hh] at hq
      | some z =>
        have he : v++z=u := by simpa [PinArray.wordFold,hh] using hq
        subst u
        simpa [batchResult,result,List.reverse_append,List.append_assoc] using
          ih z (v.reverse++w) bad hh

theorem batchResult_bad_length (qs : List (Option Word)) (w bad : Word) :
    (batchResult qs w bad).2.length=bad.length+qs.count none := by
  induction qs generalizing w bad with
  | nil => simp [batchResult]
  | cons q qs ih =>
    rw [batchResult,ih]
    cases q <;> simp [result,List.count_cons]
    omega

theorem batchResult_conflict (qs : List (Option Word)) (w bad : Word)
    (hq : PinArray.wordFold qs=none) : (batchResult qs w bad).2≠[] := by
  have hh := PinArray.wordFold_none qs
  have hm := hh.mp hq
  have hp : 0<qs.count none := List.count_pos_iff.mpr hm
  have hz := batchResult_bad_length qs w bad
  intro he
  rw [he] at hz
  simp at hz
  omega

def results (g : Fin b → DifferenceGuess (Fin h) n) (v : Fin n → Option (Fin h))
    (w bad : Word) : Word × Word :=
  batchResult (List.ofFn (PinArray.segmentWord g v)) w bad

def fuel (b h n : ℕ) : ℕ := n*(columnBound b h n+2)+1

theorem physical_pins (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (w tail bad : Word) :
    ∃ k≤fuel b h n,
      Executes o (scan (fun i => ((g i).low,(g i).high)))
        (state 0 (fun i=>(g i).coordinate) w
          ((List.ofFn v).flatMap HomRelCode.optCode++tail) bad (ones n)) k
        (state n (fun i=>(g i).coordinate) (results g v w bad).1 tail
          (results g v w bad).2 []) := by
  have hh := scan_exec (o:=o) g v (List.ofFn id) 0 (by intro i; simp) w tail bad
  have hs : List.ofFn v=(List.ofFn id).map v := by simp [List.map_ofFn]
  rw [hs,List.flatMap_map]
  simpa [fuel,results,List.map_ofFn] using hh

theorem physical_success (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (u : Word) (hu : PinArray.pinWord g v=some u)
    (w tail bad : Word) :
    ∃ k≤fuel b h n,
      Executes o (scan (fun i => ((g i).low,(g i).high)))
        (state 0 (fun i=>(g i).coordinate) w
          ((List.ofFn v).flatMap HomRelCode.optCode++tail) bad (ones n)) k
        (state n (fun i=>(g i).coordinate) (u.reverse++w) tail bad []) := by
  have hr := batchResult_some (List.ofFn (PinArray.segmentWord g v)) u w bad hu
  simpa [results,hr] using physical_pins (o:=o) g v w tail bad

theorem physical_conflict (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (hu : PinArray.pinWord g v=none) (w tail bad : Word) :
    (results g v w bad).2≠[] ∧
    ∃ k≤fuel b h n,
      Executes o (scan (fun i => ((g i).low,(g i).high)))
        (state 0 (fun i=>(g i).coordinate) w
          ((List.ofFn v).flatMap HomRelCode.optCode++tail) bad (ones n)) k
        (state n (fun i=>(g i).coordinate) (results g v w bad).1 tail
          (results g v w bad).2 []) :=
  ⟨batchResult_conflict _ w bad hu,physical_pins g v w tail bad⟩

theorem fuel_quadratic (b h n : ℕ) :
    fuel b h n≤(80*b+h+6+(b+1)*(h+2))*(n+1)^2 := by
  let A := 80*b
  let B := h+5+(b+1)*(h+2)
  have hh : n*(A*(n+1)+B)+1≤(A+B+1)*(n+1)^2 := by
    have ha := Nat.mul_le_mul_left A (show n*(n+1)≤(n+1)^2 by nlinarith)
    have hb := Nat.mul_le_mul_left B (show n≤(n+1)^2 by nlinarith)
    nlinarith
  dsimp [A,B] at hh
  unfold fuel columnBound
  nlinarith [hh]

theorem physical_empty (g : Fin b → DifferenceGuess (Fin h) 0)
    (w tail bad : Word) :
    Executes o (scan (fun i => ((g i).low,(g i).high)))
      (state 0 (fun i=>(g i).coordinate) w tail bad []) 1
      (state 0 (fun i=>(g i).coordinate) w tail bad []) := by
  exact Executes.done rfl

def noQuery {T : Type} : Block T → Prop
  | .skip | .push .. => True
  | .query .. => False
  | .seq a b => noQuery a ∧ noQuery b
  | .branch _ a b c => noQuery a ∧ noQuery b ∧ noQuery c
  | .loop _ a b => noQuery a ∧ noQuery b

theorem noQuery_reindex {T U : Type} (e : T → U) (c : Block T) :
    noQuery (c.reindex e)↔noQuery c := by
  induction c <;> simp [Block.reindex,noQuery, *]

theorem literal_noQuery {T : Type} (t : T) (w : Word) : noQuery (.literal t w) := by
  induction w <;> simp [Block.literal,noQuery, *]

theorem diff_noQuery (a d : Physical.Tape b) : noQuery (Physical.diff a d) := by
  simp [Physical.diff,Block.copy,Block.move,Block.fork,Block.dropBy,Block.popOne,noQuery]

theorem le_noQuery (j : Fin b) (r : Bool) (yes no : Block (Tape b))
    (hy : noQuery yes) (hn : noQuery no) : noQuery (le j r yes no) := by
  unfold le
  simp only [noQuery,noQuery_reindex]
  cases r <;> simp [Block.erase,noQuery,diff_noQuery,hy,hn]

theorem dispatch_noQuery (js : List (Fin b)) (next : List (Bool × Bool) → Block (Tape b))
    (hn : ∀ ms,noQuery (next ms)) : noQuery (dispatch js next) := by
  induction js generalizing next with
  | nil => exact hn []
  | cons j js ih =>
    apply le_noQuery
    · apply le_noQuery <;> apply ih <;> exact fun ms=>hn _
    · apply le_noQuery <;> apply ih <;> exact fun ms=>hn _

theorem emit_noQuery (q : Option Word) : noQuery (emit (b:=b) q) := by
  cases q <;> simp [emit,noQuery,literal_noQuery]

theorem selector_noQuery (qs : List (Option Word)) : noQuery (selector (b:=b) qs) := by
  induction qs <;> simp [selector,noQuery,emit_noQuery, *]

theorem scan_noQuery (pairs : Fin b → Fin h × Fin h) : noQuery (scan pairs) := by
  unfold scan column
  simp only [noQuery,true_and,and_true]
  apply dispatch_noQuery
  intro ms
  simp [decode,noQuery,emit_noQuery,selector_noQuery]

theorem results_success_iff (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h)) (w : Word) :
    (results g v w []).2=[] ↔ PinArray.pinWord g v≠none := by
  constructor
  · intro he hh
    exact (batchResult_conflict _ w [] hh) he
  · intro hh
    cases hu : PinArray.pinWord g v with
    | none => exact (hh hu).elim
    | some u =>
      have he := batchResult_some (List.ofFn (PinArray.segmentWord g v)) u w [] hu
      exact congrArg Prod.snd he

theorem physical_array (g : Fin b → DifferenceGuess (Fin h) n)
    (v : Fin n → Option (Fin h))
    (out : Vector (Option (Fin h)) (base (coords g) b n))
    (ho : PinArray.collect (PinArray.candidates g v)=some out)
    (w tail bad : Word) :
    ∃ k≤fuel b h n,
      Executes o (scan (fun i => ((g i).low,(g i).high)))
        (state 0 (fun i=>(g i).coordinate) w
          ((List.ofFn v).flatMap HomRelCode.optCode++tail) bad (ones n)) k
        (state n (fun i=>(g i).coordinate)
          (((List.ofFn out.get).flatMap HomRelCode.optCode).reverse++w) tail bad []) :=
  physical_success g v _ (PinArray.pinWord_some g v out ho) w tail bad

end HomDigitLabels.PinPhysical
