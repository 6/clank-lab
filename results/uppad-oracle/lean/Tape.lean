import Binary
namespace BlackBox
open Separation Function
open scoped Classical
noncomputable section
variable {k : ℕ}

inductive Command (k : ℕ)
  | halt (result : Option (Wire k))
  | step (s : Word)
  | query (x : Word) (next : Bool → Word)
  | call {a : ℕ} (P S : DAG a) (next : BitsAt a → Word)

def runTape (F : Word → Command k) (O : Language) (T : ℕ) : ℕ → Word → Option (Wire k)
  | 0, _ => none
  | r+1, s => match F s with
    | .halt v => v
    | .step u => runTape F O T r u
    | .query x f => runTape F O T r (f (O x))
    | .call P S f =>
      if P.gates.length ≤ T ∧ S.gates.length ≤ T then
        if h : promise (tableOf P S O) then runTape F O T r (f h.2.2.choose) else none
      else none

def command : Command k → Op k
  | .halt v => .finish v
  | .step u => .move (code u)
  | .query x f => .probe x (code ∘ f)
  | .call P S f => .solve P.net S.net (code ∘ f ∘ vector _)

theorem tape_correct (F : Word → Command k) (O : Language) (T r : ℕ) (s : Word) :
    play (command ∘ F ∘ invFun code) O T r (code s) = runTape F O T r s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [play,runTape,Function.comp_apply,Function.comp_apply,leftInverse_invFun code_inj s]
    cases F s with
    | halt => rfl
    | step | query => exact ih _
    | call P S f =>
      have e {a} (P : DAG a) : P.net.gates.length = P.gates.length := by simp [DAG.net]
      simp only [command,e,net_table]
      split
      · by_cases h : promise (tableOf P S O)
        · have hv := (promise_iff _).mpr h
          have he := h.2.2.unique ((sol_relabel _ _).mp hv.2.2.choose_spec.1)
            h.2.2.choose_spec.1
          simp only [h,hv,↓reduceDIte,Function.comp_apply,he,ih]
        · have hv := mt (promise_iff _).mp h
          simp only [h,hv,↓reduceDIte]
      · rfl

structure Packet where
  program : Word
  advice : Word
  coins : Word
  padding : Word

def frame : Word → Word → Word
  | [], t => false::t
  | x::xs, t => true::x::frame xs t

def splitWord : Word → Word × Word
  | true::x::xs => let z := splitWord xs; (x::z.1,z.2)
  | false::xs => ([],xs)
  | _ => ([],[])

lemma unframe (x y : Word) : splitWord (frame x y) = (x,y) := by
  induction x with
  | nil => rfl
  | cons b s ih => simp [frame,splitWord,ih]

lemma frame_len (x y : Word) : (frame x y).length = 2*x.length+1+y.length := by
  induction x with
  | nil => simp [frame,add_comm]
  | cons b s ih => simp only [frame,List.length_cons,ih]; omega

def Packet.pack (p : Packet) :=
  frame p.program (frame p.advice (frame p.coins p.padding))

def unpack (x : Word) : Packet :=
  let u := splitWord x
  let v := splitWord u.2
  let w := splitWord v.2
  ⟨u.1,v.1,w.1,w.2⟩

theorem roundtrip (p : Packet) : unpack p.pack = p := by
  simp only [unpack,Packet.pack,unframe]

def Packet.clock (p : Packet) :=
  2*(p.program.length+p.advice.length+p.coins.length)+3+p.padding.length

theorem pack_len (p : Packet) : p.pack.length = p.clock := by
  simp only [Packet.pack,Packet.clock,frame_len]; omega

/-- The reduction sees the complete source circuit records. -/
abbrev Decoder := ∀ k, Schema k → Word → Word → Word → Word → Command k

def stepAt (U : Decoder) (a : Schema k) (p : Packet) :=
  U k a p.program p.advice p.coins

def accepts (U : Decoder) (O : Language) (a : Schema k) (p : Packet) :=
  ∃ v, runTape (stepAt U a p) O p.clock p.clock [] = some v ∧
    Sol (fun _ => false) (readSource a O) v

def cpu (U : Decoder) : Processor := fun _ a d =>
  command ∘ stepAt U a (unpack d) ∘ invFun code

theorem accepts_iff (U : Decoder) (O : Language) (a : Schema k) (p : Packet) :
    success (cpu U) O a p.pack ↔ accepts U O a p := by
  simp only [success,cpu,roundtrip,pack_len,accepts]
  rw [show (0:ℕ) = code [] from rfl,tape_correct]

theorem randomized (U : Decoder) :
    ∃ O : Language, (∃ w, O = language (book w)) ∧
    ∀ A D : ℕ, ∃ r : ℕ, ∀ k ≥ r,
      ∀ (C K : Type) [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (p : C → K), (∀ c, 0 ≤ p c) → (∑ c, p c) = 1 →
        ∀ d : C → Packet, (∀ c, (d c).clock ≤ budget A D k) →
        ∃ i : Idx k, chance p (fun c => accepts U O (shape i) (d c)) <
          1 / ((budget A D k : K) + 1) := by
  obtain ⟨O,ho,h⟩ := programs (cpu U)
  refine ⟨O,ho,fun A D => ?_⟩
  obtain ⟨r,hr⟩ := h A D
  refine ⟨r,?_⟩
  intro k hk C K _ _ _ _ p hp hm d hd
  simpa only [accepts_iff] using hr k hk C K p hp hm (fun c => (d c).pack)
    (fun c => by rw [pack_len]; exact hd c)

#print axioms tape_correct
#print axioms randomized
end
end BlackBox
