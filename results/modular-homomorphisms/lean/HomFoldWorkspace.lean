import HomParityFoldBound
namespace HomHardness.Blocks
open HomPhysicalFold HomPhysicalParity Function
set_option maxRecDepth 16384
set_option maxHeartbeats 800000
variable {T U:Type}
theorem NoAsk.reindex (c:Block T) (e:T→U) (hc:NoAsk c):NoAsk (c.reindex e):=by
  induction c with
  | skip=>trivial
  | push=>trivial
  | query=>exact False.elim hc
  | seq a b ia ib=>exact ⟨ia hc.1,ib hc.2⟩
  | branch t a b c ia ib ic=>exact ⟨ia hc.1,ib hc.2.1,ic hc.2.2⟩
  | loop t a b ia ib=>exact ⟨ia hc.1,ib hc.2⟩
theorem NoAsk.literal (dst:T) (word:Word):NoAsk (Block.literal dst word):=by
  induction word with
  | nil=>trivial
  | cons bit tail ih=>exact ⟨ih,trivial⟩
theorem NoAsk.choose (src:T) (cs:List (Block T))
    (hh:∀c∈cs,NoAsk c):NoAsk (choose src cs):=by
  induction cs with
  | nil=>trivial
  | cons c cs ih=>exact ⟨trivial,hh c (by simp),ih (by intro b hb; exact hh b (by simp[hb]))⟩
theorem NoAsk.pin (F:Transition q h) (a b:Bool) (r:Fin q):NoAsk (pin F a b r):=by
  refine ⟨trivial,NoAsk.literal _ _,NoAsk.choose _ _ ?_⟩
  intro c hc
  obtain ⟨v,hv⟩:=List.mem_ofFn.mp hc
  rw[←hv]
  exact NoAsk.literal _ _
theorem NoAsk.parity (F:Transition q h) (r:Fin q):NoAsk (parity F r):=by
  exact ⟨trivial,⟨trivial,NoAsk.pin ..,NoAsk.pin ..⟩,⟨trivial,NoAsk.pin ..,NoAsk.pin ..⟩⟩
theorem NoAsk.step (F:Transition q h):NoAsk (step F):=by
  apply NoAsk.choose
  intro c hc
  obtain ⟨r,hr⟩:=List.mem_ofFn.mp hc
  rw[←hr]
  exact NoAsk.parity _ _
theorem NoAsk.run (F:Transition q h):NoAsk (run F):=⟨trivial,NoAsk.step F⟩
theorem NoAsk.algorithm:NoAsk algorithm:=by repeat constructor
theorem NoAsk.component (F:Transition q h):NoAsk (component F):=by
  exact ⟨NoAsk.reindex _ _ (by repeat constructor),NoAsk.reindex _ _ (NoAsk.run F)⟩
theorem NoAsk.parityFold (F:Transition q h) (r:Fin q):NoAsk (parityFold F r):=
  ⟨NoAsk.reindex _ _ NoAsk.algorithm,
    ⟨NoAsk.literal _ _,NoAsk.reindex _ _ (NoAsk.component F)⟩⟩
end HomHardness.Blocks
#print axioms HomHardness.Blocks.NoAsk.parityFold
