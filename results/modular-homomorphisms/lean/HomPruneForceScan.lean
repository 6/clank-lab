import HomPruneForceWord

namespace HomPruneForceWord
open HomHardness HomHardness.Blocks Function
def scan : Block (Fin 16) := .loop 9 .skip row

def scanCost (rs:List (Fin 2→Fin n)) : ℕ :=
  (rs.map (fun r=>21*((r 0).val+(r 1).val)+43)).sum+1

def sweep (rs:List (Fin 2→Fin n)) (drop force:Fin n→Bool) : Fin n→Bool :=
  rs.foldl (edgeAdvance drop) force

theorem scan_exec (o:Word→Option ℕ) (rs:List (Fin 2→Fin n)) (drop force:Fin n→Bool)
    (tail:Word) (s:Store (Fin 16)) (hs:s 0=bits drop) (hf:s 6=bits force)
    (hr:s 1=rs.flatMap HomRelCode.rowCode++tail)
    (hc:s 9=List.replicate rs.length true)
    (h₂:s 2=[]) (h₃:s 3=[]) (h₄:s 4=[]) (h₁₀:s 10=[])
    (h12:s 12=[]) (h13:s 13=[]) (h14:s 14=[]) :
    Executes o scan s (scanCost rs)
      (update (update (update s 9 []) 1 tail) 6 (bits (sweep rs drop force))) := by
  induction rs generalizing force s with
  | nil =>
    have he := Executes.done (o:=o) (a:=Block.skip) (b:=row) hc
    have hout : update (update (update s 9 []) 1 tail) 6 (bits force)=s := by
      simp only [List.flatMap_nil,List.nil_append] at hr
      simp only [List.length_nil,List.replicate_zero] at hc
      rw [←hf,←hr,←hc]
      simp
    simpa [scan,scanCost,sweep,hout] using he
  | cons r rs ih =>
    let a := update s 9 (List.replicate rs.length true)
    let b := update (update a 1 (rs.flatMap HomRelCode.rowCode++tail)) 6 (bits (edgeAdvance drop force r))
    have h₁ := row_bits_exec o a drop force r (rs.flatMap HomRelCode.rowCode++tail)
      (by simp [a,hs]) (by simp [a,hf]) (by simpa [a,List.append_assoc] using hr)
      (by simp [a,h₂]) (by simp [a,h₃]) (by simp [a,h₄]) (by simp [a,h₁₀])
      (by simp [a,h12]) (by simp [a,h13]) (by simp [a,h14])
    have h₂' := ih (edgeAdvance drop force r) b (by simp [b,a,hs]) (by simp [b]) (by simp [b]) (by simp [b,a])
      (by simp [b,a,h₂]) (by simp [b,a,h₃]) (by simp [b,a,h₄]) (by simp [b,a,h₁₀])
      (by simp [b,a,h12]) (by simp [b,a,h13]) (by simp [b,a,h14])
    have he := Executes.loopOne (o:=o) (a:=Block.skip)
      (by simpa [List.length_cons,List.replicate_succ] using hc) h₁ h₂'
    have hout : update (update (update b 9 []) 1 tail) 6
        (bits (sweep rs drop (edgeAdvance drop force r))) =
        update (update (update s 9 []) 1 tail) 6 (bits (sweep (r::rs) drop force)) := by
      funext k
      by_cases h0:k=6 <;> by_cases h1:k=1 <;> by_cases h9:k=9 <;>
        (try subst k) <;> simp_all [b,a,sweep]
    rw [hout] at he
    convert he using 1
    simp [scanCost]
    omega

theorem scanCost_le (rs:List (Fin 2→Fin n)) :
    scanCost rs ≤ (42*n+43)*rs.length+1 := by
  induction rs with
  | nil => simp [scanCost]
  | cons r rs ih =>
    have h0 := (r 0).isLt
    have h1 := (r 1).isLt
    simp only [scanCost,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith


/-- Exact local effect, including a loop row and either orientation. -/
theorem edgeAdvance_true (drop force:Fin n→Bool) (r:Fin 2→Fin n) (v:Fin n) :
    edgeAdvance drop force r v=true ↔ force v=true ∨
      (r 1=v ∧ drop (r 0)=true) ∨ (r 0=v ∧ drop (r 1)=true) := by
  by_cases hr:r 0=r 1 <;> by_cases h0:v=r 0 <;> by_cases h1:v=r 1 <;>
    simp_all [edgeAdvance,advance,Function.update_apply,
      HomPhysicalSweep.Undirected.swapRow,Bool.or_eq_true] <;> tauto

/-- The force table is exactly the original removal table's undirected neighbourhood,
not its transitive closure. Repeated rows have no additional effect. -/
theorem sweep_true (rs:List (Fin 2→Fin n)) (drop force:Fin n→Bool) (v:Fin n) :
    sweep rs drop force v=true ↔ force v=true ∨ ∃ r∈rs,
      (r 1=v ∧ drop (r 0)=true) ∨ (r 0=v ∧ drop (r 1)=true) := by
  induction rs generalizing force with
  | nil => simp [sweep]
  | cons r rs ih =>
    simp only [sweep,List.foldl_cons] at *
    rw [ih,edgeAdvance_true]
    constructor
    · rintro ((hf | h01 | h10) | ⟨t,ht,hh⟩)
      · exact Or.inl hf
      · exact Or.inr ⟨r,by simp,Or.inl h01⟩
      · exact Or.inr ⟨r,by simp,Or.inr h10⟩
      · exact Or.inr ⟨t,List.mem_cons_of_mem r ht,hh⟩
    · rintro (hf | ⟨t,ht,hh⟩)
      · exact Or.inl (Or.inl hf)
      · rcases List.mem_cons.mp ht with he|ht
        · subst t
          rcases hh with hh|hh
          · exact Or.inl (Or.inr (Or.inl hh))
          · exact Or.inl (Or.inr (Or.inr hh))
        · exact Or.inr ⟨t,ht,hh⟩

end HomPruneForceWord
