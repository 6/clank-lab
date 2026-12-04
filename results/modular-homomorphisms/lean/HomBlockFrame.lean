import HomWordBlocks

namespace HomHardness.Blocks
open Function
variable {T U : Type} [DecidableEq T] [DecidableEq U]

def Block.reindex (e : T → U) : Block T → Block U
  | .skip => .skip
  | .push t bit => .push (e t) bit
  | .query t => .query (e t)
  | .seq a b => .seq (a.reindex e) (b.reindex e)
  | .branch t a b c => .branch (e t) (a.reindex e) (b.reindex e) (c.reindex e)
  | .loop t a b => .loop (e t) (a.reindex e) (b.reindex e)

theorem extend_update (e : T → U) (he : Injective e) (s : Store T)
    (frame : Store U) (t : T) (w : Word) :
    update (extend e s frame) (e t) w = extend e (update s t w) frame := by
  funext u
  by_cases h : ∃ a, e a=u
  · obtain ⟨a,rfl⟩ := h
    by_cases ha : a=t
    · subst a
      simp [he.extend_apply]
    · have hn : e a≠e t := fun h => ha (he h)
      simp [hn,ha,he.extend_apply]
  · have hn : u≠e t := fun h' => h ⟨t,h'.symm⟩
    simp [hn,extend_apply' _ _ _ h]

/-- Private tapes can be placed in a larger fixed machine. Every other tape is preserved. -/
theorem Executes.reindex {o : Word → Option ℕ} {c : Block T} {s n v}
    (h : Executes o c s n v) (e : T → U) (he : Injective e) (frame : Store U) :
    Executes o (c.reindex e) (extend e s frame) n (extend e v frame) := by
  induction h with
  | skip s => exact Executes.skip _
  | push t bit s =>
    rw [← extend_update _ he, ← he.extend_apply s frame t]
    exact Executes.push _ _ _
  | query t s n ho =>
    rw [← extend_update _ he]
    exact Executes.query _ _ _ (by simpa only [he.extend_apply] using ho)
  | seq _ _ ih₁ ih₂ => exact Executes.seq ih₁ ih₂
  | empty ht _ ih => exact Executes.empty (by simpa only [he.extend_apply] using ht) ih
  | zero ht _ ih =>
    rw [← extend_update _ he] at ih
    exact Executes.zero (by simpa only [he.extend_apply] using ht) ih
  | one ht _ ih =>
    rw [← extend_update _ he] at ih
    exact Executes.one (by simpa only [he.extend_apply] using ht) ih
  | done ht => exact Executes.done (by simpa only [he.extend_apply] using ht)
  | loopZero ht _ _ ih₁ ih₂ =>
    rw [← extend_update _ he] at ih₁
    exact Executes.loopZero (by simpa only [he.extend_apply] using ht) ih₁ ih₂
  | loopOne ht _ _ ih₁ ih₂ =>
    rw [← extend_update _ he] at ih₁
    exact Executes.loopOne (by simpa only [he.extend_apply] using ht) ih₁ ih₂

omit [DecidableEq T] [DecidableEq U] in
theorem extend_eq_of_frame (e : T → U) (s : Store U) (r : Store T)
    (hs : ∀ t, s (e t)=r t) : extend e r s=s := by
  funext u
  by_cases h : ∃ a, e a=u
  · rw [extend]
    simp only [dif_pos h,← hs,h.choose_spec]
  · exact extend_apply' _ _ _ h

end HomHardness.Blocks

#print axioms HomHardness.Blocks.Executes.reindex
#print axioms HomHardness.Blocks.extend_eq_of_frame
