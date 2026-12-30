/- A small quotient distinguishes the three forbidden orders on a single triangle. -/
import Convention
namespace Spokes
noncomputable section

def Listing (n : ℕ) (w : Events) :=
  w.Nodup ∧ ∀ i j, (i,j) ∈ w ↔ 1 ≤ i ∧ i < j ∧ j ≤ n

theorem Listing.perm {n w v} (hw : Listing n w) (hv : Cyclic n v) : w.Perm v :=
  (List.perm_ext_iff_of_nodup hw.1 hv.1).mpr fun ⟨i,j⟩ =>
    (hw.2 i j).trans (hv.2.1 i j).symm

private def paint (i : ℕ) : Equiv.Perm (Fin 3) :=
  if i = 3 then Equiv.swap 0 2 else Equiv.swap 0 1

private def spot (x : F) := FreeGroup.lift paint x 0

private theorem spot_full : spot (D 3 * X 1 * (D 3)⁻¹) = 0 := by
  rfl

set_option maxRecDepth 8000 in
private theorem spot_bad₁ : spot (go [(1,2),(1,3),(2,3)] (X 1)) = 2 := by
  rw [← mk_forward]
  rfl

set_option maxRecDepth 8000 in
private theorem spot_bad₂ : spot (go [(1,3),(2,3),(1,2)] (X 1)) = 1 := by
  rw [← mk_forward]
  rfl

private theorem spot_bad₃ : spot (go [(2,3),(1,2),(1,3)] (X 1)) = 1 := by
  rw [← mk_forward]
  rfl

private theorem triangle_list : Cyclic 3 [(1,2),(2,3),(1,3)] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j
    simp
    omega
  · intro i j k lo ij jk hi
    have : i = 1 := by omega
    have : j = 2 := by omega
    have : k = 3 := by omega
    subst i j k
    exact Or.inl ⟨by decide,by decide⟩

theorem three_orders {w} (lst : Listing 3 w)
    (tw : go w (X 1) = D 3 * X 1 * (D 3)⁻¹) : Cw w (1,2) (2,3) (1,3) := by
  have len : w.length = 3 := (lst.perm triangle_list).length_eq
  have form : ∃ a b c, w = [a,b,c] := by
    rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp at len
    exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,rfl⟩ := form
  have inside (x : Edge) (hx : x ∈ [a,b,c]) : x = (1,2) ∨ x = (2,3) ∨ x = (1,3) := by
    simpa using (lst.perm triangle_list).mem_iff.mp hx
  have nd := lst.1
  have value := (congrArg spot tw).trans spot_full
  rcases inside a (by simp) with rfl|rfl|rfl <;>
    rcases inside b (by simp) with rfl|rfl|rfl <;>
    rcases inside c (by simp) with rfl|rfl|rfl <;>
    first
    | solve | simp at nd
    | solve | simp [spot_bad₁,spot_bad₂,spot_bad₃] at value
    | unfold Cw Around; decide

end
end Spokes
