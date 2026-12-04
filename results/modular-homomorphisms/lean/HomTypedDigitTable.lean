import HomDigitTableMachine

namespace HomDigitLabels.RowMachine
open HomHardness HomHardness.Blocks HomRelDigits HomDigits
variable {A : Type} [LinearOrder A] {b n k : ℕ}

def numbers (row : Fin k → Fin n) : List ℕ := (List.ofFn row).map Fin.val

def mapped (g : Fin b → DifferenceGuess A n) (i : Fin (b+1)) (row : Fin k → Fin n) :
    Fin k → Fin (base (coords g) b n) := fun j => label g (i,row j)

theorem source_numbers (row : Fin k → Fin n) : sourceWord (numbers row)=HomRelCode.rowCode row := by
  simp only [sourceWord,numbers,HomRelCode.rowCode,List.flatMap_map]
  rfl

theorem image_numbers (g : Fin b → DifferenceGuess A n) (i : Fin (b+1)) (row : Fin k → Fin n) :
    imageWord (coords g) b i (numbers row)=HomRelCode.rowCode (mapped g i row) := by
  change _ = (List.ofFn ((fun x : Fin n => label g (i,x)) ∘ row)).flatMap HomRelCode.vertexCode
  rw [← List.map_ofFn]
  simp only [imageWord,numbers,List.flatMap_map]
  rfl

theorem source_rows (rows : List (Fin k → Fin n)) :
    (rows.map numbers).flatMap sourceWord=rows.flatMap HomRelCode.rowCode := by
  simp [List.flatMap_map,Function.comp_def,source_numbers]

theorem image_rows (g : Fin b → DifferenceGuess A n) (i : Fin (b+1)) (rows : List (Fin k → Fin n)) :
    (rows.map numbers).flatMap (imageWord (coords g) b i)=
      (rows.map (mapped g i)).flatMap HomRelCode.rowCode := by
  simp [List.flatMap_map,Function.comp_def,image_numbers]

theorem tableCode_exec {o : Word → Option ℕ} (g : Fin b → DifferenceGuess A n)
    (i : Fin (b+1)) (rows : List (Fin k → Fin n)) (w tail : Word) :
    Executes o (table i k)
      (store 0 (fun j => (g j).coordinate.val) w (HomRelCode.tableCode rows ++ tail) 0)
      (tableFuel (coords g) b i (rows.map numbers))
      (store 0 (fun j => (g j).coordinate.val)
        ((HomRelCode.tableCode (rows.map (mapped g i))).reverse ++ w) tail 0) := by
  have hr : ∀ xs∈rows.map numbers, xs.length=k := by
    intro xs hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    simp [numbers]
  simpa only [HomRelCode.tableCode,List.length_map,source_rows,image_rows,coords_fin] using
    (table_exec (o := o) i k (coords g) (rows.map numbers) hr w tail)

theorem tableCode_cost (g : Fin b → DifferenceGuess A n) (i : Fin (b+1))
    (rows : List (Fin k → Fin n)) :
    tableFuel (coords g) b i (rows.map numbers) ≤ rows.length*(k*((40*b+13)*(n+1))+11)+9 := by
  have hc (j : ℕ) (hj : j<b) : coords g j≤n := by
    simp only [coords,dif_pos hj]
    exact Nat.le_of_lt (g ⟨j,hj⟩).coordinate.isLt
  have hr (xs) (hx : xs∈rows.map numbers) : xs.length=k := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    simp [numbers]
  have hv (xs) (hx : xs∈rows.map numbers) (v) (hv : v∈xs) : v≤n := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact Nat.le_of_lt u.isLt
  simpa only [List.length_map] using table_cost (coords g) b i n k (by omega) hc (rows.map numbers) hr hv

end HomDigitLabels.RowMachine

#print axioms HomDigitLabels.RowMachine.tableCode_exec
#print axioms HomDigitLabels.RowMachine.tableCode_cost
