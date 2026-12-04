import HomDigitCopyTable

namespace HomDigitLabels.CopyTable
open HomHardness HomHardness.Blocks HomDigitLabels.RowMachine HomRelDigits HomDigits
variable {A : Type} [LinearOrder A] {b k n : ℕ}

def initCopies (b : ℕ) : List (Fin (b+1)) := (List.finRange b).map Fin.castSucc
def allIndices (b : ℕ) : List (Fin (b+1)) := initCopies b ++ [Fin.last b]

theorem mem_allIndices (i : Fin (b+1)) : i∈allIndices b := by
  by_cases hi : i.val < b
  · apply List.mem_append_left
    exact List.mem_map.mpr ⟨⟨i.val,hi⟩,List.mem_finRange _,Fin.ext rfl⟩
  · apply List.mem_append_right
    have he : i=Fin.last b := by apply Fin.ext; simp; omega
    simp [he]

def mappedRows (g : Fin b → DifferenceGuess A n) (rows : List (Fin k → Fin n)) :=
  (allIndices b).flatMap fun i => rows.map (mapped g i)

private theorem lengthCopies (cs : List (Fin (b+1))) (g : Fin b → DifferenceGuess A n)
    (rows : List (Fin k → Fin n)) :
    (cs.flatMap fun i => rows.map (mapped g i)).length=cs.length*rows.length := by
  induction cs with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem mappedRows_length (g : Fin b → DifferenceGuess A n) (rows : List (Fin k → Fin n)) :
    (mappedRows g rows).length=(b+1)*rows.length := by
  rw [mappedRows,lengthCopies]
  simp [allIndices,initCopies]

theorem mappedRows_mem (g : Fin b → DifferenceGuess A n) (rows : List (Fin k → Fin n)) (r) :
    r∈mappedRows g rows ↔ ∃ i row, row∈rows ∧ mapped g i row=r := by
  simp [mappedRows,List.mem_flatMap,mem_allIndices]

theorem mappedRows_word (g : Fin b → DifferenceGuess A n) (rows : List (Fin k → Fin n)) :
    (mappedRows g rows).flatMap HomRelCode.rowCode =
      (allIndices b).flatMap (emitted (coords g) b (rows.map numbers)) := by
  simp only [mappedRows,List.flatMap_assoc]
  congr 1
  funext i
  exact (image_rows g i rows).symm

theorem physical_table {o : Word → Option ℕ} (g : Fin b → DifferenceGuess A n)
    (rows : List (Fin k → Fin n)) (w tail : Word) :
    Executes o (allCopies (initCopies b) (Fin.last b) k)
      (σ (fun j => (g j).coordinate.val) w [] 0 (HomRelCode.tableCode rows ++ tail) 0)
      (allFuel (initCopies b) (Fin.last b) (coords g) (rows.map numbers) tail)
      (σ (fun j => (g j).coordinate.val)
        ((HomRelCode.tableCode (mappedRows g rows)).reverse ++ w) [] 0 tail 0) := by
  have hr (xs) (hx : xs∈rows.map numbers) : xs.length=k := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    simp [numbers]
  have h := all_exec (o := o) (initCopies b) (Fin.last b) k (coords g) (rows.map numbers) hr w tail
  simpa only [HomRelCode.tableCode,mappedRows_length,mappedRows_word,allIndices,initCopies,
    List.length_map,List.length_finRange,source_rows,coords_fin,List.append_assoc] using h

private theorem sum_bound {ι : Type} (f : ι → ℕ) (cs : List ι) (K : ℕ) (hf : ∀ i, f i≤K) :
    (cs.map f).sum≤cs.length*K := by
  induction cs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (hf i) ih).trans_eq (Nat.add_comm _ _)

theorem all_cost (cs : List (Fin (b+1))) (last : Fin (b+1)) (arity : ℕ) (c : ℕ → ℕ)
    (rows : List (List ℕ)) (hc : ∀ j<b,c j≤n) (hr : ∀ xs∈rows,xs.length=arity)
    (hx : ∀ xs∈rows,∀ x∈xs,x≤n) (tail : Word) (N : ℕ) (hn : n≤N)
    (hlen : rows.length≤N) (hbody : (rows.flatMap sourceWord).length+tail.length≤N) :
    allFuel cs last c rows tail ≤ (2*cs.length+7)*((arity*(40*b+13)+50)*(N+1)^2) := by
  let C := arity*(40*b+13)
  let K := (C+50)*(N+1)^2
  have bound (i : Fin (b+1)) : singleFuel c b i rows tail ≤ C*(N+1)^2+29*(N+1) := by
    have hp := table_cost c b i n arity (by omega) hc rows hr hx
    have hrow : payloadFuel c b i rows ≤ rows.length*(C*(n+1)+11)+9 := by
      unfold tableFuel at hp
      rw [← Nat.mul_assoc] at hp
      change _ ≤ rows.length*(C*(n+1)+11)+9 at hp
      omega
    have hj : rows.length*(C*(n+1)+11)≤N*(C*(N+1)+11) := Nat.mul_le_mul hlen (Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.succ_le_succ hn)) 11)
    unfold singleFuel
    calc
      _ ≤ (5*N+2)+((5*N+2)+(N*(C*(N+1)+11)+9)) := by omega
      _ ≤ C*(N+1)^2+29*(N+1) := by ring_nf; omega
  have hper (i : Fin (b+1)) : perFuel c b i rows tail ≤ K := by
    have hi := bound i
    have ht : tail.length≤N := by omega
    unfold perFuel K
    calc
      _ ≤ C*(N+1)^2+29*(N+1)+(2*N+1) := by omega
      _ ≤ _ := by ring_nf; omega
  have hl := hper last
  have hlast : singleFuel c b last rows tail≤K := by unfold perFuel at hl; omega
  have hs := sum_bound (fun i : Fin (b+1) => perFuel c b i rows tail) cs K hper
  have cheap : 12*N+10≤K := by dsimp [K]; ring_nf; omega
  have hf : finishFuel (rows.flatMap sourceWord ++ tail) tail rows.length ≤ K := by
    unfold finishFuel
    rw [List.length_append]
    omega
  have h₁ : 4*rows.length+5≤K := by omega
  have h₂ : (cs.length+1)*(5*rows.length+2)≤(cs.length+1)*K := Nat.mul_le_mul_left _ (by omega)
  change _ ≤ (2*cs.length+7)*K
  unfold allFuel
  calc
    _ ≤ K+(((cs.length+1)*K+1)+(1+((cs.length*K+1)+(K+K)))) := by omega
    _ ≤ _ := by ring_nf; omega

theorem physical_table_cost (g : Fin b → DifferenceGuess A n) (rows : List (Fin k → Fin n)) (tail : Word) :
    let N := n+(HomRelCode.tableCode rows).length+tail.length
    allFuel (initCopies b) (Fin.last b) (coords g) (rows.map numbers) tail ≤
      (2*b+7)*((k*(40*b+13)+50)*(N+1)^2) := by
  let N := n+(HomRelCode.tableCode rows).length+tail.length
  have hc (j : ℕ) (hj : j<b) : coords g j≤n := by simp [coords,hj]
  have hr (xs) (hm : xs∈rows.map numbers) : xs.length=k := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
    simp [numbers]
  have hx (xs) (hm : xs∈rows.map numbers) (x) (hv : x∈xs) : x≤n := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
    exact Nat.le_of_lt v.isLt
  have hn : n≤N := by dsimp [N]; omega
  have hlen : (rows.map numbers).length≤N := by simp [N,HomRelCode.tableCode,unary]; omega
  have hb : ((rows.map numbers).flatMap sourceWord).length+tail.length≤N := by
    simp only [source_rows,N,HomRelCode.tableCode,List.length_append]
    omega
  simpa only [initCopies,List.length_map,List.length_finRange] using
    all_cost (initCopies b) (Fin.last b) k (coords g) (rows.map numbers) hc hr hx tail N hn hlen hb

end HomDigitLabels.CopyTable

#print axioms HomDigitLabels.CopyTable.mappedRows_mem
#print axioms HomDigitLabels.CopyTable.physical_table
#print axioms HomDigitLabels.CopyTable.physical_table_cost
