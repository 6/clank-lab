import HomPhysicalLabels

namespace HomDigitLabels.Physical

open HomHardness HomHardness.Blocks Function
variable {b : ℕ} {o : Word → Option ℕ}

def first {T : Type} (term : Fin b → Block T) : (k : ℕ) → k≤b → Block T
  | 0, _ => .skip
  | k+1, hk => .seq (first term k (by omega)) (term ⟨k,by omega⟩)

def total (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total v k + v k

theorem total_eq (v : ℕ → ℕ) (k : ℕ) : total v k=∑ j ∈ Finset.range k, v j := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total,ih,Finset.sum_range_succ]

theorem total_le (v : ℕ → ℕ) (k M : ℕ) (h : ∀ j<k, v j≤M) : total v k≤k*M := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := h k (by omega)
    rw [total, Nat.succ_mul]
    omega

theorem first_exec (term : Fin b → Block (Tape b)) (value cost : ℕ → ℕ)
    (x : ℕ) (c : Fin b → ℕ)
    (ht : ∀ (j : Fin b) w, Executes o (term j) (state x c w 0 0) (cost j)
      (state x c (ones (value j) ++ w) 0 0))
    (k : ℕ) (hk : k≤b) (w : Word) :
    Executes o (first term k hk) (state x c w 0 0) (1+total cost k)
      (state x c (ones (total value k) ++ w) 0 0) := by
  induction k with
  | zero => simpa [first,total,ones] using (Executes.skip (o := o) (state x c w 0 0))
  | succ k ih =>
    have h₁ := ih (by omega)
    have h₂ := ht ⟨k,by omega⟩ (ones (total value k) ++ w)
    have he := Executes.seq h₁ h₂
    have hr : ones (value k) ++ (ones (total value k) ++ w)=ones (total value k+value k) ++ w := by
      rw [← List.append_assoc,ones,ones,← List.replicate_add, Nat.add_comm]; rfl
    rw [hr] at he
    convert he using 1
    simp [total,Nat.add_assoc]

def program (i : Fin (b+1)) : Block (Tape b) :=
  .seq (.copy .x .output .temp)
    (.seq (first positiveTerm b le_rfl) (first cutTerm i.val (by omega)))

def fuel (c : ℕ → ℕ) (x b i : ℕ) :=
  (5*x+2)+((1+total (fun j => posFuel x (c j)) b)+(1+total (fun j => cutFuel x (c j)) i))

theorem fuel_bound (c : ℕ → ℕ) (b x i m : ℕ) (hi : i≤b) (hx : x≤m)
    (hc : ∀ j<b, c j≤m) : fuel c x b i ≤ (40*b+6)*(m+1) := by
  have hp (j : ℕ) (hj : j<b) : posFuel x (c j) ≤ 16*(m+1) := by
    have := hc j hj
    simp only [posFuel,termFuel]
    omega
  have hq (j : ℕ) (hj : j < i) : cutFuel x (c j) ≤ 16*(m+1) := by
    have := hc j (by omega)
    simp only [cutFuel,termFuel]
    split <;> omega
  have h₁ := total_le _ b _ hp
  have h₂ := (total_le _ i _ hq).trans (Nat.mul_le_mul_right _ hi)
  unfold fuel
  nlinarith

theorem program_exec (c : ℕ → ℕ) (x : ℕ) (i : Fin (b+1)) (w : Word) :
    Executes o (program i) (state x (fun j : Fin b => c j) w 0 0) (fuel c x b i)
      (state x (fun j : Fin b => c j) (ones (base c b x + cuts c x i) ++ w) 0 0) := by
  let u : Fin b → ℕ := fun j => c j
  have hx := copy_exec (o := o) (Tape.x : Tape b) Tape.output Tape.temp
    (by intro he; cases he) (by intro he; cases he) (by intro he; cases he) (state x u w 0 0) rfl
  have h₀ : Executes o (.copy .x .output .temp) (state x u w 0 0) (5*x+2)
      (state x u (ones x ++ w) 0 0) := by
    convert hx using 1
    · simp [state,ones]
    · funext k; cases k <;> simp [state,ones]
  let v := fun j => x-c j
  let z := fun j => if c j≤x then 1 else 0
  have h₁ := first_exec (o := o) positiveTerm v (fun j => posFuel x (c j)) x u
    (fun j w => positiveTerm_exec x u w j) b le_rfl (ones x ++ w)
  have h₂ := first_exec (o := o) cutTerm z (fun j => cutFuel x (c j)) x u
    (fun j w => cutTerm_exec x u w j) i.val (by omega) (ones (total v b) ++ (ones x ++ w))
  have hh := Executes.seq h₀ (Executes.seq h₁ h₂)
  have hr : ones (total z i) ++ (ones (total v b) ++ (ones x ++ w)) =
      ones (base c b x + cuts c x i) ++ w := by
    simp only [ones,← List.append_assoc,← List.replicate_add]
    congr 2
    simp only [v,z,total_eq,base_formula,cuts_sum]
    omega
  rw [hr] at hh
  exact hh

theorem physical_label {A : Type} [LinearOrder A] {n : ℕ}
    (g : Fin b → HomDigits.DifferenceGuess A n) (x : Fin n) (i : Fin (b+1)) (w : Word) :
    ∃ k ≤ (40*b+6)*(n+1), Executes o (program i)
      (state x (fun j => (g j).coordinate.val) w 0 0) k
      (state x (fun j => (g j).coordinate.val) (ones (label g (i,x)).val ++ w) 0 0) := by
  refine ⟨fuel (coords g) x b i,
    fuel_bound _ _ _ _ n (by omega) (by omega) (fun j hj => ?_), ?_⟩
  · simp [coords,hj]
  · simpa only [coords_fin,label] using (program_exec (o := o) (coords g) x i w)

end HomDigitLabels.Physical

#print axioms HomDigitLabels.Physical.program_exec
#print axioms HomDigitLabels.Physical.fuel_bound
#print axioms HomDigitLabels.Physical.physical_label
