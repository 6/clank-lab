import HomDigitCopyPass

namespace HomDigitLabels.CopyTable
open HomHardness HomHardness.Blocks HomDigitLabels.RowMachine Function
open HomDigitLabels.Physical (ones)
variable {b : ℕ} {o : Word → Option ℕ}

/-- Keep the master table intact while reading each fixed copy in its own quotient numbering. -/
def passes (arity : ℕ) : List (Fin (b+1)) → Block (T b)
  | [] => .skip
  | i::is => .seq (single i arity) (.seq (.erase src) (passes arity is))

def perFuel (c : ℕ → ℕ) (b i : ℕ) (rows : List (List ℕ)) (tail : Word) :=
  singleFuel c b i rows tail + (2*tail.length+1)

def emitted (c : ℕ → ℕ) (b : ℕ) (rows : List (List ℕ)) (i : Fin (b+1)) : Word :=
  rows.flatMap (imageWord c b i)

theorem passes_exec (cs : List (Fin (b+1))) (arity : ℕ) (c : ℕ → ℕ) (rows : List (List ℕ))
    (ha : ∀ xs∈rows,xs.length=arity) (w tail : Word) :
    let u : Fin b → ℕ := fun j => c j
    let m := rows.flatMap sourceWord ++ tail
    Executes o (passes arity cs) (σ u w [] 0 m rows.length)
      ((cs.map fun i : Fin (b+1) => perFuel c b i.val rows tail).sum+1)
      (σ u ((cs.flatMap (emitted c b rows)).reverse ++ w) [] 0 m rows.length) := by
  let u : Fin b → ℕ := fun j => c j
  let m := rows.flatMap sourceWord ++ tail
  induction cs generalizing w with
  | nil => simpa [passes] using (Executes.skip (o := o) (σ u w [] 0 m rows.length))
  | cons i is ih =>
    let v := (emitted c b rows i).reverse ++ w
    have h₁ := single_exec (o := o) i arity c rows ha w tail
    have h₂ := erase_exec (o := o) (src : T b) tail (σ u v tail 0 m rows.length) rfl
    rw [upd_src] at h₂
    simpa [passes,perFuel,v,Nat.add_assoc,List.append_assoc] using
      Executes.seq h₁ (Executes.seq h₂ (ih v))

def headerCopies (copies : ℕ) : Block (T b) := copiesOf (.copy count out tmp) copies

theorem header_exec (copies : ℕ) (u : Fin b → ℕ) (w m : Word) (k : ℕ) :
    Executes o (headerCopies copies) (σ u w [] 0 m k) (copies*(5*k+2)+1)
      (σ u (ones (copies*k) ++ w) [] 0 m k) := by
  induction copies generalizing w with
  | zero => simpa [headerCopies,copiesOf,ones] using (Executes.skip (o := o) (σ u w [] 0 m k))
  | succ z ih =>
    have h₁ := copy_exec (o := o) (count : T b) out tmp (by intro h; cases h) (by intro h; cases h)
      (by intro h; cases h) (σ u w [] 0 m k) rfl
    change Executes _ _ _ (5*(ones k).length+2) (update _ out (ones k ++ w)) at h₁
    rw [upd_out,HomDigitLabels.Physical.ones_length] at h₁
    have h := Executes.seq h₁ (ih (ones k ++ w))
    rw [Nat.succ_mul z (5*k+2),Nat.succ_mul z k]
    have hw : ones (z*k+k)++w=ones (z*k)++(ones k++w) := by
      simp only [ones,List.replicate_add,List.append_assoc]
    rw [hw,show z*(5*k+2)+(5*k+2)+1=(5*k+2)+(z*(5*k+2)+1) by omega]
    exact h

def finish : Block (T b) :=
  .seq (.erase master) (.seq (.copy src master tmp) (.seq (.erase src) (.erase count)))

def finishFuel (m tail : Word) (k : ℕ) :=
  (2*m.length+1)+((5*tail.length+2)+((2*tail.length+1)+(2*k+1)))

theorem finish_exec (u : Fin b → ℕ) (w tail m : Word) (k : ℕ) :
    Executes o finish (σ u w tail 0 m k) (finishFuel m tail k) (σ u w [] 0 tail 0) := by
  have h₁ := erase_exec (o := o) (master : T b) m (σ u w tail 0 m k) rfl
  rw [upd_master] at h₁
  have h₂ := copy_exec (o := o) (src : T b) master tmp (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h) (σ u w tail 0 [] k) rfl
  change Executes _ _ _ (5*tail.length+2) (update _ master (tail++[])) at h₂
  rw [List.append_nil,upd_master] at h₂
  have h₃ := erase_exec (o := o) (src : T b) tail (σ u w tail 0 tail k) rfl
  rw [upd_src] at h₃
  have h₄ := erase_exec (o := o) (count : T b) (ones k) (σ u w [] 0 tail k) rfl
  change Executes _ _ _ _ (update _ count (ones 0)) at h₄
  rw [HomDigitLabels.Physical.ones_length,upd_count] at h₄
  exact Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))

def allCopies (init : List (Fin (b+1))) (last : Fin (b+1)) (arity : ℕ) : Block (T b) :=
  .seq (.token master count flag) (.seq (headerCopies (init.length+1))
    (.seq (.push out false) (.seq (passes arity init) (.seq (single last arity) finish))))

def allFuel (cs : List (Fin (b+1))) (last : Fin (b+1)) (c : ℕ → ℕ)
    (rows : List (List ℕ)) (tail : Word) :=
  (4*rows.length+5)+(((cs.length+1)*(5*rows.length+2)+1)+
    (1+(((cs.map fun i : Fin (b+1) => perFuel c b i.val rows tail).sum+1)+
      (singleFuel c b last rows tail+finishFuel (rows.flatMap sourceWord ++ tail) tail rows.length))))

theorem all_exec (cs : List (Fin (b+1))) (last : Fin (b+1)) (arity : ℕ)
    (c : ℕ → ℕ) (rows : List (List ℕ)) (ha : ∀ xs∈rows,xs.length=arity) (w tail : Word) :
    let u : Fin b → ℕ := fun j => c j
    let word := unary ((cs.length+1)*rows.length) ++ (cs++[last]).flatMap (emitted c b rows)
    Executes o (allCopies cs last arity)
      (σ u w [] 0 (unary rows.length ++ (rows.flatMap sourceWord ++ tail)) 0)
      (allFuel cs last c rows tail) (σ u (word.reverse ++ w) [] 0 tail 0) := by
  let u : Fin b → ℕ := fun j => c j
  let m := rows.flatMap sourceWord ++ tail
  let l := (cs.length+1)*rows.length
  let v := (unary l).reverse ++ w
  let y := (cs.flatMap (emitted c b rows)).reverse ++ v
  let z := (emitted c b rows last).reverse ++ y
  have h₁ := token_exec (o := o) (master : T b) count flag
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) rows.length m
    (σ u w [] 0 (unary rows.length ++ m) 0) rfl rfl
  change Executes _ _ _ _ (update (update _ master m) count (ones rows.length++[])) at h₁
  rw [List.append_nil,upd_master,upd_count] at h₁
  have h₂ := header_exec (o := o) (cs.length+1) u w m rows.length
  have h₃ := Executes.push (o := o) (out : T b) false (σ u (ones l ++ w) [] 0 m rows.length)
  change Executes _ _ _ _ (update _ out (false::(ones l++w))) at h₃
  rw [upd_out] at h₃
  have hv : false::(ones l++w)=v := by simp [v,unary,ones]
  rw [hv] at h₃
  have h₄ := passes_exec (o := o) cs arity c rows ha v tail
  have h₅ := single_exec (o := o) last arity c rows ha y tail
  have h₆ := finish_exec (o := o) u z tail m rows.length
  simpa only [allCopies,allFuel,m,l,v,y,z,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.reverse_append,List.append_assoc] using
    Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ (Executes.seq h₄ (Executes.seq h₅ h₆))))

end HomDigitLabels.CopyTable

#print axioms HomDigitLabels.CopyTable.all_exec
