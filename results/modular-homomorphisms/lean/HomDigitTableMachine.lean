import HomDigitRowMachine

namespace HomDigitLabels.RowMachine
open HomHardness HomHardness.Blocks Function
open HomDigitLabels.Physical (Tape ones)

def payload {b : ℕ} (i : Fin (b+1)) (arity : ℕ) : Block (Bank b) :=
  .loop (.inr .remaining) .skip (copiesOf (one i) arity)

def payloadFuel (c : ℕ → ℕ) (b i : ℕ) (rows : List (List ℕ)) :=
  (rows.map fun xs => 1+((xs.map (tokenFuel c b i)).sum+1)).sum+1

theorem payload_exec {b : ℕ} {o : Word → Option ℕ} (i : Fin (b+1)) (arity : ℕ)
    (c : ℕ → ℕ) (rows : List (List ℕ)) (ha : ∀ xs∈rows, xs.length=arity)
    (w tail : Word) :
    Executes o (payload i arity)
      (store 0 (fun j : Fin b => c j) w (rows.flatMap sourceWord ++ tail) rows.length)
      (payloadFuel c b i rows)
      (store 0 (fun j : Fin b => c j) ((rows.flatMap (imageWord c b i)).reverse ++ w) tail 0) := by
  let u : Fin b → ℕ := fun j => c j
  induction rows generalizing w with
  | nil =>
    simpa [payload,payloadFuel] using (Executes.done (o := o) (a := Block.skip)
      (b := copiesOf (one i) arity) (show store 0 u w tail 0 (.inr .remaining)=[] by rfl))
  | cons xs rows ih =>
    have h₁ := row_exec (o := o) i c xs w (rows.flatMap sourceWord ++ tail) rows.length
    rw [ha xs (by simp)] at h₁
    have h₂ := ih (fun y hy => ha y (by simp [hy])) ((imageWord c b i xs).reverse ++ w)
    let s := store 0 u w ((xs::rows).flatMap sourceWord ++ tail) (xs::rows).length
    have hs : s (.inr .remaining)=true::ones rows.length := by
      simp [s,store,ones,List.replicate_succ]
    have hu : update s (.inr .remaining) (ones rows.length) =
        store 0 u w (sourceWord xs ++ (rows.flatMap sourceWord ++ tail)) rows.length := by
      funext t; rcases t with t|t <;> cases t <;> simp [s,store,List.append_assoc]
    rw [← hu] at h₁
    have hh := Executes.loopOne (a := Block.skip) hs h₁ h₂
    simpa [payload,payloadFuel,s,Nat.add_assoc,List.append_assoc] using hh

def table {b : ℕ} (i : Fin (b+1)) (arity : ℕ) : Block (Bank b) :=
  .seq (.token (.inr .source) (.inr .remaining) (.inr .flag))
    (.seq (.copy (.inr .remaining) (embed .output) (embed .temp))
      (.seq (.push (embed .output) false) (payload i arity)))

def tableFuel (c : ℕ → ℕ) (b i : ℕ) (rows : List (List ℕ)) :=
  (4*rows.length+5)+((5*rows.length+2)+(1+payloadFuel c b i rows))

theorem table_exec {b : ℕ} {o : Word → Option ℕ} (i : Fin (b+1)) (arity : ℕ)
    (c : ℕ → ℕ) (rows : List (List ℕ)) (ha : ∀ xs∈rows, xs.length=arity) (w tail : Word) :
    Executes o (table i arity)
      (store 0 (fun j : Fin b => c j) w ((unary rows.length ++ rows.flatMap sourceWord) ++ tail) 0)
      (tableFuel c b i rows)
      (store 0 (fun j : Fin b => c j)
        ((unary rows.length ++ rows.flatMap (imageWord c b i)).reverse ++ w) tail 0) := by
  let u : Fin b → ℕ := fun j => c j
  let rest := rows.flatMap sourceWord ++ tail
  let s := store 0 u w (unary rows.length ++ rest) 0
  have ht := token_exec (o := o) (Sum.inr ControlTape.source : Bank b)
    (.inr .remaining) (.inr .flag)
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    rows.length rest s rfl rfl
  have h₁ : Executes o (.token (.inr .source) (.inr .remaining) (.inr .flag)) s
      (4*rows.length+5) (store 0 u w rest rows.length) := by
    convert ht using 1
    funext t; rcases t with t|t <;> cases t <;> simp [s,store,ones]
  have hc := copy_exec (o := o) (Sum.inr ControlTape.remaining : Bank b)
    (embed .output) (embed .temp)
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (store 0 u w rest rows.length) rfl
  have h₂ : Executes o (.copy (.inr .remaining) (embed .output) (embed .temp))
      (store 0 u w rest rows.length) (5*rows.length+2)
      (store 0 u (ones rows.length ++ w) rest rows.length) := by
    convert hc using 1
    · simp [store,ones]
    · funext t; rcases t with t|t <;> cases t <;> simp [embed,store,HomDigitLabels.Physical.state]
  have hpush := Executes.push (o := o) (embed (Tape.output : Tape b)) false
    (store 0 u (ones rows.length ++ w) rest rows.length)
  have h₃ : Executes o (.push (embed .output) false)
      (store 0 u (ones rows.length ++ w) rest rows.length) 1
      (store 0 u ((unary rows.length).reverse ++ w) rest rows.length) := by
    convert hpush using 1
    funext t; rcases t with t|t <;> cases t <;> simp [embed,store,HomDigitLabels.Physical.state,ones,unary]
  have h₄ := payload_exec (o := o) i arity c rows ha ((unary rows.length).reverse ++ w) tail
  simpa [table,tableFuel,s,u,rest,List.append_assoc] using
    (Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄)))

theorem table_cost (c : ℕ → ℕ) (b i n arity : ℕ) (hi : i≤b) (hc : ∀ j<b, c j≤n)
    (rows : List (List ℕ)) (hr : ∀ xs∈rows, xs.length=arity)
    (hx : ∀ xs∈rows, ∀ x∈xs, x≤n) :
    tableFuel c b i rows ≤ rows.length*(arity*((40*b+13)*(n+1))+11)+9 := by
  let K := arity*((40*b+13)*(n+1))
  have he (xs : List ℕ) (hy : xs∈rows) :
      1+((xs.map (tokenFuel c b i)).sum+1)≤K+2 := by
    have h := row_cost c b i n hi hc xs (hx xs hy)
    rw [hr xs hy] at h
    omega
  have hs (ys : List (List ℕ)) (h : ∀ xs∈ys, 1+((xs.map (tokenFuel c b i)).sum+1)≤K+2) :
      (ys.map fun xs => 1+((xs.map (tokenFuel c b i)).sum+1)).sum ≤ ys.length*(K+2) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h₁ := h y (by simp)
      have h₂ := ih (fun x hx => h x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul ys.length]
      omega
  have hh := hs rows he
  change _ ≤ rows.length*(K+11)+9
  unfold tableFuel payloadFuel
  nlinarith

end HomDigitLabels.RowMachine

#print axioms HomDigitLabels.RowMachine.payload_exec
#print axioms HomDigitLabels.RowMachine.table_exec
#print axioms HomDigitLabels.RowMachine.table_cost
