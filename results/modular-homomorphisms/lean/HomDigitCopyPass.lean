import HomTypedDigitTable

/-! A relation symbol uses one shared row count for all quotient copies. The input frame holds the
unconsumed source word and the row count between passes. -/
namespace HomDigitLabels.CopyTable
open HomHardness HomHardness.Blocks HomDigitLabels.RowMachine Function
open HomDigitLabels.Physical (ones)

inductive Extra | master | count deriving DecidableEq, Fintype
abbrev T (b : ℕ) := Bank b ⊕ Extra

abbrev src {b : ℕ} : T b := Sum.inl (.inr .source)
abbrev cnt {b : ℕ} : T b := Sum.inl (.inr .remaining)
abbrev out {b : ℕ} : T b := Sum.inl (embed .output)
abbrev tmp {b : ℕ} : T b := Sum.inl (embed .temp)
abbrev master {b : ℕ} : T b := Sum.inr .master
abbrev count {b : ℕ} : T b := Sum.inr .count
abbrev flag {b : ℕ} : T b := Sum.inl (.inr .flag)

def join {b : ℕ} (v : Store (Bank b)) (m : Word) (k : ℕ) : Store (T b)
  | .inl t => v t
  | .inr .master => m
  | .inr .count => ones k

abbrev σ {b : ℕ} (u : Fin b → ℕ) (w s : Word) (r : ℕ) (m : Word) (k : ℕ) : Store (T b) :=
  join (store 0 u w s r) m k

theorem join_ext {b : ℕ} (v old : Store (Bank b)) (m : Word) (k : ℕ) :
    extend (.inl : Bank b → T b) v (join old m k)=join v m k := by
  funext j
  cases j with
  | inl x => exact Sum.inl_injective.extend_apply _ _ x
  | inr x =>
    have hn : ¬∃ t : Bank b, Sum.inl t = (Sum.inr x : T b) := by simp
    rw [extend_apply' _ _ _ hn]
    cases x <;> rfl

theorem lift_exec {b : ℕ} {o : Word → Option ℕ} {p : Block (Bank b)} {v v' : Store (Bank b)} {n}
    (h : Executes o p v n v') (m : Word) (k : ℕ) :
    Executes o (p.reindex Sum.inl) (join v m k) n (join v' m k) := by
  simpa only [join_ext] using h.reindex Sum.inl Sum.inl_injective (join v m k)

variable {b : ℕ} {o : Word → Option ℕ}

theorem upd_src (u : Fin b → ℕ) (w s s' : Word) (r : ℕ) (m : Word) (k : ℕ) :
    update (σ u w s r m k) src s'=σ u w s' r m k := by
  funext t
  rcases t with (t|t)|t <;> cases t <;> rfl

theorem upd_cnt (u : Fin b → ℕ) (w s : Word) (r r' : ℕ) (m : Word) (k : ℕ) :
    update (σ u w s r m k) cnt (ones r')=σ u w s r' m k := by
  funext t
  rcases t with (t|t)|t <;> cases t <;> rfl

theorem upd_out (u : Fin b → ℕ) (w w' s : Word) (r : ℕ) (m : Word) (k : ℕ) :
    update (σ u w s r m k) out w'=σ u w' s r m k := by
  funext t
  rcases t with (t|t)|t <;> cases t <;> rfl

theorem upd_master (u : Fin b → ℕ) (w s : Word) (r : ℕ) (m m' : Word) (k : ℕ) :
    update (σ u w s r m k) master m'=σ u w s r m' k := by
  funext t
  rcases t with (t|t)|t <;> cases t <;> rfl

theorem upd_count (u : Fin b → ℕ) (w s : Word) (r : ℕ) (m : Word) (k k' : ℕ) :
    update (σ u w s r m k) count (ones k')=σ u w s r m k' := by
  funext t
  rcases t with (t|t)|t <;> cases t <;> rfl

def single (i : Fin (b+1)) (arity : ℕ) : Block (T b) :=
  .seq (.copy master src tmp) (.seq (.copy count cnt tmp) ((payload i arity).reindex Sum.inl))

def singleFuel (c : ℕ → ℕ) (b i : ℕ) (rows : List (List ℕ)) (tail : Word) : ℕ :=
  (5*((rows.flatMap sourceWord).length+tail.length)+2) + ((5*rows.length+2)+payloadFuel c b i rows)

theorem single_exec (i : Fin (b+1)) (arity : ℕ) (c : ℕ → ℕ) (rows : List (List ℕ))
    (ha : ∀ xs∈rows,xs.length=arity) (w tail : Word) :
    let body := rows.flatMap sourceWord ++ tail
    Executes o (single i arity) (σ (fun j : Fin b => c j) w [] 0 body rows.length)
      (singleFuel c b i rows tail)
      (σ (fun j : Fin b => c j) ((rows.flatMap (imageWord c b i)).reverse ++ w)
        tail 0 body rows.length) := by
  let body := rows.flatMap sourceWord ++ tail
  let u : Fin b → ℕ := fun j => c j
  have h₁ := copy_exec (o := o) (master : T b) src tmp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (σ u w [] 0 body rows.length) rfl
  change Executes _ _ _ (5*body.length+2) (update _ src (body++[])) at h₁
  rw [List.append_nil,upd_src] at h₁
  have h₂ := copy_exec (o := o) (count : T b) cnt tmp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (σ u w body 0 body rows.length) rfl
  change Executes _ _ _ (5*(ones rows.length).length+2) (update _ cnt (ones rows.length++[])) at h₂
  rw [List.append_nil,upd_cnt,HomDigitLabels.Physical.ones_length] at h₂
  have h₃ := lift_exec (payload_exec (o := o) i arity c rows ha w tail) body rows.length
  simpa only [single,singleFuel,body,List.length_append] using
    Executes.seq h₁ (Executes.seq h₂ h₃)

end HomDigitLabels.CopyTable

#print axioms HomDigitLabels.CopyTable.single_exec
