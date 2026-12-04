import HomAnchorRowMap

/-! Emit the anchor-host rows and the relabelled source rows under one physical count header. -/
namespace HomAnchorRowMap
open HomHardness HomHardness.Blocks Function
open HomUnaryLookup (bits)
variable {n : ℕ} {o : Word → Option ℕ}

def table (arity k : ℕ) (host : Word) : Block Bank :=
  .seq (.token src cnt flag) (.seq (.copy cnt out tmp)
    (.seq (.literal out ((unary k++host).reverse)) (payload arity)))

def tableFuel (k : ℕ) (host : Word) (f : Fin n → ℕ) (rows : List (List (Fin n))) :=
  (4*rows.length+5)+((5*rows.length+2)+
    (((unary k++host).reverse.length+1)+payloadFuel f rows))

theorem table_exec (a k : ℕ) (host : Word) (f : Fin n → ℕ) (rows : List (List (Fin n)))
    (ha : ∀ xs∈rows,xs.length=a) (tail w : Word) :
    Executes o (table a k host)
      (state (dict f) ((unary rows.length++dataWord Fin.val rows)++tail) w 0)
      (tableFuel k host f rows)
      (state (dict f) tail ((unary (k+rows.length)++host++dataWord f rows).reverse++w) 0) := by
  let D := dict f
  let rest := dataWord Fin.val rows++tail
  let s := state D (unary rows.length++rest) w 0
  have h₁ := token_exec (o := o) src cnt flag (by decide) (by decide) (by decide)
    rows.length rest s rfl rfl
  change Executes _ _ _ _ (update (update _ src rest) cnt (bits rows.length++[])) at h₁
  rw [List.append_nil] at h₁
  dsimp only [s] at h₁
  rw [upd_src,upd_cnt] at h₁
  have h₂ := copy_exec (o := o) cnt out tmp (by decide) (by decide) (by decide)
    (state D rest w rows.length) rfl
  change Executes _ _ _ (5*(bits rows.length).length+2)
    (update _ out (bits rows.length++w)) at h₂
  rw [upd_out] at h₂
  simp only [bits,List.length_replicate] at h₂
  let fixedPart := unary k++host
  have h₃ := literal_exec (o := o) (state D rest (bits rows.length++w) rows.length) out fixedPart.reverse
  change Executes _ _ _ _ (update _ out (fixedPart.reverse++(bits rows.length++w))) at h₃
  rw [upd_out] at h₃
  have h₄ := payload_exec (o := o) a f rows ha tail (fixedPart.reverse++(bits rows.length++w))
  have hh : bits rows.length++fixedPart=unary (k+rows.length)++host := by
    simp only [fixedPart,bits,unary]
    rw [Nat.add_comm k]
    simp only [List.replicate_add,List.append_assoc]
  have hw : (dataWord f rows).reverse++(fixedPart.reverse++(bits rows.length++w))=
      (unary (k+rows.length)++host++dataWord f rows).reverse++w := by
    rw [← hh]
    simp [bits,List.append_assoc]
  rw [hw] at h₄
  simpa only [table,tableFuel,D,rest,fixedPart,List.append_assoc,bits] using
    Executes.seq h₁ (Executes.seq h₂ (Executes.seq h₃ h₄))

theorem table_cost (a k : ℕ) (host : Word) (f : Fin n → ℕ) (rows : List (List (Fin n)))
    (ha : ∀ xs∈rows,xs.length=a) :
    tableFuel k host f rows ≤ rows.length*(a*(22*(dict f).length+16)+11)+k+host.length+10 := by
  have he := payload_cost a f rows ha
  simp [tableFuel,unary] at *
  nlinarith

end HomAnchorRowMap

#print axioms HomAnchorRowMap.table_exec
#print axioms HomAnchorRowMap.table_cost
