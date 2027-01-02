import Fixed
namespace BlackBox
open Separation Function
open scoped Classical
noncomputable section
variable {k : ℕ}

/-- Read the j-th item of a fixed-width array. -/
def piece (m j : ℕ) (xs : Word) := (xs.drop (j*m)).take m

lemma piece_back {d m : ℕ} (g : Fin d → Word) (h : ∀ j, (g j).length = m)
    (j : Fin d) : piece m j.val (List.ofFn g).flatten = g j := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases j using Fin.cases with
    | zero =>
      simp only [piece,Fin.val_zero,Nat.zero_mul,List.drop_zero]
      rw [← h 0,List.take_left]
    | succ j =>
      simp only [piece,Fin.val_succ,Nat.succ_mul]
      rw [Nat.add_comm,← List.drop_drop]
      have e : List.drop m (g 0 ++ (List.ofFn (fun i : Fin d => g i.succ)).flatten) =
          (List.ofFn (fun i : Fin d => g i.succ)).flatten := by rw [← h 0,List.drop_left]
      rw [e]
      exact ih _ (fun i => h i.succ) j

def undoPin (k : ℕ) (w : Word) : Pin k :=
  if w.headD false then
    let index := ((vector (b k+1)).symm fun i => w.tail[i.val]?.getD false).val
    if h : index < b k+1 then .inr ⟨index,h⟩ else .inl false
  else .inl (w.tail.headD false)

lemma undoPin_back (x : Pin k) : undoPin k (pinCode x) = x := by
  cases x with
  | inl c => rfl
  | inr i =>
    let v : Fin (last (b k+1)+1) := ⟨i.val,by
      rw [width]
      exact i.isLt.trans Nat.lt_two_pow_self⟩
    have e : (fun j : Fin (b k+1) =>
        (List.ofFn (digits (b k+1) i.val))[j.val]?.getD false) = vector _ v := by
      funext j
      simp only [List.getElem?_eq_getElem (show j.val < (List.ofFn (digits (b k+1) i.val)).length
        by simp),List.getElem_ofFn,Option.getD_some]
      rfl
    simp only [undoPin,pinCode,List.headD_cons,List.tail_cons,e,Equiv.symm_apply_apply]
    simp [v]

def takePins (k : ℕ) : ℕ → Word → List (Pin k)
  | 0,_ => []
  | n+1,w => undoPin k (w.take (b k+2)) :: takePins k n (w.drop (b k+2))

lemma takePins_back (xs : List (Pin k)) :
    takePins k xs.length (xs.flatMap pinCode) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : (pinCode x).length = b k+2 := by
      cases x <;> simp [pinCode]
    rw [List.flatMap_cons,List.length_cons,takePins,← h,List.take_left,List.drop_left,
      undoPin_back,ih]

def recordWidth (k : ℕ) := 1+(19*k+21)*(b k+2)
def decodeText (k : ℕ) (w : Word) : Schema k := fun s j =>
  let records := w.drop (b k+2)
  let side := if s then records.drop ((b k+1)*recordWidth k)
              else records.take ((b k+1)*recordWidth k)
  let r := piece (recordWidth k) j.val side
  (r.headD false, takePins k (19*k+21) r.tail)

theorem text_back (i : Idx k) : decodeText k (render (shape i)) = shape i := by
  have h (s : Bool) (j : Fin (b k+1)) : (shape i s j).2.length = 19*k+21 := by
    unfold shape
    dsimp only
    rw [List.length_append,List.length_append,List.length_cons,List.length_map,List.length_map,
      List.length_map,List.length_ofFn,List.length_ofFn,List.length_ofFn]
    unfold b
    omega
  have e (s : Bool) (j : Fin (b k+1)) :
      (recordAt (shape i) s j).length = recordWidth k := by
    rw [recordAt,List.length_cons,pins_len,h,recordWidth,add_comm]
  have hl : (sideBits (shape i) false).length = (b k+1)*recordWidth k := flatten_len _ (e _)
  have hd : (render (shape i)).drop (b k+2) =
      sideBits (shape i) false ++ sideBits (shape i) true := by
    rw [render,show b k+2 = b k+1+1 by rfl,← List.drop_drop]
    simp
  funext s j
  have he : (if s then ((render (shape i)).drop (b k+2)).drop ((b k+1)*recordWidth k)
    else ((render (shape i)).drop (b k+2)).take ((b k+1)*recordWidth k)) = sideBits (shape i) s := by
    rw [hd,← hl]
    cases s <;> simp
  unfold decodeText
  dsimp only
  rw [he,sideBits,piece_back _ (e s) j,recordAt]
  simp only [List.headD_cons,List.tail_cons]
  rw [← h s j,takePins_back]

#print axioms text_back

/-- Input and solution checks directly on the submitted text. -/
def accepted (O : Language) (k : ℕ) (w : Word) (d : Trial) :=
  ∃ v, ordinary (k:=k) d.program O d.steps (startState w d.advice d.coins) = some v ∧
    Sol (fun _ => false) (readSource (decodeText k w) O) v

/-- Each scale may choose an arbitrary common law, even over different
programs, with independent polynomial budgets for cost and inverse success. -/
def UniformAt (O : Language) (K : Type)
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] :=
  ∃ A D B E r : ℕ, ∀ k ≥ r,
    ∃ (C : Type) (_ : Fintype C) (p : C → K) (d : C → Trial),
    (∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1 ∧ (∀ c, (d c).cost ≤ budget A D k) ∧
    ∀ i : Idx k, let w := render (shape i)
    EOL O (decodeText k w) → Three O (decodeText k w) →
      1 / ((budget B E k : K) + 1) ≤ chance p (fun c => accepted O k w (d c))

theorem universal :
    ∃ O : Language, (∀ k (i : Idx k), let w := render (shape i)
      EOL O (decodeText k w) ∧ Three O (decodeText k w) ∧ w.length = inputSize k) ∧
      ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K], ¬ UniformAt O K := by
  obtain ⟨O,ho,h⟩ := fixed
  refine ⟨O,fun k i => ?_,?_⟩
  · simpa only [text_back] using ho k i
  rintro K _ _ _ ⟨A,D,B,E,r,g⟩
  obtain ⟨l,hl⟩ := h (max A B) (max D E)
  let k := max l r
  obtain ⟨C,inst,p,d,hp,hm,hd,hg⟩ := g k (le_max_right _ _)
  obtain ⟨i,hi⟩ := hl k (le_max_left _ _) C K p hp hm d
    (fun c => (hd c).trans (mono_budget (le_max_left _ _) (le_max_left _ _)))
  specialize hg i
  simp only [accepted,text_back] at hg
  refine hi.not_ge (le_trans ?_ (hg (ho k i).1 (ho k i).2.1))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  exact_mod_cast Nat.succ_le_succ (mono_budget (k:=k) (le_max_right A B) (le_max_right D E))

#print axioms universal
end
end BlackBox
