import HomRowClauseCode

namespace HomHardness.Blocks
open Function HomHardness.TemplateMachine
variable {T : Type} [DecidableEq T] {o : Word → Option ℕ}

namespace Block
def preserveInput (src saved tmp : T) (body : Block T) : Block T :=
  .seq (.copy src saved tmp) (.seq body (.seq (.erase src)
    (.seq (.move saved tmp) (.move tmp src))))
end Block

theorem preserveInput_exec (src out saved tmp : T)
    (hso : src≠out) (hss : src≠saved) (hst : src≠tmp)
    (hos : out≠saved) (hot : out≠tmp) (hst' : saved≠tmp)
    (body : Block T) (s : Store T) (w tail result : Word) (cost : ℕ)
    (hs : s src=w) (hsv : s saved=[]) (ht : s tmp=[])
    (hb : Executes o body (update s saved w) cost
      (update (update (update s saved w) src tail) out result)) :
    Executes o (.preserveInput src saved tmp body) s
      (5*w.length+2+(cost+(2*tail.length+1+(2*w.length+1+(2*w.length+1)))))
      (update s out result) := by
  have h₁ := copy_exec (o := o) src saved tmp hss hst hst' s ht
  simp only [hs,hsv,List.append_nil] at h₁
  let s₀ := update (update (update s saved w) src tail) out result
  have h₂ := erase_exec (o := o) src tail s₀ (by simp [s₀,hso])
  let s₁ := update s₀ src []
  have hsave : s₁ saved=w := by simp [s₁,s₀,Ne.symm hss,Ne.symm hos]
  have htemp : s₁ tmp=[] := by simpa [s₁,s₀,Ne.symm hst,Ne.symm hot,Ne.symm hst'] using ht
  have h₃ := move_exec (o := o) saved tmp hst' w s₁ hsave
  rw [htemp,List.append_nil] at h₃
  let s₂ := update (update s₁ saved []) tmp w.reverse
  have h₄ := move_exec (o := o) tmp src (Ne.symm hst) w.reverse s₂ (by simp [s₂])
  have hsrc : s₂ src=[] := by simp [s₂,s₁,hst,hss]
  rw [hsrc,List.append_nil,List.reverse_reverse,List.length_reverse] at h₄
  have he := Executes.seq h₁ (Executes.seq hb (Executes.seq h₂ (Executes.seq h₃ h₄)))
  have hu : update (update s₂ tmp []) src w=update s out result := by
    funext j
    by_cases ha : j=src <;> by_cases hb' : j=out <;> by_cases hc : j=saved <;> by_cases hd : j=tmp <;>
      (try subst j) <;> simp_all [s₂,s₁,s₀]
  rw [hu] at he
  exact he

namespace Block
def replayClause (loc : Fin 7 → T) (m : ℕ) (cs : List ℕ) : Block T :=
  .preserveInput (loc 0) (loc 5) (loc 6)
    (.rowClause (loc 0) (loc 1) (loc 2) (loc 3) (loc 4) m cs)
end Block

theorem replayClause_exec (loc : Fin 7 → T) (hinj : Function.Injective loc)
    (m : ℕ) (cs xs : List ℕ) (hlen : xs.length=cs.length) (tail : Word) (s : Store T)
    (hs : s (loc 0)=rowWord xs++tail)
    (hc : s (loc 1)=[]) (hf : s (loc 2)=[]) (hd : s (loc 3)=[])
    (hsv : s (loc 5)=[]) (ht : s (loc 6)=[]) :
    Executes o (.replayClause loc m cs) s
      (5*(rowWord xs++tail).length+2+(cs.length+2+rowLitsCost m cs xs+
        (2*tail.length+1+(2*(rowWord xs++tail).length+1+(2*(rowWord xs++tail).length+1)))))
      (update s (loc 4) ((unary cs.length++rowLitsWord m cs xs).reverse++s (loc 4))) := by
  have hn (i j : Fin 7) (h : i≠j) : loc i≠loc j := fun e => h (hinj e)
  apply preserveInput_exec (loc 0) (loc 4) (loc 5) (loc 6)
    (hn 0 4 (by decide)) (hn 0 5 (by decide)) (hn 0 6 (by decide))
    (hn 4 5 (by decide)) (hn 4 6 (by decide)) (hn 5 6 (by decide))
    _ s (rowWord xs++tail) tail _ _ hs hsv ht
  have hb := rowClause_exec (o := o) (loc 0) (loc 1) (loc 2) (loc 3) (loc 4)
    (hn 0 1 (by decide)) (hn 0 2 (by decide)) (hn 1 2 (by decide))
    (hn 1 3 (by decide)) (hn 0 3 (by decide)) (hn 3 4 (by decide))
    (hn 0 4 (by decide)) (hn 1 4 (by decide)) (hn 2 4 (by decide))
    m cs xs hlen tail (update s (loc 5) (rowWord xs++tail))
    (by simpa only [update_of_ne (hn 0 5 (by decide))] using hs)
    (by simpa only [update_of_ne (hn 1 5 (by decide))] using hc)
    (by simpa only [update_of_ne (hn 2 5 (by decide))] using hf)
    (by simpa only [update_of_ne (hn 3 5 (by decide))] using hd)
  simpa only [update_of_ne (hn 4 5 (by decide))] using hb

end HomHardness.Blocks

#print axioms HomHardness.Blocks.replayClause_exec
