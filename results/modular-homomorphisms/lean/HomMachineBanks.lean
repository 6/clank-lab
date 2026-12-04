import HomBlockFrame
import HomBlockToken

/-! Fixed disjoint tape banks and an orientation-preserving move between them. -/
namespace HomMachineBanks
open HomHardness HomHardness.Blocks Function
variable {A B : Type} [DecidableEq A] [DecidableEq B] {o : Word → Option ℕ}

def join (a : Store A) (b : Store B) : Store (A ⊕ B) := Sum.elim a b
omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem left_get (a : Store A) (b : Store B) (i : A) : join a b (.inl i)=a i := rfl
omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem right_get (a : Store A) (b : Store B) (i : B) : join a b (.inr i)=b i := rfl
theorem upd_left (a : Store A) (b : Store B) (i : A) (v : Word) :
    update (join a b) (.inl i) v=join (update a i v) b := by
  funext j; cases j with
  | inl j => by_cases h : j=i <;> simp [h,join,Function.update_apply]
  | inr j => simp [join]
theorem upd_right (a : Store A) (b : Store B) (i : B) (v : Word) :
    update (join a b) (.inr i) v=join a (update b i v) := by
  funext j; cases j with
  | inr j => by_cases h : j=i <;> simp [h,join,Function.update_apply]
  | inl j => simp [join]

theorem run_left {P : Block A} {u v : Store A} {f : ℕ} (he : Executes o P u f v) (b : Store B) :
    Executes o (P.reindex Sum.inl) (join u b) f (join v b) := by
  have hx (x : Store A) : extend (.inl : A → A ⊕ B) x (join u b)=join x b := by
    funext j
    cases j with
    | inl i => exact Sum.inl_injective.extend_apply _ _ i
    | inr i => exact extend_apply' _ _ _ (by simp)
  simpa only [hx] using he.reindex Sum.inl Sum.inl_injective (join u b)
theorem run_right {P : Block B} {u v : Store B} {f : ℕ} (he : Executes o P u f v) (a : Store A) :
    Executes o (P.reindex Sum.inr) (join a u) f (join a v) := by
  have hx (x : Store B) : extend (.inr : B → A ⊕ B) x (join a u)=join a x := by
    funext j
    cases j with
    | inr i => exact Sum.inr_injective.extend_apply _ _ i
    | inl i => exact extend_apply' _ _ _ (by simp)
  simpa only [hx] using he.reindex Sum.inr Sum.inr_injective (join a u)

def hand (a b t : A) : Block A := .seq (.move a t) (.move t b)
omit [DecidableEq B] in
theorem hand_exec (a b t : A) (hab : a≠b) (hat : a≠t) (hbt : b≠t)
    (s : Store A) (w : Word) (ha : s a=w) (hb : s b=[]) (ht : s t=[]) :
    Executes o (hand a b t) s (4*w.length+2) (update (update s a []) b w) := by
  have h₁ := move_exec (o := o) a t hat w s ha
  rw [ht,List.append_nil] at h₁
  let s' := update (update s a []) t w.reverse
  have h₂ := move_exec (o := o) t b hbt.symm w.reverse s' (by simp [s'])
  have hh : s' b=[] := by simp [s',hbt,hab.symm,hb]
  rw [hh,List.append_nil,List.reverse_reverse,List.length_reverse] at h₂
  have hz : update s' t []=update s a [] := by
    funext j; by_cases h : j=t
    · subst j; simp [s',hat.symm,ht]
    · simp [s',h]
  rw [hz] at h₂
  have hf : 2*w.length+1+(2*w.length+1)=4*w.length+2 := by omega
  rw [← hf]
  exact Executes.seq h₁ h₂

end HomMachineBanks
#print axioms HomMachineBanks.run_left
#print axioms HomMachineBanks.run_right
#print axioms HomMachineBanks.hand_exec
