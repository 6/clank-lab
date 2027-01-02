import Ambiguity
import Advice

namespace Separation.Batch
open Finset
noncomputable section
open scoped Classical

abbrev Row (b : ℕ) := V (size b)
abbrev Layout (b : ℕ) := Row (2*b+1) ≃ Row b × Row b

def layout (b : ℕ) : Layout b := Fintype.equivOfCardEq (by
  rw [Fintype.card_prod, rows, rows, ← pow_add, show 2*b+1+1 = b+1+(b+1) by omega])

variable {m b : ℕ} (e : Layout b) (idx : Fin m ↪ Row b)

/-- The first coordinate selects the table, the second selects the row. -/
def encode (z : Family m (size b)) : Table (Row (2*b+1)) := fun w =>
  let (a,v) := e w
  if h : ∃ i, idx i = a then
    let (p,s) := z h.choose v
    (e.symm (a,p),e.symm (a,s))
  else (w,w)

def extract (o : Oracle) (i : Fin m) : Table (Row b) := fun v =>
  let (p,s) := o (2*b+1) (e.symm (idx i,v))
  ((e p).2,(e s).2)

def store (o : Oracle) (z : Family m (size b)) : Oracle :=
  Function.update o (2*b+1) (encode e idx z)

lemma copy (o : Oracle) (z : Family m (size b)) (i : Fin m) :
    extract e idx (store e idx o z) i = z i := by
  funext v
  have h : ∃ j, idx j = idx i := ⟨i,rfl⟩
  simp only [extract,store,Function.update_self, encode, Equiv.apply_symm_apply,
    dite_eq_left h, idx.injective h.choose_spec, Prod.mk.eta]

def input (o : Oracle) (i : Fin m) : Oracle :=
  Function.update o b (extract e idx o i)

def view (o : Oracle) (i : Fin m) : View m b i where
  see z := input e idx (store e idx o z) i
  source z := by rw [input, Function.update_self, copy]
  row z j v := by
    by_cases hj : j = b
    · subst j
      refine ⟨fun a => if a = i then {v} else ∅, by simp [apply_ite Finset.card], fun y h => ?_⟩
      simp only [input, Function.update_self, copy]
      exact h i v (by simp)
    simp only [input, Function.update_of_ne hj]
    by_cases hk : j = 2*b+1
    · subst j
      simp only [store, Function.update_self]
      by_cases hi : ∃ a, idx a = (e v).1
      · refine ⟨fun a => if a = hi.choose then {(e v).2} else ∅, by simp [apply_ite Finset.card], fun y h => ?_⟩
        simp only [encode,dite_eq_left hi,h hi.choose (e v).2 (by simp)]
      · exact ⟨fun _ => ∅,by simp,fun y _ => by simp [encode,hi]⟩
    exact ⟨fun _ => ∅,by simp,fun y _ => by simp only [store, Function.update_of_ne hk]⟩

def count (b p t d : ℕ) := size b / (2*(p+2*t+d+1))

def indices (b p t d : ℕ) : Fin (count b p t d) ↪ Row b where
  toFun i := B (Fin.castLE (Nat.div_le_self _ _) i)
  inj' := by
    intro i j h
    simp only [B, Option.some.injEq, Sum.inr.injEq] at h
    exact Fin.ext (congrArg (@Fin.val (size b)) h)

structure Program (b : ℕ) where
  p : ℕ
  t : ℕ
  d : ℕ
  h : ℕ
  coins : ℕ
  l : ℕ
  run : Fin (2^h) → Fin (coins+1) → Fin (count b p t d) → Attempt b l p t d

namespace Program
variable (P : Program b)

abbrev I := Fin (count b P.p P.t P.d)
abbrev D := Fin (2^P.h)
abbrev C := Fin (P.coins+1)
abbrev names := indices b P.p P.t P.d

def wins (o : Oracle) (a : P.D) (c : P.C) (i : P.I) :=
  (P.run a c i).success (input e P.names o i)

def rate (o : Oracle) (a : P.D) (i : P.I) : ℚ :=
  mass (fun c => P.wins e o a c i) / Fintype.card P.C

def bad (o : Oracle) :=
  (∀ i : P.I, ∃ x, extract e P.names o i = graph x 1) ∧
  ∀ a : P.D, ∑ i : P.I, P.rate e o a i ≤ 2*((P.h:ℚ)+1)

lemma lose (hb : 0 < b) (o : Oracle) :
    ∃ z, P.bad e (store e P.names o z) := by
  have hq : 2*(count b P.p P.t P.d*(P.p+2*P.t+P.d+1)) ≤ size b := by
    rw [mul_left_comm]
    exact Nat.div_mul_le_self _ _
  obtain ⟨x,hx⟩ := simultaneous hb (view e P.names o) P.run (h := P.h)
    (by simp) hq
  refine ⟨full x,fun i => ⟨x i, copy e P.names o (full x) i⟩,fun a => ?_⟩
  simp only [rate, mass, ← sum_div]
  rw [sum_comm]
  exact hx a

lemma locked {o u : Oracle} (agree : agrees (max (2*b+2) P.l) o u)
    (h : P.bad e o) : P.bad e u := by
  have hex (i : P.I) : extract e P.names o i = extract e P.names u i := by
    unfold extract
    rw [agree (2*b+1) (by omega)]
  refine ⟨fun i => by rw [← hex i]; exact h.1 i,fun a => ?_⟩
  have same (i : P.I) : agrees (max (b+1) P.l)
      (input e P.names o i) (input e P.names u i) := by
    intro j hj
    unfold input
    rw [hex i]
    by_cases hjb : j = b
    · subst j; rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne hjb, Function.update_of_ne hjb, agree j (by omega)]
  have hw (i : P.I) : P.rate e u a i = P.rate e o a i := by
    have hf : (fun c => P.wins e u a c i) = (fun c => P.wins e o a c i) :=
      funext fun c => propext (((P.run a c i).finite (same i)).symm)
    unfold rate
    rw [hf]
  simp_rw [hw]
  exact h.2 a

theorem small {o : Oracle} (ho : P.bad e o) (hq : 2*(P.p+2*P.t+P.d+1) ≤ size b)
    (a : P.D) :
    ∃ i : P.I, P.rate e o a i * size b ≤ 8 * ↑(P.p+2*P.t+P.d+1) * ((P.h:ℚ)+1) := by
  let Q := P.p+2*P.t+P.d+1
  let m := count b P.p P.t P.d
  have hpos : 0 < 2*Q := by unfold Q; omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hq)
  have hn : size b ≤ m*(4*Q) := by
    have hh : size b < 2*Q*(m+1) := Nat.lt_mul_div_succ _ hpos
    nlinarith
  let : Nonempty P.I := ⟨⟨0,hm⟩⟩
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (univ_nonempty) fun i _ => h i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, ← sum_mul] at hs
  have hup := mul_le_mul_of_nonneg_right (ho.2 a) (Nat.cast_nonneg (α := ℚ) (size b))
  have hn' : (size b:ℚ) ≤ m*(4*(Q:ℚ)) := by exact_mod_cast hn
  have hu := mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2*((P.h:ℚ)+1) by positivity)
  apply hs.not_ge
  refine (hup.trans hu).trans ?_
  change 2*((P.h:ℚ)+1)*(m*(4*(Q:ℚ))) ≤ m*(8*(Q:ℚ)*((P.h:ℚ)+1))
  apply le_of_eq
  ring
end Program

theorem common (E : ∀ k, Layout k) (M : ∀ _ : ℕ, ∀ k, Program k) :
    ∃ o : Oracle, ∀ i, ∃ b ≥ i, 0 < b ∧ b % 2 = 0 ∧ (M i b).bad (E b) o := by
  apply Prefix.diagonal
  intro i s
  let b := 2*(s.1+i+1)
  have hb : 0 < b := by unfold b; omega
  obtain ⟨z,hz⟩ := (M i b).lose (E b) hb s.2
  refine ⟨(max (2*b+2) (M i b).l,store (E b) (M i b).names s.2 z),?_,?_,?_⟩
  · dsimp only; unfold b; omega
  · intro j hj
    exact (Function.update_of_ne (show j ≠ 2*b+1 by unfold b; omega) _ s.2).symm
  · intro o ho
    exact ⟨b, by unfold b; omega,hb,by unfold b; omega,(M i b).locked (E b) ho hz⟩

end
end Separation.Batch

#print axioms Separation.Batch.copy
#print axioms Separation.Batch.Program.lose
#print axioms Separation.Batch.Program.locked
#print axioms Separation.Batch.Program.small
#print axioms Separation.Batch.common
