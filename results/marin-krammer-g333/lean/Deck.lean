import Descent

/- Read back the finite monomial action from
   any regular point, including points with a zero coordinate. -/
namespace Marin.Paths
open Rigidity
noncomputable section
set_option maxHeartbeats 1500000
variable (r : Root)

lemma phases (i j : Fin 3) : phase r (i+j) = phase r i * phase r j := by
  unfold phase
  rw [← pow_add, Fin.val_add, ← Nat.mod_add_div (i.val+j.val) 3] -- normalize the exponent
  simp [pow_add,pow_mul,r.cube]

lemma faithful_phase : Function.Injective (phase r) := by
  have a := r.prim
  have b : r.ω ^ 2 ≠ 1 := by
    intro h
    apply a
    simpa [pow_succ r.ω 2,h] using r.cube
  have c : r.ω ^ 2 ≠ r.ω := by
    intro h
    apply a
    simpa only [pow_succ r.ω 2,h,← pow_two] using r.cube
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [phase,a,a.symm,b,b.symm,c,c.symm]

def coord (x : X) : Fin 3 → ℂ := ![x.val.1,x.val.2.1,x.val.2.2]
lemma distinct (x : X) : Function.Injective (fun j => (coord x j)^3) := by
  obtain ⟨a,b,c⟩ := x.property
  intro i j
  fin_cases i <;> fin_cases j <;> simp [coord,a,a.symm,b,b.symm,c,c.symm]

def axes : DeckWord → Mirror → Mirror
  | [] => id
  | i :: u => fun p => swap (gen i) (axes u p)

lemma undo (w) (p) : axes w.reverse (axes w p) = p := by
  have app (u v : DeckWord) (q) : axes (u++v) q = axes u (axes v q) := by
    induction u <;> simp [axes, *]
  induction w <;> simp [List.reverse_cons,app,axes,mirrors.1, *]

def read (x : X) (p : Mirror) := coord x p.1 / phase r p.2

lemma reflect_read (i) (x : X) (p : Mirror) :
    read r (reflect r i x) (swap (gen i) p) = read r x p := by
  have neg (j) : phase r (-j) = (phase r j)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← phases,neg_add_cancel]; rfl
  rw [← Labels.decode, ← Labels.projected]
  obtain ⟨a,b⟩ := p
  induction i using Fin.cases <;> fin_cases a <;>
    simp [read,coord,Labels.apply,Labels.cp,reflect,actV,phases,neg,phase_ne]
  all_goals field_simp [phase_ne] <;> ring

lemma move_read (w) (x : X) (p : Mirror) :
    read r (move r w x) (axes w p) = read r x p := by
  induction w <;> simp [move,axes,reflect_read, *]

def Balanced (p q t : Mirror) : Prop :=
  p.1 ≠ q.1 ∧ q.1 ≠ t.1 ∧ t.1 ≠ p.1 ∧ p.2 + q.2 + t.2 = 0
instance (p q t) : Decidable (Balanced p q t) := by unfold Balanced; infer_instance

lemma balance {p q t} (h : Balanced p q t) (w) : Balanced (axes w p) (axes w q) (axes w t) := by
  have step : ∀ i a b c, Balanced a b c →
      Balanced (swap (gen i) a) (swap (gen i) b) (swap (gen i) c) := by decide +kernel
  induction w with
  | nil => exact h
  | cons i w ih => exact step i _ _ _ ih

lemma free {w x} (h : move r w x = x) (p) : axes w p = p := by
  have e (a) := move_read r w x a
  simp only [h,read] at e
  have ax (a) : (axes w a).1 = a.1 := by
    apply distinct x
    simpa only [div_pow,phase_cube,div_one] using congrArg (fun z : ℂ => z ^ (3:ℕ)) (e a)
  have nz (a) (ha : coord x a.1 ≠ 0) : (axes w a).2 = a.2 := by
    apply faithful_phase r
    have eq := (div_eq_div_iff (phase_ne r _) (phase_ne r _)).mp (e a)
    rw [ax] at eq
    exact (mul_left_cancel₀ ha eq).symm
  refine Prod.ext (ax p) ?_
  by_cases hp : coord x p.1 = 0
  · obtain ⟨q,t,hb⟩ := (show ∀ a, ∃ b c, Balanced a b c by decide) p
    have key (a : Mirror) (ne : p.1 ≠ a.1) : coord x a.1 ≠ 0 := fun ha =>
      ne (distinct x (by dsimp; rw [ha,hp]))
    have s := (balance hb w).2.2.2
    rw [nz q (key _ hb.1),nz t (key _ hb.2.2.1.symm)] at s
    exact add_right_cancel (add_right_cancel (s.trans hb.2.2.2.symm))
  · exact nz _ hp

lemma axes_eq {u w x} (h : move r u x = move r w x) : axes u = axes w := by
  have h' : move r (w.reverse ++ u) x = x := by rw [append,h,reverse]
  funext p
  have d : axes (w.reverse ++ u) p = axes w.reverse (axes u p) := by
    generalize w.reverse = v
    clear h h'
    induction v <;> simp [axes, *]
  have eq := congrArg (axes w.reverse.reverse) (d.symm.trans (free r h' p))
  rw [undo,List.reverse_reverse] at eq
  exact eq

lemma same_move {u w} (h : axes u = axes w) (x : X) : move r u x = move r w x := by
  have k (j : Fin 3) : coord (move r u x) j = coord (move r w x) j := by
    let p : Mirror := (j,0)
    have a := move_read r u x (axes w.reverse p)
    have b := move_read r w x (axes w.reverse p)
    have z : axes w (axes w.reverse p) = p := by simpa using undo w.reverse p
    rw [h,z] at a
    rw [z] at b
    exact (div_left_inj' (phase_ne r p.2)).mp (a.trans b.symm)
  exact Subtype.ext (Prod.ext (k 0) (Prod.ext (k 1) (k 2)))

def relabel : DeckWord → Rigidity.Slot → Rigidity.Slot
  | [] => id
  | i :: w => fun a => relabel w (Labels.permute i a)

lemma intertwine (w : DeckWord) (p : Mirror) (a : Rigidity.Slot) :
    swap (mirror a) (axes w p) = axes w (swap (mirror (relabel w a)) p) := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih =>
    simp only [axes,relabel,← ih,Labels.action,← mirrors.2.1,mirrors.1]

lemma frame (k : Type) [CommRing k] (u w) (h : move r u base = move r w base) :
    closing k u = closing k w := by
  have eq (a) : relabel u a = relabel w a := by
    apply Labels.labels.injective
    apply (show ∀ b c, (∀ p, swap b p = swap c p) → b = c by decide)
    intro p
    apply (Function.LeftInverse.injective (show Function.LeftInverse (axes w.reverse)
      (axes w) from undo w))
    have g := intertwine u p a
    rw [axes_eq r h] at g
    exact g.symm.trans (intertwine w p a)
  have col (v : DeckWord) (a) : Matrix.toLin' (closing k v) (e a) = e (relabel v a) := by
    induction v generalizing a with
    | nil => rw [closing,Matrix.toLin'_one]; rfl
    | cons i v ih => rw [closing,Matrix.toLin'_mul,LinearMap.comp_apply,perm_col,ih]; rfl
  apply Matrix.toLin'.injective
  apply (Pi.basisFun k Explicit.Ix).ext
  intro j
  have hh : Pi.basisFun k Explicit.Ix j = e (slot j) := by
    rw [Pi.basisFun_apply, e, show idx (slot j) = j from numbering.left_inv j]
  rw [hh,col,col,eq]

#print axioms free
#print axioms frame
end
end Marin.Paths
