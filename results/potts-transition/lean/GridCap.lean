import TorusSplit
import Mesh
import Past

/- Remove the mesh after clearing the common energy.
   Clipping costs a second copy of the unshifted sum. -/
namespace Potts.Cut
open Grid SliceFinite
variable {d q m N : Nat} {α : Type}

private theorem delta (i : Fin q) (H : Nat) (xs : List (Fin q)) (hn : xs.Nodup) :
    (xs.map fun c => if c = i then H else 0).sum = if i ∈ xs then H else 0 := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hc,hcs⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.sum_cons,ih hcs]
    by_cases e : c = i
    · subst c; simp [hc]
    · simp [e,Ne.symm e]

private theorem distance (H : Nat) (j i k : Fin q) :
    metric (displaced H j (0 : Fin (m+1)) i) (displaced H j (0 : Fin (m+1)) k) =
      if i = k then 0 else 2*H^2 := by
  by_cases h : i = k
  · subst i; simp [metric,sq,List.map_const',List.sum_replicate_nat]
  rw [ite_eq_right h]
  have eq (c : Fin q) : sq (displaced H j (0 : Fin (m+1)) i c).val
      (displaced H j (0 : Fin (m+1)) k c).val =
      (if c = i then H^2 else 0) + (if c = k then H^2 else 0) := by
    by_cases a : c = i <;> by_cases b : c = k <;>
      simp [displaced,sq,a,b] <;> grind
  unfold metric
  simp only [eq,SliceFinite.sum_add,delta _ _ _ (List.nodup_finRange _),List.mem_finRange,ite_true]
  omega

theorem reference (H : Nat) (j : Fin q) (s : V d → Fin q) :
    action N (displaced H j) (fun _ => (0 : Fin (m+1))) s + 2*H^2 * energy N s =
      2*H^2 * (edges d N).length := by
  unfold action charge cost energy
  simp only [distance,tip]
  induction edges d N with
  | nil => simp
  | cons e es ih =>
    by_cases h : s e.1 = s (wrap N (step e.1 e.2 1)) <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,beq_iff_eq,h,ite_true,
        ite_false,List.length_cons,Nat.mul_succ] <;> omega

def Cap (N : Nat) (j : Fin q) (T : (V d → Fin q) → Nat) (J : Nat) : Prop :=
  ∃ m H : Nat, 0 < H ∧ ∃ f : Shift d m, ∀ s, 0 < T s →
    action N (displaced H j) f s + 2*H^2 * T s ≤
    action N (displaced H j) (fun _ => (0 : Fin (m+1))) s + 2*H^2 * J

theorem linear (xs : List α) (f : α → Rat) (c : Rat) :
    c * total xs f = total xs (fun s => c * f s) := by
  induction xs <;> simp_all [total,Rat.mul_add]

theorem add (xs : List α) (f g : α → Rat) :
    total xs f + total xs g = total xs (fun s => f s + g s) := by
  unfold total
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem monoSum (xs : List α) {f g : α → Rat} (h : ∀ s, f s ≤ g s) :
    total xs f ≤ total xs g := by
  unfold total
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have := h a
    grind

private theorem cancel (b : Rat) (hb : 1 ≤ b) (a k : Nat) :
    b^(a+k) * (b⁻¹)^a = b^k := by
  rw [power_add,Rat.mul_comm (b^a),Rat.mul_assoc,← Grid.mul_pow,Rat.mul_inv_cancel b (by grind)]
  rw [show (1 : Rat)^a = 1 by induction a <;> simp_all [Rat.pow_succ,Rat.mul_one],Rat.mul_one]

theorem fromCap (hN : 0 < N) (hq : 0 < q) {j : Fin q} {T : (V d → Fin q) → Nat}
    {J : Nat} (hc : Cap N j T J) (r : Rat) (hr : 1 ≤ r) :
    total (ensemble d q N hq) (fun s => r^(energy N s + T s)) ≤
    2 * total (ensemble d q N hq) (fun s => r^(energy N s + J)) := by
  obtain ⟨m,H,hH,f,hf⟩ := hc
  let xs := ensemble d q N hq
  let D := 2*H^2
  let C := D*((edges d N).length + J)
  let ys := xs.map fun s => energy N s + J
  suffices poly (xs.map fun s => energy N s + T s) r ≤ poly (ys ++ ys) r by
    simpa [total,poly,ys,xs,List.map_map,Function.comp_def,show (2 : Rat) = 1+1 by grind,
      Rat.add_mul,Rat.one_mul] using this
  apply off_grid _ _ (D := D) (Nat.mul_pos (by decide) (Nat.pow_pos hH)) _ _ hr
  intro b hb
  let g := displaced (m := m) H j
  let z : Shift d m := fun _ => 0
  let A := action (d := d) N g
  have eq (s) : A z s + D*(energy N s + J) = C := by
    rw [Nat.mul_add,← Nat.add_assoc,show A z s + D*energy N s = D*(edges d N).length from
      reference H j s]
    exact (Nat.mul_add ..).symm
  have ref (s) : b^C * (b⁻¹)^(A z s) = (b^D)^(energy N s + J) := by
    rw [← eq s, cancel b hb, Grid.iterate]
  have step (s) : (b^D)^(energy N s + T s) ≤
      b^C * (b⁻¹)^(A f s) + b^C * (b⁻¹)^(A z s) := by
    have pos (a) : 0 ≤ b^C * (b⁻¹)^(A a s) := Rat.le_of_lt
      (Rat.mul_pos (Rat.pow_pos (by grind)) (Rat.pow_pos (Rat.inv_pos.mpr (by grind))))
    by_cases ht : 0 < T s
    · have hs : A f s + D*T s ≤ A z s + D*J := hf s ht
      have he := eq s
      rw [Nat.mul_add] at he
      have hle : A f s + D*(energy N s + T s) ≤ C := by rw [Nat.mul_add]; omega
      have hn := Rat.mul_le_mul_of_nonneg_right (expMono hb hle)
        (Rat.le_of_lt (Rat.pow_pos (Rat.inv_pos.mpr (by grind))) : 0 ≤ (b⁻¹)^(A f s))
      rw [cancel b hb,← Grid.iterate] at hn
      have := pos z
      grind
    · have hn := expMono (unit hb D) (show energy N s + T s ≤ energy N s + J by omega)
      rw [ref]
      have := pos f
      grind
  have dom := Rat.mul_le_mul_of_nonneg_left (domination hN hq b hb H j f)
    (Rat.le_of_lt (Rat.pow_pos (by grind)) : 0 ≤ b^C)
  have h := monoSum xs step
  rw [← add,← linear,← linear] at h
  have hz : b^C * Z N hq b g z = poly ys (b^D) := by
    unfold Z
    rw [linear]
    simp only [show action (d := d) N g = A from rfl,ref,poly,ys,List.map_map,Function.comp_def,total,xs]
  change b^C * Z N hq b g f ≤ b^C * Z N hq b g z at dom
  have h' := Rat.le_trans h (Rat.add_le_add_right.mpr dom)
  change _ ≤ b^C * Z N hq b g z + b^C * Z N hq b g z at h'
  rw [hz] at h'
  simpa only [poly,List.map_append,List.sum_append,List.map_map,Function.comp_def,total] using h'

#print axioms fromCap
end Potts.Cut
