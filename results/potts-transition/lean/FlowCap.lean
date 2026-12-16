import CapMoment
import FlowProject
import FlowClear
import FlowSquare

/- From a rational current directly to the action bound. -/
namespace Potts.Cut
open Network SliceFinite
variable {d q N m : Nat} {α : Type}

def lamp (j : Fin q) (s : V d → Fin q) (x : V d) : Rat := if s x = j then 1 else 0
def diff (N : Nat) (p : V d → Rat) := grad Prod.fst (tip N) p

private theorem natSum (xs : List α) (w : α → Nat) :
    ((xs.map w).sum : Rat) = total xs (fun s => (w s : Rat)) := by
  unfold total
  induction xs <;> simp_all [Rat.natCast_add]

theorem atOne (xs : List α) [DecidableEq α] (a : α) (hn : xs.Nodup) (ha : a ∈ xs)
    (f g : α → Rat) (w : Rat) (h : ∀ x ∈ xs, f x = g x + if x = a then w else 0) :
    total xs f = total xs g + w := by
  rw [← show total xs (fun x => if x = a then w else 0) = w from by
    clear h
    induction xs with
    | nil => simp at ha
    | cons x xs ih =>
      obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
      rcases List.mem_cons.mp ha with e|ha
      · subst x
        have he : total xs (fun x => if x = a then w else 0) = 0 := by
          have he : (xs.map fun x => if x = a then w else 0) = xs.map (fun _ => (0 : Rat)) :=
            List.map_congr_left fun x h => ite_eq_right (by intro e; subst x; contradiction)
          unfold total
          rw [he]
          clear hx hxs ih he hn
          induction xs <;> simp_all [Rat.zero_add]
        change _ + total xs _ = _
        rw [he]; simp [Rat.add_zero]
      · have e : x ≠ a := by intro e; subst x; contradiction
        simpa [total,e,Rat.zero_add] using ih hxs ha]
  rw [add]
  exact congrArg List.sum (List.map_congr_left h)

private theorem edge_shift (H : Nat) (j i k : Fin q) (a b : Fin (m+1)) (p : Rat)
    (hp : (b.val : Rat) - a.val = H * p) :
    (metric (displaced H j a i) (displaced H j b k) : Rat) =
      ↑(metric (displaced H j (0 : Fin (m+1)) i) (displaced H j (0 : Fin (m+1)) k)) +
      (H : Rat)^2 * (p*p + 2*(p*((if k=j then 1 else 0)-(if i=j then 1 else 0)))) := by
  unfold metric
  rw [natSum,natSum]
  apply atOne _ j (List.nodup_finRange q) (List.mem_finRange j)
  intro c _
  by_cases e : c = j
  · subst c
    simp only [displaced,ite_true,Fin.val_zero,Nat.zero_add]
    apply square_shift _ _ _ _ _ _ hp
    by_cases x : k = j <;> by_cases y : i = j <;> simp only [show (j=k) ↔ (k=j) from eq_comm, show (j=i) ↔ (i=j) from eq_comm,x,y,ite_true,ite_false] <;> grind
  · simp [displaced,e,Rat.add_zero]

theorem expand (H : Nat) (j : Fin q) (p : V d → Rat) (f : Shift d m)
    (hf : ∀ x ∈ cube d N, ∀ y ∈ cube d N,
      ((f y).val : Rat) - ((f x).val : Rat) = H * (p y - p x)) (s : V d → Fin q) :
    (action N (displaced H j) f s : Rat) =
    ↑(action N (displaced H j) (fun _ => (0 : Fin (m+1))) s) +
    (H : Rat)^2 * (dot (edges d N) (diff N p) (diff N p) +
       2*dot (edges d N) (diff N p) (diff N (lamp j s))) := by
  unfold action charge
  rw [natSum,natSum]
  change _ = total _ _ + _ * (total _ _ + _ * total _ _)
  rw [linear,add,linear,add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact edge_shift H j _ _ _ _ _ (hf e.1 ((mem_edges e).mp he) _ (Transfer.wrapMem N _))

theorem cap_of_flow {T : (V d → Fin q) → Nat} {J : Nat} {j : Fin q}
    (w : Edge d → Rat)
    (cost : dot (edges d N) w w + 2 ≤ 2*(J : Rat))
    (test : ∀ s, 0 < T s → dot (edges d N) w (diff N (lamp j s)) + (T s : Rat) ≤ 1) :
    Cap N j T J := by
  obtain ⟨p,hn,he⟩ := project (edges d N) Prod.fst (tip N) w
  obtain ⟨H,m,hH,f,hf⟩ := Network.clear (cube d N) p
  refine ⟨m,H,hH,f,fun s hs => ?_⟩
  change dot _ (diff N p) (diff N p) ≤ _ at hn
  have h := he (lamp j s)
  change dot _ (diff N p) (diff N (lamp j s)) = dot _ w (diff N (lamp j s)) at h
  have t := test s hs
  have hh : dot (edges d N) (diff N p) (diff N p) +
      2 * dot (edges d N) w (diff N (lamp j s)) + 2*(T s : Rat) ≤ 2*(J : Rat) := by grind
  have hy := Rat.mul_le_mul_of_nonneg_left hh (Rat.pow_nonneg Rat.natCast_nonneg :
    0 ≤ (H : Rat)^2)
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,expand H j p f hf,h,
    show ((2 : Nat) : Rat) = 2 from rfl]
  grind

#print axioms cap_of_flow
end Potts.Cut
