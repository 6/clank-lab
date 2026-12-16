import Sources
import Pattern
import PinExchange
import WireColour

/- Condition only on the earlier sites and the rim. -/
namespace Potts
open FK Transfer SliceFinite Reservoir
open scoped Classical

def Separated {d : Nat} (n N : Nat) (rs : List (V d)) : Prop :=
  ∀ i, ∀ hi : i < rs.length, boxFits n N rs[i] ∧
    ∀ x ∈ rs.take i, ¬ interior n (unshift rs[i] (wrap N x))

namespace Conditioning
variable {d q n N : Nat} {t : Odds}

theorem scale {α : Type} (xs : List α) (c : Nat) (w : α → Nat) :
    c * (xs.map w).sum = (xs.map fun x => c * w x).sum := by
  induction xs <;> simp_all [Nat.mul_add]

private theorem combine {α β : Type} (xs : List α) (key : α → β) (u v : α → Nat)
    (h : ∀ k ∈ xs.map key, (xs.map fun x => if key x = k then u x else 0).sum ≤
      (xs.map fun x => if key x = k then v x else 0).sum) :
    (xs.map u).sum ≤ (xs.map v).sum := by
  let tot (ks : List β) (w : α → Nat) :=
    (xs.map fun x => if key x ∈ ks then w x else 0).sum
  have sub (ks : List β) (hk : ks ⊆ xs.map key) : tot ks u ≤ tot ks v := by
    induction ks with
    | nil => simp [tot]
    | cons k ks ih =>
      have hh := ih (fun _ hx => hk (List.mem_cons_of_mem _ hx))
      by_cases he : k ∈ ks
      · have eq (w) : tot (k::ks) w = tot ks w := by
          unfold tot
          apply congrArg List.sum
          apply List.map_congr_left
          intro x _
          by_cases e : key x = k <;> simp [e, he]
        rwa [eq,eq]
      · have eq (w) : tot (k::ks) w =
            (xs.map fun x => if key x = k then w x else 0).sum + tot ks w := by
          unfold tot
          rw [← sum_add]
          apply congrArg List.sum
          apply List.map_congr_left
          intro x _
          by_cases e : key x = k <;> simp [e, he]
        rw [eq,eq]
        exact Nat.add_le_add (h _ (hk (by simp))) hh
  have full (w) : tot (xs.map key) w = (xs.map w).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact ite_eq_left (List.mem_map_of_mem hx)
  rw [← full,← full]
  exact sub _ (by exact fun _ h => h)

private theorem compare (hq : 0 < q) (hn : 0 < n)
    (hs : 1000 * hit d q t n < mass d q t n (wired n))
    (a : V d) (ha : boxFits n N a) (ps : List (V d))
    (hout : ∀ x ∈ ps, ¬ interior n (unshift a (wrap N x)))
    (hr : ∀ z ∈ cube d n, rim n z → shift a z ∈ ps)
    (ξ : V d → Fin q) (j : Fin q) :
    10000*q * mass d q t N (fun f => pattern ps ξ f ∧ (f a).1 = j) ≤
    (10000+10*q) * mass d q t N (pattern ps ξ) := by
  have hw := wired_colour hq hn t (d := d)
  have hw' : 10000*q * mass d q t n (fun f => wired n f ∧ (f (zero d)).1.val = 0) ≤
      (10000+10*q) * mass d q t n (wired n) := by
    have hm := Nat.mul_le_mul_left q (Nat.le_of_lt hs)
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm q 1000] at hm ⊢
    omega
  have hpos := Nat.mul_pos (pins_pos hq N t ps) (show 0 < mass d q t n (wired n) by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = 10000*q * ((mass d q t N (fun f => pattern ps ξ f ∧ (f a).1 = j) *
          mass d q t N (pins ps)) * mass d q t n (wired n)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (pattern_bound hq t ps ξ a j))
    _ = mass d q t N (pattern ps ξ) * mass d q t N (pins ps) *
        (10000*q * mass d q t n (fun f => wired n f ∧ (f (zero d)).1.val = 0)) := by
      rw [Nat.mul_assoc (mass d q t N (pattern ps ξ)), pins_exchange hq hn t a ha ps hout hr]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hw'
    _ = _ := by ac_rfl

theorem past (hq : 0 < q) (hn : 0 < n)
    (hs : 1000 * hit d q t n < mass d q t n (wired n))
    (rs : List (V d)) (sep : Separated n N rs) (j : Fin q) :
    PastBound N rs j (ensemble d q N hq) (boltz t N) := by
  intro i hi f
  let a := rs[i]
  let ps := rs.take i ++ (rimKeys d n).map (shift a)
  obtain ⟨ha,ho⟩ := sep i hi
  have hr (z) (hz : z ∈ cube d n) (h : rim n z) : shift a z ∈ ps := by
    exact List.mem_append_right _ (List.mem_map_of_mem (by simp [rimKeys,hz,h]))
  have hout (x) (hx : x ∈ ps) : ¬ interior n (unshift a (wrap N x)) := by
    rcases List.mem_append.mp hx with hp | hp
    · exact ho x hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    simp only [rimKeys,List.mem_filter,decide_eq_true_eq] at hz
    rw [wrapCube (boxFitsMem ha hz.1),unshiftShift]
    obtain ⟨l,hl⟩ := hz.2
    intro h
    have := h l
    omega
  let key (s : V d → Fin q) (x : V d) := if x ∈ ps then s (wrap N x) else j
  unfold avg
  rw [scale]
  apply combine _ key
  intro ξ hξ
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hξ
  have eq (s : V d → Fin q) : pattern ps (key v) (closedState N s) ↔ key s = key v := by
    constructor
    · intro h
      funext x
      by_cases hx : x ∈ ps
      · simpa [key,hx,closedState] using h x hx
      · simp [key,hx]
    · intro h x hx
      rw [← h]
      simp [key,hx,closedState]
  have count (s) (h : key s = key v) : marksAt N rs j i s = marksAt N rs j i v := by
    apply congrArg List.length
    apply List.filter_congr
    intro x hx
    have hp : x ∈ ps := List.mem_append_left _ hx
    simpa [key,hp] using congrArg (fun u => u == j) (congrFun h x)
  have cmp := compare hq hn hs a ha ps hout hr (key v) j
  have pat (u w : State d q) (e : ∀ x, (u x).1 = (w x).1) :
      pattern ps (key v) u ↔ pattern ps (key v) w := by simp only [pattern,e]
  rw [mass_spins hq t _ (fun u w e => and_congr (pat u w e) (by rw [e])),
      mass_spins hq t _ pat] at cmp
  have hh := Nat.mul_le_mul_left (f (marksAt N rs j i v)) cmp
  rw [scale,scale,scale,scale] at hh
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hh (Nat.le_of_eq ?_)) <;>
    apply congrArg List.sum <;> apply List.map_congr_left <;> intro s _ <;>
    by_cases h : key s = key v
  · by_cases hj : s (wrap N a) = j <;>
      simp only [eq,h,count s h, true_and,ite_true,show rs[i] = a from rfl] <;>
      simp [closedState,boltz,hj] <;> ac_rfl
  · simp [eq,h]
  · simp [eq,h,count s h,boltz]
    ac_rfl
  · simp [eq,h]

#print axioms past
end Conditioning
end Potts
