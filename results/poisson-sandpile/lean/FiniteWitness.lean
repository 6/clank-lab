import Lattice

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Classical
variable {d : Nat}

def cube (R : Nat) (x : Site d) := ∀ i, -(R : Int) ≤ x i ∧ x i ≤ R

noncomputable def sink (A : Site d → Nat) (R : Nat) : Nat → Site d → Nat
  | 0 => fun _ => 0
  | t+1 => fun x =>
    if cube R x then
      let u := sink A R t
      u x + if (adj x).length ≤ height adj A u x then 1 else 0
    else 0

theorem cone (A : Site d → Nat) (R t : Nat) (x : Site d)
    (inner : ∀ i, -(R : Int) + t ≤ x i ∧ x i + t ≤ R) :
    sink A R t x = count adj A t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have stay : cube R x := by intro i; specialize inner i; omega
    have center := ih x (by intro i; specialize inner i; omega)
    have same : height adj A (sink A R t) x = height adj A (count adj A t) x := by
      unfold height total
      congr 2
      apply List.map_congr_left
      intro y hy
      obtain ⟨i,step'⟩ := mem_adj.mp hy
      have near := ih y (by
        intro j
        have := step'.bounds j
        specialize inner j
        omega)
      rw [center, near]
    simp only [sink, stay, ↓reduceIte, count, same, center]

theorem finite_witness {A : Site d → Nat} (h : Sustained A) (x : Site d) (k : Nat) :
    ∃ t R, ∀ r ≥ R, k ≤ sink A r t x := by
  obtain ⟨t,ht⟩ := h x k
  have aux (l : List (Fin d)) : ∃ n : Nat, ∀ i ∈ l, (x i).natAbs ≤ n := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons i l ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨(x i).natAbs+n, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hg
      · omega
      · specialize hn j hg; omega
  obtain ⟨n,hn⟩ := aux (axes d)
  refine ⟨t,n+t,?_⟩
  intro r hr
  rw [cone A r t x]
  · exact ht
  · intro i; specialize hn i (List.mem_finRange i); omega

theorem finite_of_inputs {A : Site d → Nat} (w : Inputs A) (x : Site d) (k : Nat) :
    ∃ t R, ∀ r ≥ R, k ≤ sink A r t x :=
  finite_witness (main_of_inputs w) x k

theorem sink_le (A : Site d → Nat) (r t : Nat) (x : Site d) :
    sink A r t x ≤ count adj A t x := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have hx := ih x
    have mono : count adj A t x ≤ count adj A (t+1) x := count_mono adj A (Nat.le_succ t) x
    rw [sink]
    dsimp only
    split
    · by_cases e : sink A r t x = count adj A t x
      · have hle : height adj A (sink A r t) x ≤ height adj A (count adj A t) x := by
          unfold height
          rw [e]
          apply Int.add_le_add_left
          suffices ∀ l : List (Site d),
              total (fun y => (sink A r t y : Int) - count adj A t x) l ≤
              total (fun y => (count adj A t y : Int) - count adj A t x) l from this _
          intro l
          induction l with
          | nil => exact Int.le_refl _
          | cons y l tail =>
            simp only [total,List.map_cons,List.sum_cons] at tail ⊢
            have := ih y
            omega
        rw [count]
        dsimp only
        split <;> split <;> omega
      · split <;> omega
    · omega

theorem sink_iff (A : Site d → Nat) : Sustained A ↔
    ∀ x k, ∃ t R, ∀ r ≥ R, k ≤ sink A r t x := by
  constructor
  · exact finite_witness
  · intro h x k
    obtain ⟨t,R,hR⟩ := h x k
    exact ⟨t, Nat.le_trans (hR R (Nat.le_refl _)) (sink_le A R t x)⟩

#print axioms finite_of_inputs
#print axioms sink_iff
end Sandpile.Lattice
