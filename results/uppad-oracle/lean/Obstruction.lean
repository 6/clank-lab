import Tape
import Challenge
import Direct
namespace BlackBox
open Separation Function Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

def EOL (O : Language) (a : Schema k) :=
  let z : Wire k := fun _ => false
  (readSource a O z).1 = z ∧ (readSource a O z).2 ≠ z

def Three (O : Language) (a : Schema k) :=
  (univ.filter (Sol (fun _ => false) (readSource a O))).card = 3

theorem hard (w : Wld Block) (i : Idx k) :
    EOL (language (book w)) (shape i) ∧ Three (language (book w)) (shape i) := by
  constructor
  · unfold EOL
    simp only [← zeroWire,read_shape,source,start,ne_eq,Equiv.apply_eq_iff_eq]
    simp [A]
  · have hn : 1 ≤ n k := by
      have h := size_large (b k)
      unfold n b at *
      omega
    rw [Three,← Challenge.three_solutions (w k i) hn]
    apply Finset.card_equiv (wire k).symm
    simp only [mem_filter,mem_univ,true_and,decoded,source,implies_true]

/-- A reduction with polynomial cost and reciprocal success on every
well-started three-solution input of the displayed family. The tape type, probabilities
and program are shared only across the equal-size records at each k.
This allows even a different program for each tape. -/
def Reduction (U : Decoder) (O : Language) (K : Type)
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] :=
  ∃ A D B E r : ℕ, ∀ k ≥ r,
    ∃ (C : Type) (_ : Fintype C) (p : C → K) (d : C → Packet),
    (∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1 ∧ (∀ c, (d c).clock ≤ budget A D k) ∧
    ∀ i : Idx k, EOL O (shape i) → Three O (shape i) →
      1 / ((budget B E k : K) + 1) ≤ chance p (fun c => accepts U O (shape i) (d c))

lemma mono_budget {A D B E : ℕ} (ha : A ≤ B) (hd : D ≤ E) :
    budget A D k ≤ budget B E k :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_right (by omega) hd)

theorem obstruction (U : Decoder) :
    ∃ O : Language, (∀ k (i : Idx k), EOL O (shape i) ∧ Three O (shape i)) ∧
      ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K], ¬ Reduction U O K := by
  obtain ⟨O,⟨w,rfl⟩,h⟩ := randomized U
  refine ⟨_,fun _ => hard w,?_⟩
  rintro K _ _ _ ⟨A,D,B,E,r,g⟩
  obtain ⟨l,hl⟩ := h (max A B) (max D E)
  let k := max l r
  obtain ⟨C,inst,p,d,hp,hm,hd,hg⟩ := g k (le_max_right _ _)
  obtain ⟨i,hi⟩ := hl k (le_max_left _ _) C K p hp hm d
    (fun c => (hd c).trans (mono_budget (le_max_left _ _) (le_max_left _ _)))
  have hv := hard w i
  refine hi.not_ge (le_trans ?_ (hg i hv.1 hv.2))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  exact_mod_cast Nat.succ_le_succ (mono_budget (k:=k) (le_max_right A B) (le_max_right D E))

#print axioms hard
#print axioms obstruction
end
end BlackBox
