import Path
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith


noncomputable section
namespace Graham.Spindle

def edges : List (Fin 7 × Fin 7) :=
  [(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)]

/-- Both diamonds have to identify their opposite tips. -/
theorem forced : ∀ c : Fin 7 → Fin 3, ∃ e ∈ edges, c e.1 = c e.2 := by
  suffices ∀ a b c d e f g : Fin 3,
      a=b ∨ a=c ∨ b=c ∨ b=d ∨ c=d ∨ a=e ∨ a=f ∨ e=f ∨ e=g ∨ f=g ∨ d=g by
    intro c
    simpa [edges] using this (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
  decide

def vertices : Fin 7 → ℂ :=
  let a : ℂ := ⟨Real.sqrt 3 / 2, 1/2⟩
  let b : ℂ := ⟨Real.sqrt 3 / 2, -1/2⟩
  let u : ℂ := ⟨5/6, Real.sqrt 11 / 6⟩
  ![0,a,b,a+b,u*a,u*b,u*(a+b)]

/-- Rotate one diamond through an angle with cosine 5/6. -/
theorem unit : ∀ e ∈ edges, ‖vertices e.1 - vertices e.2‖ = 1 := by
  let a : ℂ := ⟨Real.sqrt 3 / 2, 1/2⟩
  let b : ℂ := ⟨Real.sqrt 3 / 2, -1/2⟩
  let u : ℂ := ⟨5/6, Real.sqrt 11 / 6⟩
  have three := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have eleven := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)
  have na : ‖a‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    convert Real.sqrt_one using 2
    dsimp [a]
    nlinarith
  have nb : ‖b‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    convert Real.sqrt_one using 2
    dsimp [b]
    nlinarith
  have nu : ‖u‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    convert Real.sqrt_one using 2
    dsimp [u]
    nlinarith
  have nab : ‖a-b‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [a,b]
    norm_num
  have tip : ‖a+b-u*(a+b)‖ = 1 := by
    rw [← one_sub_mul, norm_mul]
    rw [Complex.norm_def, Complex.norm_def, ← Real.sqrt_mul (Complex.normSq_nonneg _)]
    convert Real.sqrt_one using 2
    simp [a,b,u,Complex.normSq_apply]
    ring_nf
    rw [eleven]
    norm_num
  change ∀ e ∈ edges, ‖(![0,a,b,a+b,u*a,u*b,u*(a+b)] : Fin 7 → ℂ) e.1 -
    (![0,a,b,a+b,u*a,u*b,u*(a+b)] : Fin 7 → ℂ) e.2‖ = 1
  simp [edges, ← mul_sub, na, nb, nu, nab, tip]

/-- No accidental identification of sites. -/
theorem distinct : Function.Injective vertices := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)
  have h : 5 < Real.sqrt 11 * Real.sqrt 3 ∧ Real.sqrt 11 * Real.sqrt 3 < 6 := by
    have h : (Real.sqrt 11 * Real.sqrt 3)^2 = 33 := by rw [mul_pow,a,b]; norm_num
    constructor <;> nlinarith [show 0 ≤ Real.sqrt 11 * Real.sqrt 3 by positivity]
  intro i j hij
  have hi := congrArg Complex.im hij
  have hr := congrArg Complex.re hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals norm_num [vertices] at hi
  all_goals norm_num [vertices] at hr
  all_goals linarith only [hi,hr,h.1,h.2,Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)]

/-- A nonfull endpoint propagates across an edge,
and maximizers would then give a proper colouring. -/
theorem fullness (full : Fin 7 → Prop) (pick : Fin 7 → Fin 3)
    (propagate : ∀ e ∈ edges, full e.1 ↔ full e.2)
    (disjoint : ∀ e ∈ edges, ¬full e.1 → pick e.1 ≠ pick e.2) :
    ∀ i, full i := by
  simp only [edges,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at propagate
  obtain ⟨a,b,_,c,_,d,e,_,f,_⟩ := propagate
  have all (i : Fin 7) : full 0 ↔ full i := by
    fin_cases i
    exacts [Iff.rfl,a,b,a.trans c,d,e,d.trans f]
  obtain ⟨k,hk,eq⟩ := forced pick
  exact fun i => (all i).mp ((all k.1).mpr (Classical.byContradiction fun h => disjoint k hk h eq))

/-- Equality rigidity is only needed at 3/5. -/
theorem weighted (t : ℝ) (ht : t = 4/7 ∨ t = 3/5)
    (w : Fin 7 → ℝ) (bounds : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ e ∈ edges, 0 < w e.1 → 0 < w e.2 → w e.1 + w e.2 ≤ t) :
    (∑ i, w i) ≤ 7*t/2 ∧
    (t = 3/5 → (∑ i, w i) = 21/10 → ∀ i, w i = 3/10) := by
  have edge : ∀ e ∈ edges, TriangleSpindle.Edge t (w e.1) (w e.2) := by
    intro e he
    rcases (bounds e.1).1.eq_or_lt with h₁|h₁
    · exact .inl h₁.symm
    rcases (bounds e.2).1.eq_or_lt with h₂|h₂
    · exact .inr (.inl h₂.symm)
    exact .inr (.inr (h e he h₁ h₂))
  simp only [edges,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at edge
  obtain ⟨ab,ac,bc,bd,cd,ae,af,ef,eg,fg,dg,_⟩ := edge
  rw [show ∑ i, w i = w 0+w 1+w 2+w 3+w 4+w 5+w 6 by
    simp only [Fin.sum_univ_succ]; norm_num; ring]
  rcases le_or_gt (w 0+w 1+w 2+w 3+w 4+w 5+w 6) 2 with small|big
  · constructor
    · rcases ht with rfl|rfl <;> linarith
    · intro _ eq; linarith
  obtain ⟨le,eq⟩ := TriangleSpindle.spindle (show 0 ≤ t by rcases ht with rfl|rfl <;> norm_num)
    (by rcases ht with rfl|rfl <;> norm_num) (bounds 0).2 (bounds 1).2 (bounds 2).2
    (bounds 3).2 (bounds 4).2 (bounds 5).2 (bounds 6).2 ab ac bc bd cd ae af ef eg fg dg big
  refine ⟨by linarith, ?_⟩
  intro h₃ hsum i
  obtain ⟨a,b,c,d,e,f,g⟩ := eq (by linarith)
  fin_cases i <;> simp <;> linarith

#print axioms forced
#print axioms unit
#print axioms distinct
#print axioms fullness
#print axioms weighted
end Graham.Spindle
