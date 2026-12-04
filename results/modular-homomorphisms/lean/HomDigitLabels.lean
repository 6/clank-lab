import HomQuerySpecializations
import Mathlib.Tactic.Linarith

open HomDigits HomRelDigits HomTransfer

namespace HomDigitLabels

/-- Number of cuts among the first i boundaries in column x. -/
def cuts (c : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => cuts c x i + if c i≤x then 1 else 0

/-- Every column contains its zeroth segment, even if all copies coincide. -/
def base (c : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | x+1 => base c b x + (cuts c x b+1)

theorem cuts_mono (c : ℕ → ℕ) (x : ℕ) : Monotone (cuts c x) :=
  monotone_nat_of_le_succ (fun i => by simp [cuts])

theorem base_strict (c : ℕ → ℕ) (b : ℕ) : StrictMono (base c b) :=
  strictMono_nat_of_lt_succ (fun x => by simp [base])

theorem cuts_sum (c : ℕ → ℕ) (x b : ℕ) :
    cuts c x b = ∑ i ∈ Finset.range b, (if c i≤x then 1 else 0) := by
  induction b with
  | zero => simp [cuts]
  | succ b ih => rw [cuts,ih,Finset.sum_range_succ]

/-- A fixed number b of truncated subtractions computes the base, independent of x. -/
theorem base_formula (c : ℕ → ℕ) (b x : ℕ) :
    base c b x = x + ∑ i ∈ Finset.range b, (x-c i) := by
  induction x with
  | zero => simp [base]
  | succ x ih =>
    have hd (i : ℕ) : x+1-c i = (x-c i) + (if c i≤x then 1 else 0) := by
      split <;> omega
    simp only [base, ih, hd, Finset.sum_add_distrib, cuts_sum]
    omega

theorem cuts_fill (c : ℕ → ℕ) (x b : ℕ) {d : ℕ} (hd : d≤cuts c x b) :
    ∃ i≤b, cuts c x i=d := by
  induction b with
  | zero => exact ⟨0, le_rfl, by simp [cuts] at hd; exact hd.symm⟩
  | succ b ih =>
    by_cases h : d≤cuts c x b
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩
    · refine ⟨b+1,le_rfl,?_⟩
      by_cases hcb : c b≤x
      · simp only [cuts,if_pos hcb] at hd ⊢
        omega
      · simp only [cuts,if_neg hcb,Nat.add_zero] at hd ⊢
        omega

theorem base_locate (c : ℕ → ℕ) (b n : ℕ) {d : ℕ} (hd : d<base c b n) :
    ∃ x<n, base c b x≤d ∧ d<base c b (x+1) := by
  induction n with
  | zero => simp [base] at hd
  | succ n ih =>
    by_cases h : d<base c b n
    · obtain ⟨x,hx,hl,hh⟩ := ih h
      exact ⟨x,by omega,hl,hh⟩
    · exact ⟨n,by omega,by omega,hd⟩

variable {A : Type} [LinearOrder A] {n b : ℕ}

def coords (g : Fin b → DifferenceGuess A n) (i : ℕ) : ℕ :=
  if h : i<b then (g ⟨i,h⟩).coordinate.val else 0

@[simp] theorem coords_fin (g : Fin b → DifferenceGuess A n) (i : Fin b) :
    coords g i.val = (g i).coordinate.val := by simp [coords]

def label (g : Fin b → DifferenceGuess A n) (z : Fin (b+1) × Fin n) :
    Fin (base (coords g) b n) :=
  ⟨base (coords g) b z.2 + cuts (coords g) z.2 z.1, by
    have hi := cuts_mono (coords g) z.2 (show z.1.val≤b by omega)
    have hx := (base_strict (coords g) b).monotone (show z.2.val+1≤n by omega)
    simp only [base] at hx
    omega⟩

theorem label_respects (g : Fin b → DifferenceGuess A n)
    (x y : Fin (b+1) × Fin n) (h : PrefixEq g x y) : label g x=label g y := by
  obtain ⟨i,j,hj,rfl,rfl⟩ := h
  apply Fin.ext
  change _ + cuts _ _ i.val = _ + cuts _ _ (i.val+1)
  simp [cuts,show ¬(g i).coordinate.val≤j.val by omega]

def project (g : Fin b → DifferenceGuess A n) :
    QueryVertices g → Fin (base (coords g) b n) := Quot.lift (label g) (label_respects g)

/-- Equal cut counts within a column are joined by adjacent common-prefix identifications. -/
theorem segment_connected (g : Fin b → DifferenceGuess A n) (x : Fin n) (i j : Fin (b+1))
    (hij : i≤j) (he : cuts (coords g) x i=cuts (coords g) x j) :
    copyMap g i x=copyMap g j x := by
  induction j using Fin.induction with
  | zero =>
    have hv : i.val≤0 := hij
    have h : i=0 := Fin.ext (by change i.val=0; omega)
    rw [h]
  | succ j ih =>
    change i.val≤j.val+1 at hij
    change cuts (coords g) x i.val=cuts (coords g) x (j.val+1) at he
    by_cases hi : i≤j.castSucc
    · have hm := cuts_mono (coords g) x (show i.val≤j.val from hi)
      have hs : cuts (coords g) x (j.val+1) = cuts (coords g) x j.val +
          (if (g j).coordinate.val≤x.val then 1 else 0) := by simp [cuts]
      have hc : x<(g j).coordinate := by
        change x.val<(g j).coordinate.val
        by_contra hn
        have hv : (g j).coordinate.val≤x.val := Nat.le_of_not_gt hn
        rw [if_pos hv] at hs
        omega
      have he' : cuts (coords g) x i=cuts (coords g) x j.castSucc := by
        have hv : ¬(g j).coordinate.val≤x.val := Nat.not_le_of_gt hc
        rw [hs, if_neg hv] at he
        exact (by simpa only [Nat.add_zero] using he)
      exact (ih hi he').trans (Quot.sound ⟨j,x,hc,rfl,rfl⟩)
    · have hv : ¬i.val≤j.val := hi
      have h : i=j.succ := Fin.ext (by change i.val=j.val+1; omega)
      rw [h]

theorem project_injective (g : Fin b → DifferenceGuess A n) :
    Function.Injective (project g) := by
  rintro q r he
  obtain ⟨⟨i,x⟩,rfl⟩ := Quot.mk_surjective q
  obtain ⟨⟨j,y⟩,rfl⟩ := Quot.mk_surjective r
  have hh := congrArg Fin.val he
  change base (coords g) b x + cuts (coords g) x i =
    base (coords g) b y + cuts (coords g) y j at hh
  have hl (u : Fin n) (k : Fin (b+1)) :
      base (coords g) b u + cuts (coords g) u k < base (coords g) b (u.val+1) := by
    have ht := cuts_mono (coords g) u (show k.val≤b by omega)
    simp [base]; omega
  have hx : x=y := by
    rcases lt_trichotomy x y with h|h|h
    · have ht := (base_strict (coords g) b).monotone (show x.val+1≤y.val by omega)
      have hk := hl x i
      omega
    · exact h
    · have ht := (base_strict (coords g) b).monotone (show y.val+1≤x.val by omega)
      have hk := hl y j
      omega
  subst y
  have hcuts : cuts (coords g) x i=cuts (coords g) x j := Nat.add_left_cancel hh
  rcases le_total i j with h|h
  · exact segment_connected g x i j h hcuts
  · exact (segment_connected g x j i h hcuts.symm).symm

theorem project_surjective (g : Fin b → DifferenceGuess A n) :
    Function.Surjective (project g) := by
  intro y
  obtain ⟨x,hx,hl,hh⟩ := base_locate (coords g) b n y.isLt
  have hcut : y.val-base (coords g) b x ≤ cuts (coords g) x b := by
    simp [base] at hh; omega
  obtain ⟨i,hi,he⟩ := cuts_fill (coords g) x b hcut
  refine ⟨copyMap g ⟨i,by omega⟩ ⟨x,hx⟩, Fin.ext ?_⟩
  change base (coords g) b x + cuts (coords g) x i = y.val
  omega

/-- The computed labels cover exactly the quotient vertices, including isolated vertices. -/
noncomputable def equivalence (g : Fin b → DifferenceGuess A n) :
    QueryVertices g ≃ Fin (base (coords g) b n) :=
  Equiv.ofBijective (project g) ⟨project_injective g, project_surjective g⟩

end HomDigitLabels

#print axioms HomDigitLabels.base_formula
#print axioms HomDigitLabels.label_respects
#print axioms HomDigitLabels.project_injective
#print axioms HomDigitLabels.project_surjective
