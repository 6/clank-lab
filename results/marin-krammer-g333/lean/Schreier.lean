import BMR
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/- Left multiplication, with representatives on the left. -/
namespace Marin.Paths
open Subgroup
variable {A : Type} [Group A]

private theorem traverse {n : ℕ} (r : Fin (n+1) → A) (h₀ : r 0 = 1)
    (L : Subgroup A) {s : Set A}
    (step : ∀ x ∈ s, ∃ f : Equiv.Perm (Fin (n+1)), ∀ i, (r (f i))⁻¹ * x * r i ∈ L)
    {y} (h : y ∈ closure s) : ∃ i, (r i)⁻¹ * y ∈ L := by
  induction h using closure_induction_left with
  | one => exact ⟨0,by rw [h₀,inv_one,one_mul]; exact L.one_mem⟩
  | mul_left x hx y _ ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨f,hf⟩ := step x hx
    exact ⟨f i,by simpa only [mul_assoc,mul_inv_cancel_left] using L.mul_mem (hf i) hi⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨f,hf⟩ := step x hx
    obtain ⟨j,rfl⟩ := f.surjective i
    exact ⟨j,by simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
      using L.mul_mem (L.inv_mem (hf j)) hi⟩

theorem braidFour {x b : A} (h : x*b*x = b*x*b) :
    x^2*b*x^2*b = b*x^2*b*x^2 := by
  calc
    _ = x * (x*b*x) * x * b := by simp only [pow_two,mul_assoc]
    _ = x * (b*x*b) * x * b := by rw [h]
    _ = (x*b*x) * (b*x*b) := by simp only [mul_assoc]
    _ = (b*x*b) * (x*b*x) := by rw [h]
    _ = b*x*(b*x*b)*x := by simp only [mul_assoc]
    _ = b*x*(x*b*x)*x := by rw [h]
    _ = b*x^2*b*x^2 := by simp only [pow_two,mul_assoc]

theorem threeSheets {a b c : A} (ab : a*b*a*b = b*a*b*a) (ac : a*c = c*a)
    (J L : Subgroup A) (le : L ≤ J) (skip : a ∉ J)
    (k : a^3 ∈ L) (t : a*b*a⁻¹ ∈ L) (u : b ∈ L) (s : c ∈ L)
    {y : A} (hy : y ∈ J) (hy' : y ∈ closure {a,b,c}) : y ∈ L := by
  let r : Fin 3 → A := ![1,a,a^2]
  have step : ∀ x ∈ ({a,b,c} : Set A), ∃ f : Equiv.Perm (Fin 3),
      ∀ i, (r (f i))⁻¹ * x * r i ∈ L := by
    rintro x (hx|hx|hx) <;> subst x
    · refine ⟨Equiv.addRight 1,?_⟩
      intro i
      fin_cases i
      · change a⁻¹*a*1 ∈ L
        rw [inv_mul_cancel,mul_one]; exact L.one_mem
      · change (a^2)⁻¹*a*a ∈ L
        rw [mul_assoc,← pow_two,inv_mul_cancel]; exact L.one_mem
      · change (1:A)⁻¹*a*a^2 ∈ L
        simpa [pow_succ',pow_two] using k
    · refine ⟨Equiv.refl _,?_⟩
      intro i
      fin_cases i
      · simpa [r] using u
      · change a⁻¹*b*a ∈ L
        have eq : b*(a*b*a⁻¹)*b⁻¹ = a⁻¹*b*a := by
          calc
            _ = a⁻¹*(a*b*a*b)*a⁻¹*b⁻¹ := by group
            _ = _ := by rw [ab]; group
        rw [← eq]
        exact L.mul_mem (L.mul_mem u t) (L.inv_mem u)
      · change (a^2)⁻¹*b*a^2 ∈ L
        rw [show (a^2)⁻¹*b*a^2 = (a^3)⁻¹*(a*b*a⁻¹)*a^3 by group]
        exact L.mul_mem (L.mul_mem (L.inv_mem k) t) k
    · refine ⟨Equiv.refl _,?_⟩
      intro i
      have comm : Commute (r i) c := by
        fin_cases i
        · exact Commute.one_left _
        · exact ac
        · exact (show Commute a c from ac).pow_left 2
      change (r i)⁻¹*c*r i ∈ L
      rwa [mul_assoc,← comm.eq,inv_mul_cancel_left]
  obtain ⟨i,hi⟩ := traverse (n := 2) r rfl L step hy'
  have mem : r i ∈ J := by
    have e := J.mul_mem hy (J.inv_mem (le hi))
    simpa [mul_inv_rev] using e
  fin_cases i
  · simpa [r] using hi
  · exact (skip mem).elim
  · change a^2 ∈ J at mem
    exact (skip (by simpa only [pow_succ,inv_mul_cancel_left] using J.mul_mem (J.inv_mem mem) (le k))).elim

private lemma slideSquare {x b : A} (h : x*b*x = b*x*b) :
    x⁻¹*b*b*x = b*x^2*b⁻¹ := by
  have f : x⁻¹*b*x = b*x*b⁻¹ := by
    calc
      _ = x⁻¹*(b*x*b)*b⁻¹ := by group
      _ = _ := by rw [← h]; group
  calc
    _ = (x⁻¹*b*x)*(x⁻¹*b*x) := by group
    _ = _ := by rw [f,pow_two]; group

private lemma across {x b : A} (h : x*b*x = b*x*b) :
    (b*x)⁻¹*x*(b*x) = b := by
  rw [mul_assoc,← mul_assoc x b x,h]; group

theorem fourSheets {x b c : A} (xb : x*b*x = b*x*b) (xc : x*c = c*x)
    (cb : c*b*c = b*c*b) (J : Subgroup A)
    (aJ : x^2 ∈ J) (bJ : b ∈ J) (cJ : c ∈ J)
    (n₁ : x ∉ J) (n₂ : b*x ∉ J) (n₃ : c*(b*x) ∉ J)
    {y : A} (hy : y ∈ J) (gen : y ∈ closure {x,b,c}) : y ∈ closure {x^2,b,c} := by
  let L := closure ({x^2,b,c} : Set A)
  have aL : x^2 ∈ L := subset_closure (by simp)
  have bL : b ∈ L := subset_closure (by simp)
  have cL : c ∈ L := subset_closure (by simp)
  have le : L ≤ J := (closure_le J).mpr (by rintro z (h|h|h) <;> subst z <;> assumption)
  let r : Fin 4 → A := ![1,x,b*x,c*(b*x)]
  have step : ∀ z ∈ ({x,b,c} : Set A), ∃ f : Equiv.Perm (Fin 4),
      ∀ i, (r (f i))⁻¹ * z * r i ∈ L := by
    rintro z (h|h|h) <;> subst z
    · refine ⟨Equiv.swap 0 1,?_⟩
      intro i
      fin_cases i
      · change x⁻¹*x*1 ∈ L
        rw [inv_mul_cancel,mul_one]; exact L.one_mem
      · change (1:A)⁻¹*x*x ∈ L
        simpa [pow_two] using aL
      · change (b*x)⁻¹*x*(b*x) ∈ L
        rwa [across xb]
      · change (c*(b*x))⁻¹*x*(c*(b*x)) ∈ L
        rw [mul_assoc,← mul_assoc x c _,xc,mul_inv_rev,mul_assoc,mul_assoc c x,inv_mul_cancel_left,
          ← mul_assoc,across xb]
        exact bL
    · refine ⟨Equiv.swap 1 2,?_⟩
      intro i
      fin_cases i
      · change (1:A)⁻¹*b*1 ∈ L
        simpa using bL
      · change (b*x)⁻¹*b*x ∈ L
        rw [mul_assoc,inv_mul_cancel]; exact L.one_mem
      · change x⁻¹*b*(b*x) ∈ L
        rw [← mul_assoc,slideSquare xb]
        exact L.mul_mem (L.mul_mem bL aL) (L.inv_mem bL)
      · change (c*(b*x))⁻¹*b*(c*(b*x)) ∈ L
        rw [← mul_assoc c b x,show (c*b*x)⁻¹*b*(c*b*x) = x⁻¹*((c*b)⁻¹*b*(c*b))*x by group,
          across cb.symm, mul_assoc,← xc,inv_mul_cancel_left]
        exact cL
    · refine ⟨Equiv.swap 2 3,?_⟩
      intro i
      fin_cases i
      · change (1:A)⁻¹*c*1 ∈ L
        simpa using cL
      · change x⁻¹*c*x ∈ L
        rwa [mul_assoc,← xc,inv_mul_cancel_left]
      · change (c*(b*x))⁻¹*c*(b*x) ∈ L
        rw [mul_assoc,inv_mul_cancel]; exact L.one_mem
      · change (b*x)⁻¹*c*(c*(b*x)) ∈ L
        have e : x⁻¹*b*b*x ∈ L := by
          rw [slideSquare xb]
          exact L.mul_mem (L.mul_mem bL aL) (L.inv_mem bL)
        rw [show (b*x)⁻¹*c*(c*(b*x)) = x⁻¹*(b⁻¹*c*c*b)*x by group,slideSquare cb.symm,
            show x⁻¹*(c*b^2*c⁻¹)*x = (x⁻¹*c*x)*(x⁻¹*b*b*x)*(x⁻¹*c*x)⁻¹ by rw [pow_two]; group,
            show x⁻¹*c*x = c by rw [mul_assoc,← xc,inv_mul_cancel_left]]
        exact L.mul_mem (L.mul_mem cL e) (L.inv_mem cL)
  obtain ⟨i,hi⟩ := traverse (n := 3) r rfl L step gen
  have mem : r i ∈ J := by
    simpa [mul_inv_rev] using J.mul_mem hy (J.inv_mem (le hi))
  fin_cases i
  · simpa [r] using hi
  · exact (n₁ mem).elim
  · exact (n₂ mem).elim
  · exact (n₃ mem).elim

end Marin.Paths
