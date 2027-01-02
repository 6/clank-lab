import SourceText
namespace BlackBox
open Separation Function Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

/-- The displayed source inputs are distinct as bit strings. -/
theorem texts_distinct (k : ℕ) : Injective (fun i : Idx k => render (shape i)) := by
  intro i j h
  have e := congrArg (decodeText k) h
  simp only [text_back] at e
  have p := congrArg (fun a : Schema k => (a false 0).2) e
  simp only [shape] at p
  obtain ⟨z,_⟩ := List.append_inj p (by simp)
  exact Fin.ext (digits_inj i.isLt j.isLt
    (List.ofFn_injective (List.map_injective_iff.mpr Sum.inl_injective z)))

/-- Any nonself pointer has a matching inverse. -/
def Reciprocal {α} (t : Table α) :=
  ∀ v, ((t v).1 = v ∨ (t (t v).1).2 = v) ∧ ((t v).2 = v ∨ (t (t v).2).1 = v)

theorem edges {n : ℕ} (x : Ω n) (r : ℕ) : Reciprocal (graph x r) := by
  rintro (_|(a|b))
  · exact ⟨Or.inl rfl, Or.inr rfl⟩
  · obtain ⟨i,rfl⟩ := x.1.surjective a
    change ((graph x r (A _)).1 = _ ∨ _) ∧ _
    constructor
    · exact .inr (fixedA x r _)
    · change (graph x r (A (x.1 i))).2 = A (x.1 i) ∨
        (graph x r (graph x r (A (x.1 i))).2).1 = A (x.1 i)
      by_cases h : r < i.val
      · right
        rw [arow, dite_eq_left h, brow]
        simp [show ¬ i.val-1 < r by omega, show (⟨i.val-1, by omega⟩ : Fin n).succ = i by
          ext; simp; omega]
      · left
        rw [arow, dite_eq_right h]
  · obtain ⟨i,rfl⟩ := x.2.surjective b
    constructor
    · change (graph x r (B (x.2 i))).1 = B (x.2 i) ∨
        (graph x r (graph x r (B (x.2 i))).1).2 = B (x.2 i)
      by_cases h : i.val < r
      · left
        rw [brow,ite_eq_left h]
      · right
        rw [brow,ite_eq_right h,arow]
        simp
        omega
    · exact .inr rfl

/-- The sources meet the convention on missing edges for every book. -/
theorem hard_edges (w : Wld Block) (i : Idx k) :
    Reciprocal (readSource (decodeText k (render (shape i))) (language (book w))) := by
  rw [text_back]
  intro v
  obtain ⟨u,rfl⟩ := (wire k).surjective v
  simp only [read_shape,source,Equiv.apply_eq_iff_eq]
  exact edges _ _ u

end
end BlackBox

namespace Challenge
open Separation

/-- Finite estimate and asymptotic sharpness in one statement. -/
theorem ratio_all :
    (∀ n q : ℕ, 1 ≤ n →
      let R := (1-(((n:ℚ)-1)/(n+1))^(q+1))*n/(2*(q+1))
      1-((q:ℚ)+2)/(n+1) ≤ R ∧ R ≤ 1) ∧
    (∀ q : ℕ → ℕ,
      (∀ δ : ℚ, 0 < δ → ∃ l, ∀ b ≥ l, (q b : ℚ) ≤ δ * size b) →
      ∀ ε : ℚ, 0 < ε → ∃ l, ∀ b ≥ l,
        let n : ℚ := size b
        let R := (1-((n-1)/(n+1))^(q b+1))*n/(2*(q b+1))
        1-ε < R ∧ R ≤ 1) :=
  ⟨ratio, sharp_limit⟩

end Challenge

namespace BlackBox
open Separation Finset
open scoped Classical
noncomputable section

/-- Both conclusions for the very same oracle, directly on the source texts. -/
theorem fixed_all :
    ∃ O : Language, (∀ k (i : Idx k), let w := render (shape i)
      EOL O (decodeText k w) ∧ Three O (decodeText k w) ∧ w.length = inputSize k) ∧
    (∀ A D : ℕ, ∃ r : ℕ, ∀ k ≥ r,
      ∀ (C K : Type) [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
        (p : C → K), (∀ c, 0 ≤ p c) → (∑ c, p c) = 1 →
        ∀ d : C → Trial, (∀ c, (d c).cost ≤ budget A D k) →
        ∃ i : Idx k, chance p (fun c => accepted O k (render (shape i)) (d c)) <
          1 / ((budget A D k : K) + 1)) ∧
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K], ¬ UniformAt O K := by
  obtain ⟨O,ho,h⟩ := fixed
  refine ⟨O,fun k i => ?_,?_,?_⟩
  · simpa only [text_back] using ho k i
  · simpa only [accepted,text_back,winsTM] using h
  rintro K _ _ _ ⟨A,D,B,E,r,g⟩
  obtain ⟨l,hl⟩ := h (max A B) (max D E)
  let k := max l r
  obtain ⟨C,inst,p,d,hp,hm,hd,hg⟩ := g k (le_max_right _ _)
  obtain ⟨i,hi⟩ := hl k (le_max_left _ _) C K p hp hm d
    (fun c => (hd c).trans (mono_budget (le_max_left _ _) (le_max_left _ _)))
  specialize hg i
  simp only [accepted,text_back] at hg
  refine hi.not_ge (le_trans ?_ (hg (ho k i).1 (ho k i).2.1))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,one_mul]
  exact_mod_cast Nat.succ_le_succ (mono_budget (k:=k) (le_max_right A B) (le_max_right D E))

end
end BlackBox
