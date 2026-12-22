import Stage

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

variable (Q : Fin d → Prop)

/-- At the given slice or a one-step shift on a selected axis. -/
def offset (y z : Site d) := z = y ∨ ∃ i, Q i ∧ StepOn y z i

theorem offset.keep {y z : Site d} (o : offset Q y z) {j : Fin d} (hj : ¬Q j) :
    z j = y j := by
  rcases o with rfl|⟨i,hi,st⟩
  · rfl
  · exact st.2 j (fun e => hj (e.symm ▸ hi))

theorem offset.bound {y z : Site d} (o : offset Q y z) (i : Fin d) :
    y i - 1 ≤ z i ∧ z i ≤ y i + 1 := by
  rcases o with rfl|⟨_,_,st⟩
  · omega
  · exact st.bounds i

def fixed (y z : Site d) := ∀ i, Q i → z i = y i

theorem fixed.move {y : Site d} {i : Fin d} (hi : ¬Q i) (s : Bool) :
    fixed Q y (move y i s) :=
  fun j hj => (step _ _ _).2 j (fun e => hi (e ▸ hj))

def castBox (B : Box (Fin d)) (y : Site d) := ∃ z, offset Q y z ∧ Inside B z

theorem castBox.inside {B : Box (Fin d)} {y : Site d} (c : castBox Q B y)
    (i : Fin d) (hi : ¬ Q i) : (B i).Contains (y i) := by
  obtain ⟨z,o,h⟩ := c
  rw [← offset.keep Q o hi]; exact h i

theorem castBox.change {B : Box (Fin d)} {y z : Site d} (c : castBox Q B y)
    (same : fixed Q y z) (inside : ∀ i, ¬ Q i → (B i).Contains (z i)) : castBox Q B z := by
  obtain ⟨w,o,h⟩ := c
  refine ⟨fun i => if Q i then w i else z i,?_,?_⟩
  · rcases o with rfl|⟨i,hi,st⟩
    · left; funext j; split
      · rename_i hj; exact (same j hj).symm
      · rfl
    · right
      refine ⟨i,hi,?_,?_⟩
      · simp only [hi,↓reduceIte,same i hi]; exact st.1
      · intro j hj; dsimp only; split
        · rename_i hq; exact (st.2 j hj).trans (same j hq).symm
        · rfl
  · intro i; dsimp only; split
    · exact h i
    · rename_i hi; exact inside i hi

namespace Family
variable {hit : Int → Prop} (A : Family d hit)
def shade (y : Site d) := ∃ a, castBox Q (A.B a) y

theorem shaded {y : Site d} (h : A.has y) : A.shade Q y := by
  obtain ⟨a,ha⟩ := h; exact ⟨a,y,.inl rfl,ha⟩

theorem shade_near {x : Site d} {a b : A.ι}
    {y z : Site d} (cy : castBox Q (A.B a) y) (cz : castBox Q (A.B b) z)
    (fy : fixed Q x y) (fz : fixed Q x z)
    (ny : ∀ i, x i - 1 ≤ y i ∧ y i ≤ x i + 1)
    (nz : ∀ i, x i - 1 ≤ z i ∧ z i ≤ x i + 1) : a = b := by
  obtain ⟨u,ou,hu⟩ := cy
  obtain ⟨v,ov,hv⟩ := cz
  apply byContradiction; intro ne
  obtain ⟨i,far⟩ := A.sep ne hu hv
  by_cases qi : Q i
  · have := offset.bound Q ou i
    have := offset.bound Q ov i
    have := fy i qi
    have := fz i qi; omega
  · have := offset.keep Q ou qi
    have := offset.keep Q ov qi
    specialize ny i; specialize nz i; omega

def shadeLost (x : Site d) (i : Fin d) :=
  ¬ Q i ∧ ∃ s, A.shade Q (move x i s)

theorem shade_loss {x : Site d} (free : ¬ A.shade Q x) :
    weight (A.shadeLost Q x) ≤ 1 := by
  apply weight_once
  rintro i j ⟨hi,s,a,ca⟩ ⟨hj,t,b,cb⟩
  have eq := A.shade_near Q ca cb (fixed.move Q hi s) (fixed.move Q hj t)
    (step _ _ _).bounds (step _ _ _).bounds
  subst b
  apply byContradiction; intro ne
  apply free
  refine ⟨a,castBox.change Q ca (fun k hk => (fixed.move Q (y := x) hi s k hk).symm) ?_⟩
  intro k hk
  by_cases e : k = i
  · subst k; have := castBox.inside Q cb i hk
    rwa [(step x j t).2 i ne] at this
  · have := castBox.inside Q ca k hk
    rwa [(step x i s).2 k e] at this

end Family
end
end Sandpile.Lattice
