import Shadow

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

namespace Stage
variable (g : Stage d) (x : Site d) (Q : Fin d → Prop)
variable {hit : Int → Prop} (A : Family d hit)

def forward (a : A.ι) (i : Fin d) : Bool :=
  decide ((A.B a i).hi < (g.I x i).hi)

def distance (a : A.ι) (y : Site d) (i : Fin d) :=
  if g.forward x A a i then ((g.I x i).hi - y i).toNat else (y i - (g.I x i).lo).toNat

theorem forward_step (short : (A.D:Int)+1 < g.L) (a : A.ι)
    {y : Site d} (hy : g.par y = x) (ca : castBox Q (A.B a) y)
    (i : Fin d) (hi : ¬Q i) :
    let z := move y i (g.forward x A a i)
    g.par z = x ∧ score (g.distance x A a z) < score (g.distance x A a y) := by
  have cy := (g.child x y).mp hy i
  have bi := castBox.inside Q ca i hi
  have bd := A.bound a i
  have len : (g.I x i).hi - (g.I x i).lo = g.L - 1 := by
    simp only [I,Int.mul_add,Int.mul_one]; omega
  unfold Interval.Contains at cy bi
  dsimp only
  constructor
  · apply (g.child _ _).mpr
    intro k; by_cases e : k = i
    · subst k
      simp only [forward,move,Interval.Contains,↓reduceIte,decide_eq_true_eq]
      split <;> omega
    · rw [(step _ _ _).2 k e]; exact (g.child _ _).mp hy k
  · apply score_step (i := i)
    · simp only [distance,forward,move,↓reduceIte,decide_eq_true_eq]
      split <;> omega
    · intro j hj; simp [distance,(step y i _).2 j hj]

/-- One phase of projection clearing. K denotes the other forbidden set.
All children on this slice outside the projection and K must be ready. -/
theorem phase (short : (A.D:Int)+1 < g.L)
    (K U : Site d → Prop) (bad : Site d → Fin d → Prop)
    (loss : ∀ y, ¬K y → weight (bad y) ≤ 1)
    (imp : ∀ y i s, ¬Q i → K (move y i s) → bad y i)
    (z : Site d)
    (base : ∀ y, g.par y = x → fixed Q z y → ¬K y → ¬A.shade Q y → U y)
    (add : ∀ y, g.par y = x → fixed Q z y → ¬K y → ¬A.has y →
      (∀ i, ¬Q i → ¬bad y i → served U y i) → weight (bad y) ≤ 1 → U y) :
    ∀ y, g.par y = x → fixed Q z y → ¬K y → ¬A.has y → U y := by
  intro y hy fy ky ay
  by_cases sh : A.shade Q y
  · obtain ⟨a,ca⟩ := sh
    suffices ∀ n w, score (g.distance x A a w) = n → g.par w = x → fixed Q z w →
        ¬K w → ¬A.has w → castBox Q (A.B a) w → U w from
      this _ y rfl hy fy ky ay ca
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w eq hw fw kw aw cw
      apply add w hw fw kw aw _ (loss w kw)
      intro i hi good
      let s := g.forward x A a i
      let v := move w i s
      obtain ⟨hv,lt⟩ := g.forward_step x Q A short a hw cw i hi
      have fix : fixed Q w v := fixed.move Q hi s
      have fv : fixed Q z v := fun j hj => (fix j hj).trans (fw j hj)
      have kv : ¬K v := fun h => good (imp w i s hi h)
      apply serves (s := s)
      by_cases shv : A.shade Q v
      · obtain ⟨b,cb⟩ := shv
        have e := A.shade_near Q cw cb (x := w) (fun _ _ => rfl) fix
          (by intro j; omega) (step w i s).bounds
        subst b
        have av : ¬A.has v := by
          rintro ⟨b,hb⟩
          have e := A.shade_near Q cw (a := a) (b := b) (z := v) ⟨v,.inl rfl,hb⟩
            (x := w) (fun _ _ => rfl) fix (by intro j; omega) (step w i s).bounds
          subst b
          apply aw
          refine ⟨a,?_⟩
          intro j
          by_cases hj : Q j
          · rw [← fix j hj]; exact hb j
          · exact castBox.inside Q cw j hj
        rw [eq] at lt
        exact ih _ lt v rfl hv fv kv av cb
      · exact base v hv fv kv shv
  · exact base y hy fy ky sh

def clear (y : Site d) := ¬g.B.shade Q y ∧ ¬g.S.shade Q y

theorem clear_free {y : Site d} (hy : g.clear Q y) : ¬g.blocked y :=
  fun h => h.elim (fun hs => hy.2 (g.S.shaded Q hs)) (fun hb => hy.1 (g.B.shaded Q hb))

theorem fill (s : (g.S.D:Int)+1 < g.L) (b : (g.B.D:Int)+1 < g.L)
    (U : Site d → Prop) (z : Site d)
    (base : ∀ y, g.par y = x → fixed Q z y → g.clear Q y → U y)
    (add : ∀ y, g.par y = x → fixed Q z y → ¬g.blocked y → ∀ bad : Fin d → Prop,
      (∀ i, ¬Q i → ¬bad i → served U y i) → weight bad ≤ 1 → U y) :
    ∀ y, g.par y = x → fixed Q z y → ¬g.blocked y → U y := by
  have start := g.phase x Q g.S s (g.B.shade Q) U (g.B.shadeLost Q)
    (fun _ h => g.B.shade_loss Q h) (fun _ _ t hi h => ⟨hi,t,h⟩) z
    (fun y hy fy ky ay => base y hy fy ⟨ky,ay⟩)
    (fun y hy fy ky ay => add y hy fy
      (fun h => h.elim ay (fun hb => ky (g.B.shaded Q hb))) _)
  have finish := g.phase x Q g.B b g.S.has U (LostOn g.S.B)
    (fun _ h => weight_once (fun _ _ => lost_axis_unique g.S.sep (Int.le_refl _) h))
    (fun y i t _ h => ⟨_,step y i t,h⟩) z
    (fun y hy fy ky ay => start y hy fy ay ky)
    (fun y hy fy ky ay => add y hy fy (fun h => h.elim ky ay) _)
  exact fun y hy fy ey => finish y hy fy (fun h => ey (.inl h)) (fun h => ey (.inr h))

#print axioms fill
end Stage
end
end Sandpile.Lattice
