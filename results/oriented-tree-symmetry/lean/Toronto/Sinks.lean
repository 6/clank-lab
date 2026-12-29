import Toronto.Base

namespace Toronto.Tree
variable {V : Type} [Finite V] (T : Tree V)

/-- Thin a family of synchronized walks, maintaining the specified projection.
A proper ideal on any other projection would pull back to a smaller family. -/
theorem strong_subfamily {I : Type} [Finite I] {A : Set (I → V)}
    (ha : A.Nonempty)
    (hc : ∀ ⦃x y⦄, x ∈ A → y ∈ A → (fun j => T.f (x j) (y j)) ∈ A)
    (i : I) (hi : T.Strong ((fun x => x i) '' A)) :
    ∃ B ⊆ A, B.Nonempty ∧ ((fun x => x i) '' B = (fun x => x i) '' A) ∧
      ∀ j, T.Strong ((fun x => x j) '' B) := by
  let W (B : Set (I → V)) := B ⊆ A ∧ B.Nonempty ∧
    ((fun x => x i) '' B = (fun x => x i) '' A) ∧
    ∀ ⦃x y⦄, x ∈ B → y ∈ B → (fun j => T.f (x j) (y j)) ∈ B
  obtain ⟨B, ⟨hb, hn, he, hc'⟩, hmin⟩ := exists_minimal_of_wellFoundedLT W
    ⟨A, Set.Subset.rfl, ha, rfl, hc⟩
  refine ⟨B, hb, hn, he, fun j => ⟨?_, ?_⟩⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_, hc' hx hy, rfl⟩
  intro S hs hsub hmov
  let D := {x ∈ B | x j ∈ S}
  have hd : D ⊆ B := fun _ hx => hx.1
  have hdn : D.Nonempty := by
    obtain ⟨v,hv⟩ := hs
    obtain ⟨x,hx,rfl⟩ := hsub hv
    exact ⟨x,hx,hv⟩
  have hdm : ∀ ⦃x y⦄, x ∈ D → y ∈ B → (fun j => T.f (x j) (y j)) ∈ D :=
    fun _ _ hx hy => ⟨hc' hx.1 hy, hmov hx.2 ⟨_,hy,rfl⟩⟩
  have hdi : (fun x => x i) '' D = (fun x => x i) '' A := by
    have incl := Set.image_mono (f := fun x : I → V => x i) (hd.trans hb)
    apply Set.Subset.antisymm incl
    apply hi.2 _ (hdn.image _) incl
    rintro _ v ⟨x,hx,rfl⟩ hv
    rw [← he] at hv
    obtain ⟨y,hy,rfl⟩ := hv
    exact ⟨_, hdm hx hy, rfl⟩
  have : B ⊆ D := @hmin D ⟨hd.trans hb, hdn, hdi, fun _ _ hx hy => hdm hx (hd hy)⟩ hd
  rintro _ ⟨x,hx,rfl⟩
  exact (this hx).2

end Toronto.Tree
