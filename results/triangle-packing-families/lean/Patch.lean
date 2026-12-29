import Transitions

/-! Finite replacements for a separated configuration. The exterior is
indexed even if infinite. The two finsets carry all of the change in count. -/
namespace TrianglePacking.Slit
noncomputable section

structure Patch (f : Site → Point) (n : ℕ) where
  A : Finset Site
  B : Finset Point
  card : B.card = A.card+n
  apart : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → sep p q
  clear : ∀ p ∈ B, ∀ a ∉ A, sep p (f a)

variable {f g : Site → Point} {n : ℕ}

theorem Solvable.patch {τ P : ℝ} (h : Solvable τ P) : Nonempty (Patch (base τ P) 1) := by
  obtain ⟨_,_,_,A,B,_,hc,hs,hg,_⟩ := h
  exact ⟨A,B,hc,hs,hg⟩

def Patch.map (p : Patch f n) (e : Site ≃ Site) (r : Point → Point)
    (hr : ∀ a b, sep a b → sep (r a) (r b))
    (he : ∀ a, g (e a) = r (f a)) : Patch g n where
  A := p.A.image e
  B := p.B.image r
  card := by
    rw [Finset.card_image_of_injOn, Finset.card_image_of_injective _ e.injective, p.card]
    intro a ha b hb h
    by_contra hn
    exact (hr _ _ (p.apart a ha b hb hn)).ne h
  apart := by
    intro a ha b hb hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact hr _ _ (p.apart _ hx _ hy (fun h => hn (congrArg r h)))
  clear := by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,rfl⟩ := e.surjective b
    rw [he]
    exact hr _ _ (p.clear _ hx _ (fun hy => hb (Finset.mem_image_of_mem _ hy)))

def Patch.Box (p : Patch f n) (R : ℤ) :=
  (∀ a ∈ p.A, |a.1| ≤ R ∧ |a.2| ≤ R) ∧
  (∀ b ∈ p.B, |b.1| ≤ R ∧ |b.2| ≤ R)

theorem Patch.bounded (p : Patch f n) : ∃ R : ℤ, 1 ≤ R ∧ p.Box R := by
  let s := p.A.image (fun a => max |a.1| |a.2|) ∪
    p.B.image (fun b => ⌈max |b.1| |b.2|⌉)
  obtain ⟨R,hR⟩ := (insert 1 s).finite_toSet.bddAbove
  refine ⟨R,hR (Finset.mem_insert_self ..), ?_, ?_⟩
  · intro a ha
    exact max_le_iff.mp (hR (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun a : Site => max |a.1| |a.2|) ha))))
  · intro b hb
    exact max_le_iff.mp (Int.ceil_le.mp (hR (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun b : Point => ⌈max |b.1| |b.2|⌉) hb)))))

/-- Restrict to D and include unchanged sites of D among the new points.
The new points still clear the entire exterior. -/
def Patch.fill (p : Patch f n) (D : Finset Site) (ha : p.A ⊆ D)
    (hs : ∀ a b, a ≠ b → sep (f a) (f b)) : Patch f n where
  A := D
  B := p.B ∪ (D \ p.A).image f
  card := by
    have hi : Function.Injective f := fun a b h => by
      by_contra hn
      exact (hs a b hn).ne h
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hi,
      Finset.card_sdiff_of_subset ha, p.card]
    · have := Finset.card_le_card ha
      omega
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,haa,rfl⟩ := Finset.mem_image.mp hy
    exact (p.clear _ hx _ (Finset.mem_sdiff.mp haa).2).ne rfl
  apart := by
    intro x hx y hy hn
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact p.apart _ hx _ hy hn
    · obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hy
      exact p.clear _ hx _ (Finset.mem_sdiff.mp h).2
    · obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hx
      exact (p.clear _ hy _ (Finset.mem_sdiff.mp h).2).symm
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      exact hs a b (fun h => hn (congrArg f h))
  clear := by
    intro x hx a h
    rcases Finset.mem_union.mp hx with hx | hx
    · exact p.clear _ hx _ (fun h' => h (ha h'))
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    exact hs _ _ (by rintro rfl; exact h (Finset.mem_sdiff.mp hb).1)

end
end TrianglePacking.Slit
