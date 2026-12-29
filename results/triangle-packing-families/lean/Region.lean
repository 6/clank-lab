import Copies
import Tight

namespace TrianglePacking.Slit
noncomputable section

def inside (S : ℝ) (p : Point) :=
  0 ≤ p.2 ∧ p.2 ≤ √3*p.1 ∧ p.2 ≤ √3*(S-p.1)

def siteAt (J K : ℤ) (a : Σ _ : ℕ, ℕ) : Site := (a.2-J,a.1-K)

def region (m : ℕ) (J K : ℤ) : Finset Site :=
  ((Finset.range m).sigma (fun r => Finset.range (m-r))).image (siteAt J K)

theorem region_card (m : ℕ) (J K : ℤ) : (region m J K).card = T m := by
  have hi : Function.Injective (siteAt J K) := by
    rintro ⟨r,j⟩ ⟨s,i⟩ h
    simp [siteAt] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  rw [region, Finset.card_image_of_injective _ hi, Finset.card_sigma]
  simp only [Finset.card_range, sum_rows]

theorem mem_region {m : ℕ} {J K : ℤ} {a : Site} :
    a ∈ region m J K ↔ 0 ≤ a.1+J ∧ 0 ≤ a.2+K ∧ a.1+J+(a.2+K) ≤ m-1 := by
  constructor
  · intro h
    obtain ⟨⟨r,j⟩,hmem,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hr,hj⟩ := Finset.mem_sigma.mp hmem
    simp only [Finset.mem_range] at hr hj
    simp only [siteAt]
    omega
  · rintro ⟨h1,h2,h3⟩
    refine Finset.mem_image.mpr ⟨⟨(a.2+K).toNat,(a.1+J).toNat⟩,?_,?_⟩
    · simp [Finset.mem_sigma]
      omega
    · ext <;> simp [siteAt] <;> omega

theorem Patch.fits {m n : ℕ} {J K : ℤ} {S : ℝ} {f : Site → Point} (p : Patch f n)
    (ha : p.A ⊆ region m J K)
    (hs : ∀ a b, a ≠ b → sep (f a) (f b))
    (hb : ∀ b ∈ p.B, inside S (b+pos (J,K)))
    (hf : ∀ a ∈ region m J K, inside S (f a+pos (J,K))) :
    Fits (T m+n) S := by
  let q := p.fill _ ha hs
  let r := fun x => x + pos (J,K)
  refine ⟨q.B.image r,?_,?_,?_⟩
  · have hi : Function.Injective r := fun _ _ h => add_right_cancel h
    rw [Finset.card_image_of_injective _ hi,q.card]
    exact congrArg (·+n) (region_card m J K)
  · intro a h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hb x hx
    obtain ⟨a,hmem,rfl⟩ := Finset.mem_image.mp hx
    exact hf _ (Finset.mem_sdiff.mp hmem).1
  · intro a ha b hb hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact (sep.add y x (pos (J,K))).mpr ((q.apart x hx y hy (fun h => hn (congrArg r h))).symm)

end
end TrianglePacking.Slit
