import Nest

/-! Translate by a lattice vector along the seam. We bound all four
coordinates and keep a fixed left margin to make the induction uniform. -/
namespace TrianglePacking.Slit
noncomputable section

def Patch.join {f : Site → Point} {m n : ℕ} (p : Patch f m) (q : Patch f n)
    (ha : Disjoint p.A q.A) (hb : ∀ x ∈ p.B, ∀ y ∈ q.B, sep x y) :
    Patch f (n+m) where
  A := p.A ∪ q.A
  B := p.B ∪ q.B
  card := by
    have hd : Disjoint p.B q.B := Finset.disjoint_left.mpr fun x hx hy => (hb x hx x hy).ne rfl
    rw [Finset.card_union_of_disjoint ha,Finset.card_union_of_disjoint hd,p.card,q.card]
    omega
  apart := by
    intro x hx y hy hn
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact p.apart _ hx _ hy hn
    · exact hb _ hx _ hy
    · exact (hb _ hy _ hx).symm
    · exact q.apart _ hx _ hy hn
  clear := by
    intro x hx a ha
    rcases Finset.mem_union.mp hx with h | h
    · exact p.clear _ h _ (fun h' => ha (Finset.mem_union_left _ h'))
    · exact q.clear _ h _ (fun h' => ha (Finset.mem_union_right _ h'))

def central (s t : Point) (a : Site) := pos a + seam true s t a

theorem copies {s t : Point} (p : Patch (central s t) 1)
    {R : ℤ} (hr : 1 ≤ R) (h : p.Box R) (n : ℕ) :
    ∃ q : Patch (central s t) n, q.Box (8*R*n) ∧
      (∀ a ∈ q.A, -R ≤ a.1) ∧ (∀ x ∈ q.B, -(R : ℝ) ≤ x.1) := by
  have hr' : (1 : ℝ) ≤ R := by exact_mod_cast hr
  induction n with
  | zero =>
    refine ⟨⟨∅,∅,rfl,by simp,by simp⟩,?_⟩
    simp [Patch.Box]
  | succ n ih =>
    obtain ⟨q,hq,hqa,hqb⟩ := ih
    let d : Site := (8*R,-(8*R))
    let e := Equiv.addRight d
    let r := fun x => x + pos d
    have he (a : Site) : central s t (e a) = r (central s t a) := by
      have hh : seam true s t (a+d) = seam true s t a := by
        simp [seam,rot,d,add_add_add_comm a.1]
      change pos (a+d) + seam true s t (a+d) = pos a + seam true s t a + pos d
      rw [hh,pos_add,add_right_comm]
    let q' : Patch (central s t) n := q.map e r (fun _ _ h => (sep.add ..).mpr h) he
    have ha (a : Site) (ha : a ∈ q'.A) : 7*R ≤ a.1 := by
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have := hqa _ hb
      simp only [show e b = b + d from rfl,Prod.fst_add,d]
      omega
    have hb (x : Point) (hx : x ∈ q'.B) : 3*(R : ℝ) ≤ x.1 := by
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simp [r,pos,d]
      linarith [hqb _ hy]
    have hd : Disjoint p.A q'.A := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      have := (abs_le.mp (h.1 _ h1).1).2
      have := ha a h2
      omega
    have hs (x : Point) (hx : x ∈ p.B) (y : Point) (hy : y ∈ q'.B) : sep x y := by
      apply horizontal
      linarith [(abs_le.mp (h.2 _ hx).1).2,hb y hy]
    have hk : R ≤ 8*R*(↑(n+1 : ℕ) : ℤ) := by push_cast; nlinarith
    have hk' : (R : ℝ) ≤ ↑(8*R*(↑(n+1 : ℕ) : ℤ)) := by exact_mod_cast hk
    refine ⟨p.join q' hd hs,⟨?_,?_⟩,?_,?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ⟨(h.1 _ ha).1.trans hk,(h.1 _ ha).2.trans hk⟩
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨h1,h2⟩ := hq.1 _ hb
      simp only [show e b = b + d from rfl,d,Prod.fst_add,Prod.snd_add,abs_le] at h1 h2 ⊢
      push_cast
      constructor <;> constructor <;> linarith
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ⟨(h.2 _ hx).1.trans hk',(h.2 _ hx).2.trans hk'⟩
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1,h2⟩ := hq.2 _ hy
      have hH : H ≤ 1 := by nlinarith [height_sq]
      simp only [r,d,pos,Prod.fst_add,Prod.snd_add,abs_le] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      constructor <;> constructor <;> nlinarith [height_lb]
    · intro a h1
      rcases Finset.mem_union.mp h1 with h1 | h1
      · exact (abs_le.mp (h.1 _ h1).1).1
      · have := ha a h1
        omega
    · intro x h1
      rcases Finset.mem_union.mp h1 with h1 | h1
      · exact (abs_le.mp (h.2 _ h1).1).1
      · linarith [hb _ h1]

end
end TrianglePacking.Slit
