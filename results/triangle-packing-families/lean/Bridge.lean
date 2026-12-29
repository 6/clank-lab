import Chain

/-! Horizontal transitions in a finite-height strip. Leave a long constant
piece on either side of each cut. This version of the rippled blocks only
needs the two edge inequalities, with no counting at zigzag boundaries. -/
namespace TrianglePacking.Slit
noncomputable section

def zone (lo hi : ℝ → ℝ) (s : Point) :=
  |s.1| ≤ 1 ∧ lo s.1 ≤ s.2 ∧ s.2 ≤ hi s.1

def strip (K : ℤ) (a : Site) := |a.2| ≤ K

structure Span (lo hi : ℝ → ℝ) (s t : Point) (K W : ℤ) (f : Site → Point) : Prop where
  ok : ∀ a, zone lo hi (f a)
  left : ∀ a, strip K a → a.1 ≤ -W → f a = s
  right : ∀ a, strip K a → W ≤ a.1 → f a = t
  apart : ∀ a b, strip K a → strip K b → a ≠ b → sep (pos a + f a) (pos b + f b)

/-- W grows at most linearly in K. The coefficient can depend on the
opening and the number of steps, but is independent of K. -/
def Bridge (lo hi : ℝ → ℝ) (s t : Point) : Prop :=
  ∃ L : ℤ, 1 ≤ L ∧ ∀ K : ℤ, 1 ≤ K → ∃ f, Span lo hi s t K (L*K) f

variable {lo hi : ℝ → ℝ} {s t u w : Point} {K : ℤ}

theorem Bridge.refl (h : zone lo hi s) : Bridge lo hi s s := by
  exact ⟨1,le_rfl,fun _ _ => ⟨fun _ => s, fun _ => h,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ hn =>
      (sep.add _ _ _).mpr (lattice_sep hn)⟩⟩

def move (d : ℤ) (a : Site) : Site := (a.1+d,a.2)

theorem move_sep {a b : Site} {d : ℤ}
    (h : sep (pos (move d a) + s) (pos (move d b) + t)) :
    sep (pos a+s) (pos b+t) := by
  simp only [sep, pos, move, Prod.fst_add, Prod.snd_add, Int.cast_add] at h ⊢
  convert h using 1; ring

private theorem far_cols {a b : Site} (hk : 1 ≤ K) (ha : strip K a) (hb : strip K b)
    (hs : zone lo hi s) (ht : zone lo hi t) (hd : a.1+4*K ≤ b.1) :
    sep (pos a+s) (pos b+t) := by
  have hx : (6 : ℝ) ≤ 2*(b.1 : ℝ)+b.2-(2*(a.1 : ℝ)+a.2) := by
    simp only [strip, abs_le] at ha hb
    exact_mod_cast (show 6 ≤ 2*b.1+b.2-(2*a.1+a.2) by omega)
  apply horizontal
  simp only [pos, Prod.fst_add]
  linarith [(abs_le.mp hs.1).2, (abs_le.mp ht.1).1]

/-- Splice two transitions at column zero. The central common piece
extends at least 4K columns either way, so close pairs see a single span. -/
theorem splice {A B : ℤ} {f g : Site → Point} (hk : 1 ≤ K)
    (hf : Span lo hi s t K A f) (hg : Span lo hi t u K B g)
    (ha : 1 ≤ A) (hb : 1 ≤ B) :
    Span lo hi s u K (2*(A+B)+4*K)
      (fun a => if a.1 ≤ 0 then f (move (A+4*K) a) else g (move (-(B+4*K)) a)) := by
  let l := fun a => f (move (A+4*K) a)
  let r := fun a => g (move (-(B+4*K)) a)
  have ls (a b : Site) (h1 : strip K a) (h2 : strip K b) (hne : a ≠ b) :
      sep (pos a+l a) (pos b+l b) :=
    move_sep (hf.apart _ _ h1 h2 (by simp [move]; exact fun h h' => hne (Prod.ext h h')))
  have rs (a b : Site) (h1 : strip K a) (h2 : strip K b) (hne : a ≠ b) :
      sep (pos a+r a) (pos b+r b) :=
    move_sep (hg.apart _ _ h1 h2 (by simp [move]; exact fun h h' => hne (Prod.ext h h')))
  have cross (a b : Site) (h1 : strip K a) (h2 : strip K b) (h3 : a.1 ≤ 0) (h4 : ¬ b.1 ≤ 0) :
      sep (pos a+l a) (pos b+r b) := by
    by_cases hd : a.1+4*K ≤ b.1
    · exact far_cols hk h1 h2 (hf.ok _) (hg.ok _) hd
    have e : l a = r a := (hf.right (move (A+4*K) a) h1 (by simp only [move]; omega)).trans
      (hg.left (move (-(B+4*K)) a) h1 (by simp only [move]; omega)).symm
    rw [e]
    exact rs _ _ h1 h2 (by rintro rfl; omega)
  constructor
  · intro a
    split
    · exact hf.ok _
    · exact hg.ok _
  · intro a h1 h2
    split
    · exact hf.left _ h1 (by simp only [move]; omega)
    · omega
  · intro a h1 h2
    split
    · omega
    · exact hg.right _ h1 (by simp only [move]; omega)
  · intro a b h1 h2 hne
    split_ifs with ha hb hb
    · exact ls _ _ h1 h2 hne
    · exact cross _ _ h1 h2 ha hb
    · exact (cross _ _ h2 h1 hb ha).symm
    · exact rs _ _ h1 h2 hne

theorem Bridge.trans (h : Bridge lo hi s t) (h' : Bridge lo hi t u) :
    Bridge lo hi s u := by
  obtain ⟨A,ha,hf⟩ := h
  obtain ⟨B,hb,hg⟩ := h'
  refine ⟨2*(A+B)+4, by omega, fun K hk => ?_⟩
  obtain ⟨f,hf⟩ := hf K hk
  obtain ⟨g,hg⟩ := hg K hk
  rw [show (2*(A+B)+4)*K = 2*(A*K+B*K)+4*K by ring]
  exact ⟨_,splice hk hf hg (by nlinarith) (by nlinarith)⟩

/-- A single up or down step chooses the appropriate facing edge. -/
theorem Bridge.step (hs : zone lo hi s) (ht : zone lo hi t)
    (h0 : 0 ≤ s.1-t.1) (h1 : s.1-t.1 < 1/4)
    (hd : unitSep (1-(s.1-t.1)) (t.2-s.2)) : Bridge lo hi s t := by
  let cut := fun a : Site => if s.2 ≤ t.2 then a.1+a.2 else a.1
  have cross (a b : Site) (ha : cut a ≤ 0) (hb : ¬cut b ≤ 0) :
      sep (pos a+s) (pos b+t) := by
    have hc : unitSep (((b.1-a.1 : ℤ) : ℝ) + ((b.2-a.2 : ℤ) : ℝ)/2 - (s.1-t.1))
        (((b.2-a.2 : ℤ) : ℝ)*H+(t.2-s.2)) := by
      unfold cut at ha hb
      split_ifs at ha hb with h
      · exact edge_a h0 h1 (sub_nonneg.mpr h) hd _ _ (by omega)
      · exact edge_b h0 h1 (sub_nonpos.mpr (by linarith)) hd _ _ (by omega)
    push_cast at hc
    simp only [sep, pos, Prod.fst_add, Prod.snd_add]
    convert hc using 1 <;> ring
  refine ⟨2, by decide, fun K hk => ⟨fun a => if cut a ≤ 0 then s else t, ?_, ?_, ?_, ?_⟩⟩
  · intro a
    split <;> assumption
  · intro a ha hj
    rw [strip, abs_le] at ha
    have h : cut a ≤ 0 := by unfold cut; split <;> omega
    simp [h]
  · intro a ha hj
    rw [strip, abs_le] at ha
    have h : ¬ cut a ≤ 0 := by unfold cut; split <;> omega
    simp [h]
  · intro a b _ _ hn
    split_ifs with ha hb hb
    · exact (sep.add _ _ _).mpr (lattice_sep hn)
    · exact cross a b ha hb
    · exact (cross b a hb ha).symm
    · exact (sep.add _ _ _).mpr (lattice_sep hn)

end
end TrianglePacking.Slit
