import Patch

/-! Rotation by ω or ω² identifies the central seam with a horizontal slit. -/
namespace TrianglePacking.Slit
noncomputable section

def cosTurn (b : Bool) : ℝ := if b then 1/2 else -1/2

def turn (b : Bool) (p : Point) : Point :=
  (cosTurn b*p.1-H*p.2,H*p.1+cosTurn b*p.2)

def back (b : Bool) (p : Point) : Point :=
  (cosTurn b*p.1+H*p.2,-H*p.1+cosTurn b*p.2)

def rot (b : Bool) : Site ≃ Site where
  toFun a := if b then (-a.2,a.1+a.2) else (-a.1-a.2,a.1)
  invFun a := if b then (a.1+a.2,-a.1) else (a.2,-a.1-a.2)
  left_inv a := by cases b <;> ext <;> simp
  right_inv a := by cases b <;> ext <;> simp; omega

theorem back_turn (b : Bool) (p : Point) : back b (turn b p) = p := by
  cases b <;> ext <;> simp [turn,back,cosTurn]
  all_goals first | linear_combination p.1*height_sq | linear_combination p.2*height_sq

theorem turn_pos (b : Bool) (a : Site) : turn b (pos a) = pos (rot b a) := by
  cases b <;> ext <;> simp [turn,cosTurn,pos,rot]
  all_goals first | ring1 | linear_combination -(a.2 : ℝ)*height_sq

theorem back_sep (b : Bool) (p q : Point) (h : sep p q) : sep (back b p) (back b q) := by
  unfold sep unitSep at h ⊢
  cases b <;> simp only [back,cosTurn,Bool.false_eq_true,↓reduceIte]
  all_goals linear_combination h - ((q.1-p.1)^2+(q.2-p.2)^2)*height_sq

def seam (b : Bool) (s t : Point) (a : Site) := if (rot b a).2 ≤ 0 then s else t

theorem seam_eq (b : Bool) (s t : Point) (a : Site) :
    let D := turn b (t-s)
    pos a + seam b s t a = back b (base D.1 D.2 (rot b a)) + s := by
  dsimp only
  unfold seam base
  rw [← turn_pos]
  split
  · rw [back_turn]
  have ha (x y : Point) : back b (x+y) = back b x + back b y := by
    ext <;> simp [back] <;> ring
  rw [Prod.mk.eta,ha,back_turn,back_turn]
  abel

variable {lo hi : ℝ → ℝ} {s t : Point} {b : Bool}

theorem seam_span (hs : zone lo hi s) (ht : zone lo hi t)
    (hd : v (turn b (t-s)).1 ≤ (turn b (t-s)).2) (K : ℤ) (hk : 1 ≤ K) :
    Span lo hi s t K (2*K) (seam b s t) := by
  constructor
  · intro a
    unfold seam
    split <;> assumption
  · intro a ha h
    rw [strip,abs_le] at ha
    have hh : (rot b a).2 ≤ 0 := by cases b <;> simp [rot] <;> omega
    simp [seam,hh]
  · intro a ha h
    rw [strip,abs_le] at ha
    have hh : ¬(rot b a).2 ≤ 0 := by cases b <;> simp [rot] <;> omega
    simp [seam,hh]
  · intro a a' _ _ hn
    rw [seam_eq,seam_eq]
    exact (sep.add ..).mpr (back_sep _ _ _ (base_sep hd ((rot b).injective.ne hn)))

theorem seam_patch (h : Solvable (turn b (t-s)).1 (turn b (t-s)).2) :
    Nonempty (Patch (fun a => pos a + seam b s t a) 1) := by
  obtain ⟨p⟩ := h.patch
  refine ⟨p.map (rot b).symm (fun a => back b a + s)
    (fun _ _ h => (sep.add ..).mpr (back_sep _ _ _ h)) ?_⟩
  intro a
  rw [seam_eq,Equiv.apply_symm_apply]

end
end TrianglePacking.Slit
