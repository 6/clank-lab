import TrianglePacking.Main
import RealLayer

/-! Proposition 7, including the gain and the conclusion of Lemma 6
for every checked row. -/
namespace TrianglePacking

def Certified (g : ℕ) (s : Spec) : Prop :=
  Layer unit s.M s.R s.F s.c s.layer.toFinset ∧
  s.layer.toFinset.card = (∑ r ∈ Finset.range s.R, (s.M-r)) + g ∧
  ∀ m : ℕ, s.M ≤ m → L (T m+g) ≤ (m : ℝ)-1+s.E / 10^5

theorem certified_of_row {g a b : ℕ} {s : Spec} (h : rowOk g a b s = true) :
    Certified g s := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,-⟩,-⟩ := h
  obtain ⟨hl,hc⟩ := check_sound h1
  refine ⟨hl,hc.trans h2,fun m hm => ?_⟩
  have e : (s.F : ℝ) / (unit : ℝ) = (s.E : ℝ) / 10^5 := by
    simp only [Spec.F,unit]
    push_cast
    ring
  rw [← e]
  exact stretch_le hl g (hc.trans h2) m hm

theorem certificates : (∀ s ∈ table1, Certified 1 s) ∧ (∀ s ∈ table2, Certified 2 s) := by
  have h1 := (Bool.and_eq_true _ _).mp table1_ok
  have h2 := (Bool.and_eq_true _ _).mp table2_ok
  exact ⟨fun s hs => certified_of_row (List.all_eq_true.mp h1.1 s hs),
    fun s hs => certified_of_row (List.all_eq_true.mp h2.1 s hs)⟩

/-- The parameters printed in Table 1, in units of 10⁻⁵ for the excess.
The two final intervals overlap their predecessors. -/
def entry (s : Spec) := (s.k0,s.k1,s.M,s.R,s.E)

theorem table_parameters :
    table1.map entry = [
      (734,some 736,1468,9,17810), (737,some 739,1474,11,17803),
      (740,some 745,1480,9,17791), (746,some 754,1492,9,17773),
      (755,some 775,1510,11,17734), (776,some 812,1552,11,17667),
      (813,some 889,1626,11,17541), (890,some 1080,1780,11,17296),
      (1081,some 1729,2162,11,16814), (1730,some 11005,3460,11,15866),
      (5450,none,10900,5,15450)] ∧
    table2.map entry = [
      (759,some 762,2278,11,17758), (763,some 769,2290,11,17745),
      (770,some 775,2311,11,17733), (776,some 789,2329,11,17707),
      (790,some 809,2371,11,17671), (810,some 845,2431,11,17611),
      (846,some 910,2539,11,17510), (911,some 1045,2734,11,17336),
      (1046,some 1347,3139,11,17052), (1348,some 2328,4045,11,16576),
      (2329,some 15238,6988,11,15789), (5667,none,17000,8,15450)] :=
  ⟨rfl,rfl⟩

def HasLayer (g : ℕ) (s : Spec) : Prop :=
  ∃ P : Finset RealLayer.XY, RealLayer.IsLayer s.M s.R (s.E / 10^5) P ∧
    P.card = (∑ r ∈ Finset.range s.R, (s.M-r)) + g

theorem Certified.real {g : ℕ} {s : Spec} (h : Certified g s) : HasLayer g s := by
  obtain ⟨P,hP,hc⟩ := RealLayer.of_integer h.1
  have e : (s.F : ℝ) / (unit : ℝ) = (s.E : ℝ) / 10^5 := by
    simp only [Spec.F,unit]
    push_cast
    ring
  rw [e] at hP
  exact ⟨P,hP,hc.trans h.2.1⟩

theorem table_layers : (∀ s ∈ table1, HasLayer 1 s) ∧ (∀ s ∈ table2, HasLayer 2 s) :=
  ⟨fun s hs => (certificates.1 s hs).real,fun s hs => (certificates.2 s hs).real⟩

end TrianglePacking
