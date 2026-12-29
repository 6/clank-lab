import Painted
import Relay

namespace TwoAnchors
open Letter
variable {V : Type} {R : Ranks V} {n : ℕ} {o b i j k l : V}

/-- Three distinct neighbors in positive cyclic order. -/
structure Tri (R : Ranks V) (o i j k : V) : Prop where
  oi : o ≠ i
  oj : o ≠ j
  ok : o ≠ k
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  dir : R.cmp o i j k = true

def Quad (R : Ranks V) (o i j k l : V) :=
  Tri R o i j k ∧ Tri R o i j l ∧ Tri R o i k l ∧ Tri R o j k l

theorem Tri.spin (h : Tri R o i j k) : Tri R o j k i := by
  refine ⟨h.oj, h.ok, h.oi, h.jk, h.ij.symm, h.ik.symm, ?_⟩
  rw [R.reverse o j h.ik, R.turn o h.ij.symm h.jk h.ik, h.dir]
  rfl

theorem Quad.spin (h : Quad R o i j k l) : Quad R o j k l i :=
  ⟨h.2.2.2,h.1.spin,h.2.1.spin,h.2.2.1.spin⟩

theorem first (num : Numbered R n) (ho : o ≠ b) (hi : o ≠ i) (hj : o ≠ j)
    (bi : b ≠ i) (ij : R.pos n o b i < R.pos n o b j) : Tri R o b i j := by
  have lt : R.pos n o b b < R.pos n o b i := by
    have hb := num o b
    have ne := (R.inj o).ne bi
    unfold Ranks.pos
    split <;> split <;> omega
  exact ⟨ho,hi,hj,bi,ne_of_apply_ne _ (lt.trans ij).ne,ne_of_apply_ne _ ij.ne,
    (Ranks.cut num o b i j).mpr ij⟩

theorem nextCut (R : Ranks V) (o b i j k : V) (hj : i ≠ j) (hk : i ≠ k)
    (h : R.cmp o b i j = R.cmp o b i k) :
    R.cmp o i j k = R.cmp o b j k := by
  have he : R.flip o b i j = R.flip o b i k := by
    have eq (x : V) (hne : i ≠ x) :
        R.cmp o b i x = (!(R.earlier o i b) ^^ R.flip o b i x) := by
      have hh : R.earlier o i x = !(R.earlier o x i) := by
        have nn := (R.inj o).ne hne
        unfold Ranks.earlier
        rcases lt_or_gt_of_ne nn with l | l <;> simp [l,l.not_gt]
      unfold Ranks.cmp Ranks.flip
      rw [hh]
      generalize R.earlier o i b = a, R.earlier o x b = d, R.earlier o x i = e
      cases a <;> cases d <;> cases e <;> rfl
    rw [eq j hj,eq k hk] at h
    simpa using h
  have hc := R.change_cut o b i j k
  rw [he, Bool.xor_self] at hc
  symm
  simpa using hc

theorem segment (num : Numbered R n) (hi : o ≠ i) (hj : o ≠ j) (hk : o ≠ k)
    (ij : R.pos n o b i < R.pos n o b j)
    (jk : R.pos n o b j < R.pos n o b k) : Tri R o i j k := by
  have d := (Ranks.cut num o b i j).mpr ij
  have e := (Ranks.cut num o b i k).mpr (ij.trans jk)
  refine ⟨hi,hj,hk,ne_of_apply_ne _ ij.ne,ne_of_apply_ne _ (ij.trans jk).ne,
    ne_of_apply_ne _ jk.ne, ?_⟩
  rw [nextCut R o b i j k (ne_of_apply_ne _ ij.ne) (ne_of_apply_ne _ (ij.trans jk).ne) (d.trans e.symm)]
  exact (Ranks.cut num o b j k).mpr jk

theorem segfour (num : Numbered R n) (hi : o ≠ i) (hj : o ≠ j) (hk : o ≠ k) (hl : o ≠ l)
    (ij : R.pos n o b i < R.pos n o b j)
    (jk : R.pos n o b j < R.pos n o b k)
    (kl : R.pos n o b k < R.pos n o b l) : Quad R o i j k l :=
  ⟨segment num hi hj hk ij jk,segment num hi hj hl ij (jk.trans kl),
    segment num hi hk hl (ij.trans jk) kl,segment num hj hk hl jk kl⟩

theorem quadfirst (num : Numbered R n) (ho : o ≠ b) (hi : o ≠ i) (hj : o ≠ j)
    (hk : o ≠ k) (bi : b ≠ i) (bj : b ≠ j)
    (ij : R.pos n o b i < R.pos n o b j)
    (jk : R.pos n o b j < R.pos n o b k) : Quad R o b i j k :=
  ⟨first num ho hi hj bi ij, first num ho hi hk bi (ij.trans jk),
    first num ho hj hk bj jk, segment num hi hj hk ij jk⟩

end TwoAnchors
