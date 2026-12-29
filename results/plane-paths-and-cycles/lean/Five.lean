import Chart

namespace TwoAnchors
open Letter
variable {V : Type} {R : Ranks V} {o i j k l : V} {n : ℕ} {t : Table V}

def fanAt (R : Ranks V) (i o j k l : V) : Comparisons :=
  ⟨R.cmp i o j k,R.cmp i o j l,R.cmp i o k l⟩

theorem fanSign (R : Ranks V) (i o j k l : V) (jk : j ≠ k) (jl : j ≠ l) :
    (fanAt R i o j k l).sign = R.cmp i j k l := by
  have fl (x : V) (ne : j ≠ x) : R.earlier i x j = !(R.earlier i j x) := by
    have nn := (R.inj i).ne ne
    unfold Ranks.earlier
    rcases lt_or_gt_of_ne nn with u | u <;> simp [u,u.not_gt]
  simp only [Comparisons.sign, fanAt, Ranks.cmp, fl k jk, fl l jl,
    Bool.not_xor, Bool.xor_not, Bool.not_not]
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm, Bool.xor_self,
    Bool.false_xor]
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor,
    ← Bool.xor_assoc (R.earlier i k o) (R.earlier i k o), Bool.xor_self, Bool.false_xor]

theorem fanOk (num : Numbered R n) (i o j k l : V) :
    (fanAt R i o j k l).ok := by
  simp only [Comparisons.ok, fanAt, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  cases hj : R.cmp i o j k <;> cases hk : R.cmp i o k l <;> simp
  · rw [Bool.eq_false_iff] at hj hk ⊢
    simp only [ne_eq, Ranks.cut num] at hj hk ⊢
    omega
  · rw [Ranks.cut num] at hj hk ⊢
    omega

def panel (t : Table V) (o i j k l : V) :=
  fans (t o i j k) (t o i j l) (t o i k l) (t o j k l)

theorem Chart.readPanel (g : Chart R t) (h : Quad R o i j k l) :
    panel t o i j k l =
      ⟨fanAt R i o j k l, fanAt R j o i k l, fanAt R k o i j l, fanAt R l o i j k⟩ := by
  obtain ⟨a,b,c⟩ := g.signs h.1
  obtain ⟨d,e,f⟩ := g.signs h.2.1
  obtain ⟨p,q,r⟩ := g.signs h.2.2.1
  obtain ⟨s,u,v⟩ := g.signs h.2.2.2
  simp only [panel,fans,fanAt,a,b,c,d,e,f,p,q,r,s,u,v]

theorem Chart.kind (g : Chart R t) (h : Quad R o i j k l) :
    (panel t o i j k l).kind = t i j k l := by
  have a := h.1
  have b := h.2.1
  have c := h.2.2.1
  have d : Apart i j k l := ⟨a.ij,a.ik,b.ik,a.jk,b.jk,c.jk⟩
  obtain ⟨u,v,_⟩ := g.four d
  rw [g.readPanel h]
  simp only [Fans.kind,fanSign R i o j k l a.jk b.jk, fanSign R j o i k l a.ik b.ik,
    fanSign R k o i j l a.ij b.ik, ← u, ← v]
  cases t i j k l <;> rfl

def Allowed (a b c d : Letter) : Prop :=
  (fans a b c d).ok ∧ (fans (mirror d) (mirror c) (mirror b) (mirror a)).ok ∧
    (a,b,c,d) ≠ (Z,Z,A,A)

def Pass (a b c d : Letter) := (fans a b c d).i.ok → (fans a b c d).j.ok →
      (fans a b c d).k.ok → (fans a b c d).l.ok →
      (a,b,c,d) ≠ (A,A,M,A) → (a,b,c,d) ≠ (Z,M,A,M) →
      (a,b,c,d) ≠ (Z,M,Z,Z) → (a,b,c,d) ≠ (M,Z,M,A) →
      (a,b,c,d) ≠ (Z,Z,A,A) → Allowed a b c d

set_option synthInstance.maxSize 16384 in
instance (a b c d : Letter) : Decidable (Pass a b c d) := by
  unfold Pass Allowed
  infer_instance

set_option maxHeartbeats 3000000 in
theorem filterFans (a b c d : Letter) : Pass a b c d := by
  have h : allLetters fun i => allLetters fun j => allLetters fun k =>
      allLetters fun l => decide (Pass i j k l) := by decide +kernel
  exact of_decide_eq_true (each (each (each (each h a) b) c) d)

theorem Chart.good (g : Chart R t) (num : Numbered R n) (h : Quad R o i j k l) :
    Allowed (t o i j k) (t o i j l) (t o i k l) (t o j k l) := by
  obtain ⟨a,b,c,d,e⟩ := g.five h
  have ha : (panel t o i j k l).i.ok ∧ (panel t o i j k l).j.ok ∧
      (panel t o i j k l).k.ok ∧ (panel t o i j k l).l.ok := by
    rw [g.readPanel h]
    exact ⟨fanOk num _ _ _ _ _,fanOk num _ _ _ _ _,fanOk num _ _ _ _ _,fanOk num _ _ _ _ _⟩
  exact filterFans _ _ _ _ ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 a b c d e

#print axioms Chart.kind
#print axioms Chart.good
end TwoAnchors
