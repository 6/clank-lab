import Primitive
namespace Gompf.Gram

variable {p B : M} {u v L : V} {g d : Int}
def Pick (p B : M) := B = mul (minusId p) p ∨ B = diff p ∨ B = p

theorem Pick.comm (c : Pick p B) (h : CS p) : Commutes p B := by
  rcases c with rfl|rfl|rfl
  · exact compose ⟨.inl h.2,by rw [minusEq (self h).2]⟩ (self h)
  · exact dp h
  · exact self h

def Minor (p : M) (L v : V) (a : Int) :=
  let y := dot L v
  let P := dot L (mv p v)
  let Q := dot L (mv (q p) v)
  let R := dot L (mv (r p) v)
  I y Q R = a ∨ J y P R = a ∨ K y P Q = a

theorem pick (h : CS p) (L v : V) (a : Int) :
    Minor p L v a ↔ ∃ B, Pick p B ∧ dot (normal p v) (mv B (normal (tp p) L)) = a := by
  have e (s w : V) : dot s (mv (mul (minusId p) p) w) =
      dot s (mv p (mv p w)) - dot s (mv p w) := by
    rw [mvMul,minus_x]; simp only [dx,dot]; grind only
  unfold Minor
  dsimp only
  rw [I_push h,J_push h,K_push h]
  constructor
  · rintro (t|t|t)
    · exact ⟨_,.inl rfl,by rw [e]; exact t⟩
    · exact ⟨_,.inr (.inl rfl),by rw [diff_apply]; exact t⟩
    · exact ⟨_,.inr (.inr rfl),t⟩
  · rintro ⟨B,c,t⟩
    rcases c with rfl|rfl|rfl
    · rw [e] at t; exact .inl t
    · rw [diff_apply] at t; exact .inr (.inl t)
    · exact .inr (.inr t)

theorem pick_start (h : CS p) (c : normal (tp p) L = sc d u) (hd : 0 < d)
    {k : Int} (m : Minor p L v (k*d)) :
    ∃ B, Pick p B ∧ dot (normal p v) (mv B u) = k := by
  obtain ⟨B,l,e⟩ := (pick h L v _).mp m
  rw [c,sc_mv,dot_sc,Int.mul_comm k] at e
  exact ⟨B,l,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd) e⟩

theorem pick_back (h : CS p) (c : Pick p B) (u : V) {j : Int}
    (eq : normal (tp p) L = sc (-j) v) :
    Minor p L (mv B u) ((-j*det B)*dot (normal p u) v) := by
  rw [pick h]
  refine ⟨B,c,?_⟩
  rw [eq,sc_mv,dot_sc,normal,normal_pull (c.comm h)]
  unfold normal
  grind only

def Witness (p : M) := ∃ s, (Small p s 1 ∧ Mark s) ∨ (Small p s 3 ∧ ReverseThree p s)

theorem odd_case {a : Int} (hg : 0 < g) (ne : ¬ 2 ∣ g)
    (lo : 1 ≤ g*mag a) (hi : g*mag a ≤ 4) :
    (g = 1 ∧ 1 ≤ mag a ∧ mag a ≤ 4) ∨ (g = 3 ∧ mag a = 1) := by
  have j : 1 ≤ mag a := by
    have := mag_ge a
    by_cases e : mag a = 0
    · rw [e,Int.mul_zero] at lo; omega
    omega
  have e := Int.mul_le_mul_of_nonneg_left j (Int.le_of_lt hg)
  have k : g = 1 ∨ g = 3 := by omega
  rcases k with rfl|rfl <;> omega

theorem finish_back {s : Flag} {j k : Int}
    (h : CS p) (hn : 70 ≤ tr p) (i : Index p s g) (hd : s.d = mag j)
    (sm : 100*(g*g*s.d) ≤ Limit p*N p)
    (ef : Eig p L s.d s.r) (volL : vol (tp p) L = -(g*j*j))
    (m : Minor p L u (k*s.d))
    (c : (g = 1 ∧ 1 ≤ mag (dot L u*k) ∧ mag (dot L u*k) ≤ 4) ∨
       (g = 3 ∧ mag (dot L u*k) = 1)) : Witness p := by
  have data : Data s (dot L u) (dot L (mv p u)) (dot L (mv (q p) u))
      (dot L (mv (r p) u)) k := ⟨ef _,eig_q h ef _,eig_r h ef _,m⟩
  rcases c with ⟨rfl,prod⟩|⟨rfl,prod⟩
  · exact ⟨s,.inl ⟨⟨i,.inl rfl,sm⟩,_,_,_,_,_,data,prod⟩⟩
  · refine ⟨s,.inr ⟨⟨i,.inr rfl,sm⟩,_,_,_,_,_,-vol p u,data,prod,sum L u p,?_⟩⟩
    have e := signed_moments h hn L u
    dsimp only at e
    rw [e,volL,hd,show dot L u*mag j*mag j = dot L u*(mag j*mag j) by grind only,←mag_square]
    grind only

theorem back_coeff (h : CS p) (c : Pick p B) {F : V} {j : Int}
    (eq : normal (tp p) F = sc (-j) v) (pu : normal p u = sc (-1) L) :
    ∃ k, Minor p F (mv B u) (k*mag j) ∧ mag k = mag (dot L v) := by
  have e := pick_back h c u eq
  rw [pu,dotScale] at e
  have cases : j = mag j ∨ j = -mag j := by unfold mag; omega
  rcases cases with a|a <;> rcases (c.comm h).1 with b|b <;>
    rw [b,a] at e
  all_goals
    first
    | exact ⟨dot L v,by grind only,rfl⟩
    | exact ⟨-dot L v,by grind only,by unfold mag; omega⟩

theorem reversal (h : CS p) (hn : 70 ≤ tr p) (du : Dual p)
    (pu : normal p u = sc (-1) L) (c : Pick p B)
    (lo : 1 ≤ mag (dot L v * dot (normal p v) (mv B u)))
    (hi : mag (dot L v * dot (normal p v) (mv B u)) ≤ 4)
    (sm : 100 * value p v ≤ Limit p*N p) : Witness p := by
  have nv : v ≠ ⟨0,0,0⟩ := by rintro rfl; simp [dot,mag] at lo
  have pv := small_primitive nv lo hi
  have n : normal p v ≠ ⟨0,0,0⟩ := by
    intro ne
    rw [ne] at lo
    simp [dot,mag] at lo
  obtain ⟨g,F,hg,pf,e⟩ := primitive_part n
  obtain ⟨j,val,jv,t⟩ := volume_factor pv hg e
  have nz : j ≠ 0 := by
    have nn : F ≠ ⟨0,0,0⟩ := by rintro rfl; simp [sc] at e; contradiction
    have nn' := nonzero_normal du nn
    intro z
    simp only [z,Int.mul_zero,Int.neg_zero] at t
    exact nn' t
  obtain ⟨s,i,hd,ef⟩ := make_index p pv pf e nz val jv
  obtain ⟨k,minor,kval⟩ := back_coeff h c jv pu
  rw [←hd] at minor
  have mag₀ : mag (dot L v * dot (normal p v) (mv B u)) = g*mag (dot F (mv B u)*k) := by
    rw [e,dotScale,mag_mul,mag_convert _ _ (Int.le_of_lt hg),mag_mul,kval]
    grind only
  rw [mag₀] at lo hi
  have cases := odd_case hg (no_even h pv e) lo hi
  have ev : value p v = g*g*s.d := by
    change mag (vol p v) = _
    rw [val,mag_convert _ _ (sq_nn _),hd]
  rw [ev] at sm
  exact finish_back h hn i hd sm ef t minor cases

#print axioms reversal
end Gompf.Gram
