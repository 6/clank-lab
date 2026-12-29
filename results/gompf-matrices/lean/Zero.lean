import Rows
namespace Gompf.Gram

theorem cross_ortho (u v : V) : dot (cross u v) v = 0 := by
  unfold dot cross; grind only

theorem triple (u v w : V) :
    cross (cross u v) w =
    ⟨v.x*dot u w-u.x*dot v w,v.y*dot u w-u.y*dot v w,v.z*dot u w-u.z*dot v w⟩ := by
  ext <;> simp only [dot,cross] <;> grind only

theorem reverse_cross (p : M) (v : V) :
    let W := cross v (mv p v)
    cross W (mv (tp p) W) = sc (-dot W (mv p (mv p v))) v := by
  dsimp only
  rw [triple,dotSymm v,dotSymm (mv p v),dotFlip,dotFlip,cross_ortho]
  ext <;> simp only [sc] <;> grind only

theorem reverse_value (p : M) (v : V) :
    value (tp p) (cross v (mv p v)) = value p v * value p v := by
  unfold value
  rw [reverse_cross,dotScale,dotSymm v,dotFlip,dotFlip]
  rw [mag_mul,show ∀ a, mag (-a) = mag a by intro a; unfold mag; omega]

variable {p : M} {L : V} {f : Flag}

theorem prepare (h : Has p f) :
    ∃ u L, L = cross u (mv p u) ∧ primitive u ∧ primitive L ∧ value p u = f.d ∧
      Eig p L f.d f.r ∧ value (tp p) L = f.d*f.d := by
  obtain ⟨_,_,_,u,L,pu,pl,eq,vl,eg⟩ := h
  simp only [Int.one_mul] at eq vl
  have e : cross u (mv p u) = L := eq
  exact ⟨u,L,e.symm,pu,pl,vl,eg,by rw [←e,reverse_value,vl]⟩

theorem minors {y P Q R : Int} (h : Residues f y P Q R) :
    f.d ∣ I y Q R ∧ f.d ∣ J y P R ∧ f.d ∣ K y P Q := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
  exact ⟨⟨Q*c+R*b,by unfold I; grind only⟩,⟨a*R-y*c,by unfold J; grind only⟩,
    ⟨a*Q+y*b,by unfold K; grind only⟩⟩

theorem signed_of_mag {a d : Int} (e : mag a = d) :
    a = d ∨ a = -d := by unfold mag at e; omega

theorem divided_of_product {n d e y P Q R i j k : Int}
    (hn : 30000 ≤ n) (hd : 0 < d)
    (hs : P+Q+R = (n-1)*y)
    (hi : i*d = I y Q R) (hj : j*d = J y P R) (hk : k*d = K y P Q)
    (e₀ : mag (det (gram n y P Q R)) = (n-1)*(n-1)*(d*d)*e) :
    ∃ s, mag s = e ∧ Divided n d s y P Q R i j k := by
  have m := determinant hs
  rw [←hi,←hj,←hk] at m
  have nn := Int.mul_pos (show 0 < n-1 by omega) (show 0 < n-1 by omega)
  have nn' := Int.mul_pos nn (Int.mul_pos hd hd)
  have ep : 0 ≤ e := by
    apply Int.le_of_mul_le_mul_left _ nn'
    rw [Int.mul_zero,←e₀]
    exact mag_ge _
  rcases signed_of_mag e₀ with eq|eq
  · refine ⟨e,mag_pos ep,hd,hs,hi,hj,hk,?_⟩
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt nn')
    rw [eq] at m; grind only
  · refine ⟨-e,by unfold mag; omega,hd,hs,hi,hj,hk,?_⟩
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt nn')
    rw [eq] at m; grind only

def Degenerate (p : M) (L w : V) :=
  let y := dot L w
  let P := dot L (mv p w)
  let Q := dot L (mv (q p) w)
  let R := dot L (mv (r p) w)
  y = 0 ∨ I y Q R = 0 ∨ J y P R = 0 ∨ K y P Q = 0

theorem balanced_zero (h : CS p) (hn : 30000 ≤ tr p)
    (hd : 0 < f.d) (cap : f.d ≤ 2*tr p) (eg : Eig p L f.d f.r)
    (vl : value (tp p) L = f.d*f.d) (no : ¬Mark f) (fl : Floor p 1200000)
    (w : V) (small : 100*value p w ≤ 218*tr p) (b : Balanced p L w) :
    Degenerate p L w := by
  have res : Residues f (dot L w) (dot L (mv p w)) (dot L (mv (q p) w))
      (dot L (mv (r p) w)) := ⟨eg w,eig_q h eg w,eig_r h eg w⟩
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := minors res
  rw [Int.mul_comm f.d] at hi hj hk
  obtain ⟨l,sel,hi₀,step⟩ := choose_minor L w h hn hd cap small vl rfl b hi hj hk
  have v := gram_value L w h hn
  rw [vl] at v
  obtain ⟨s,sm,D⟩ := divided_of_product hn hd (sum L w p) hi.symm hj.symm hk.symm v
  apply Classical.byContradiction
  intro bad
  unfold Degenerate at bad
  dsimp only at bad
  have hy : dot L w ≠ 0 := fun e => bad (.inl e)
  apply no_choice D hn cap (sm ▸ small) res no _ (norms h eg hd vl fl w hy) sel hi₀ step
  refine ⟨hy,?_,?_,?_⟩
  · intro z; apply bad; exact .inr (.inl (by rw [hi,z,Int.zero_mul]))
  · intro z; apply bad; exact .inr (.inr (.inl (by rw [hj,z,Int.zero_mul])))
  · intro z; apply bad; exact .inr (.inr (.inr (by rw [hk,z,Int.zero_mul])))

theorem high_zero (h : Has p f) (hn : 30000 < tr p) (cap : f.d ≤ Gompf.h p)
    (no : ¬Mark f) (dual : Dual p)
    (w : V) (small : 100*value p w ≤ 218*tr p) :
    ∃ u a, primitive u ∧ primitive (cross u (mv p u)) ∧ value p u = f.d ∧
      Eig p (cross u (mv p u)) f.d f.r ∧ Commutes p a ∧
      Degenerate p (cross u (mv p u)) (mv a w) := by
  obtain ⟨u,L,rfl,pu,pl,vu,eg,vl⟩ := prepare h
  have ht : N p = tr p := by unfold N; omega
  unfold Gompf.h at cap
  have hd := h.2.1
  have hd' := h.2.2.1
  have fl : Floor p 1200000 := by
    intro v hv
    have e := dual v hv
    rw [ht,ite_eq_right (by omega)] at e
    omega
  obtain ⟨a,ha,b⟩ := exists_balanced (cross u (mv p u)) w h.1 (by omega)
  exact ⟨u,a,pu,pl,vu,eg,ha,balanced_zero h.1 (by omega) (by omega) (by omega) eg vl
    no fl _ (by rw [valMul ha.1 ha.2]; exact small) b⟩

#print axioms high_zero

end Gompf.Gram
