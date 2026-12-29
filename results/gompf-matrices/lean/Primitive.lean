import Lift
namespace Gompf.Gram
variable {p : M} {u v L : V} {g d : Int}

theorem primitive_part (n : v ≠ ⟨0,0,0⟩) :
    ∃ g F, 0 < g ∧ primitive F ∧ v = sc g F := by
  have h : 0 < dot v v := by
    have a (x : Int) : 0 ≤ x*x ∧ (x*x = 0 → x = 0) :=
      ⟨sq_nn x,fun h => by rcases Int.mul_eq_zero.mp h with h|h <;> exact h⟩
    have x := a v.x
    have y := a v.y
    have z := a v.z
    apply Classical.byContradiction; intro ne
    unfold dot at ne
    exact n (by ext <;> dsimp <;> omega)
  obtain ⟨w,b,m⟩ := minimum (fun t => 0 < dot v t) (fun t => mag (dot v t))
    (fun _ => mag_ge _) v h
  have div (a : V) : dot v w ∣ dot v a := by
    let t := dx a (sc (dot v a / dot v w) w)
    have e : dot v t = dot v a % dot v w := by
      rw [Int.emod_def,show dot v t = dot v a - dot v (sc (dot v a / dot v w) w) by
        simp only [t,dx,dot]; grind only,dot_sc,Int.mul_comm _ (dot v w)]
    have e₁ := Int.emod_nonneg (dot v a) (Int.ne_of_gt b)
    have e₂ := Int.emod_lt_of_pos (dot v a) b
    apply Int.dvd_of_emod_eq_zero
    by_cases k : 0 < dot v t
    · have s := m t k
      rw [mag_pos (Int.le_of_lt b),mag_pos (Int.le_of_lt k)] at s
      omega
    omega
  have i := div e₁
  have j := div e₂
  have k := div e₃
  simp [e₁,e₂,e₃,dot] at i j k
  obtain ⟨x,hx⟩ := i
  obtain ⟨y,hy⟩ := j
  obtain ⟨z,hz⟩ := k
  have e : v = sc (dot v w) ⟨x,y,z⟩ := V.ext hx hy hz
  refine ⟨_,_,b,⟨w,?_⟩,e⟩
  have r := congrArg (fun a => dot a w) e
  change dot v w = dot (sc _ _) w at r
  rw [dotScale] at r
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt b) (by rw [←r,Int.mul_one])

theorem cross_scale (a b : V) (n : Int) :
    cross (sc n a) (sc n b) = sc (n*n) (cross a b) := by
  ext <;> simp only [sc,cross] <;> grind only

theorem prim_dvd (h : primitive v) (e : cross v u = sc g L) :
    ∃ c, ∀ w, g ∣ dot u w - c*dot v w := by
  obtain ⟨z,t⟩ := h
  refine ⟨dot u z,fun w => ⟨dot L (cross z w),?_⟩⟩
  have j := pairing v u z w
  rw [e,dotScale,dotSymm z v,t,dotSymm w u,dotSymm z u,dotSymm w v] at j
  grind only

theorem no_even (h : CS p) (pv : primitive v)
    (e : cross v (mv p v) = sc g L) (even : 2 ∣ g) : False := by
  obtain ⟨c,k⟩ := prim_dvd pv e
  by_cases t : 2 ∣ c
  · obtain ⟨w,q⟩ := primitiveMul (.inl h.1) pv
    have r := Int.dvd_trans even (k w)
    have b : 2 ∣ c * dot v w := Int.dvd_mul_of_dvd_left t
    omega
  · obtain ⟨w,q⟩ := primitiveMul (.inl h.2) pv
    have r := Int.dvd_trans even (k w)
    have b : 2 ∣ (c-1) * dot v w := Int.dvd_mul_of_dvd_left (by omega)
    rw [Int.sub_mul,Int.one_mul] at b
    have j : dot (mv (minusId p) v) w = dot (mv p v) w - dot v w := by
      rw [minus_x]; simp only [dx,dot]; grind only
    omega

def normal (p : M) (v : V) := cross v (mv p v)
def vol (p : M) (v : V) := dot (normal p v) (mv p (mv p v))

theorem normal_scale (p : M) (v : V) (g : Int) :
    normal p (sc g v) = sc (g*g) (normal p v) := by
  rw [normal,sc_mv,cross_scale]; rfl

theorem small_primitive (n : v ≠ ⟨0,0,0⟩)
    (low : 1 ≤ mag (dot L v * dot (normal p v) u))
    (hi : mag (dot L v * dot (normal p v) u) ≤ 4) : primitive v := by
  obtain ⟨a,w,h,t,rfl⟩ := primitive_part n
  rw [dot_sc,normal_scale,dotScale,show a*dot L w*(a*a*dot (normal p w) u) =
      (a*a*a)*(dot L w*dot (normal p w) u) by grind only,mag_mul,
      mag_convert _ _ (Int.le_of_lt (Int.mul_pos h h)),
      mag_pos (Int.le_of_lt h)] at low hi
  by_cases e : a = 1
  · subst a; simpa [sc] using t
  have j := triple_le (by decide) (by decide) (by decide) (show 2 ≤ a by omega)
    (show 2 ≤ a by omega) (show 2 ≤ a by omega)
  generalize mag (dot L w*dot (normal p w) u) = k at low hi
  have t₀ : 1 ≤ k := by
    by_cases t₁ : k ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left t₁ (show 0 ≤ a*a*a by omega)
      grind only
    omega
  have := Int.mul_le_mul_of_nonneg_left t₀ (show 0 ≤ a*a*a by omega)
  grind only

theorem volume_factor (pv : primitive v) (hg : 0 < g) (e : normal p v = sc g L) :
    ∃ j, vol p v = g*g*j ∧ normal (tp p) L = sc (-j) v ∧ vol (tp p) L = -(g*j*j) := by
  have a : sc (g*g) (normal (tp p) L) = sc (-(vol p v)) v := by
    rw [←normal_scale,←e]; exact reverse_cross p v
  obtain ⟨w,t⟩ := pv
  let j := -dot (normal (tp p) L) w
  have k := congrArg (fun u => dot u w) a
  simp only [dotScale,t,Int.mul_one] at k
  have i : vol p v = g*g*j := by unfold j; grind only
  have l : normal (tp p) L = sc (-j) v := by
    apply dotExt; intro u
    have x := congrArg (fun z => dot z u) a
    simp only [dotScale,i] at x
    rw [dotScale]
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos hg hg))
    grind only
  refine ⟨j,i,l,?_⟩
  have z : dot L (mv p (mv p v)) = g*j := by
    rw [vol,e,dotScale] at i
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hg)
    grind only
  rw [vol,l,dotScale,dotSymm v,dotFlip,dotFlip,z]
  grind only

theorem make_index (p : M) (pv : primitive v) (pf : primitive L)
    (e : normal p v = sc g L) {j : Int} (nz : j ≠ 0)
    (val : vol p v = g*g*j) (q₁ : normal (tp p) L = sc (-j) v) :
    ∃ s, Index p s g ∧ s.d = mag j ∧ Eig p L s.d s.r := by
  obtain ⟨c,h⟩ := prim_dvd pf q₁
  have z := mag_ne nz
  have lo := Int.emod_nonneg (c-1) (by omega : mag j ≠ 0)
  have hi := Int.emod_lt_of_pos (c-1) (by omega : 0 < mag j)
  have k : Eig p L (mag j) (residue c j).r := by
    intro w
    obtain ⟨a,t⟩ := h w
    rw [dotFlip] at t
    obtain ⟨b,r⟩ := residueEq c j
    obtain ⟨i,l⟩ := magDvd j
    refine ⟨-i*a+b*dot L w,?_⟩
    rw [l] at t
    rw [show (residue c j).r = c-mag j*b by omega]
    grind only
  refine ⟨residue c j,⟨by simp only [residue]; omega,by simp only [residue]; omega,
    v,L,pv,pf,e,?_,k⟩,rfl,k⟩
  change mag (vol p v) = g*g*mag j
  rw [val,mag_convert _ _ (sq_nn _)]

theorem nonzero_normal (d : Dual p) (n : L ≠ ⟨0,0,0⟩) :
    vol (tp p) L ≠ 0 := by
  have t := d L n
  change (if N p ≤ 30000 then 41*(N p+165) < 100*mag (vol (tp p) L)
      else 12000 ≤ mag (vol (tp p) L)) at t
  intro e
  rw [e,show mag 0 = 0 by decide] at t
  unfold N at t
  split at t <;> omega

theorem signed_moments (h : CS p) (hn : 70 ≤ tr p) (L v : V) :
    let y := dot L v
    let P := dot L (mv p v)
    let Q := dot L (mv (q p) v)
    let R := dot L (mv (r p) v)
    I y Q R*J y P R+I y Q R*K y P Q+J y P R*K y P Q =
      y * vol (tp p) L * vol p v := by
  dsimp only
  have e (a : M) (w : V) (s : CS a) :
      det (rows a w) = (tr a-1)*vol a w := by
    rw [second_factor,first_factor w s,det_cycle,vol,normal,dotSymm]
    rfl
  have k := determinant (sum L v p)
  rw [gram_eq L v h,detMul,det_tp,e _ _ h,e _ _ (cs_tp h),tr_tp] at k
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt
    (Int.mul_pos (show 0 < tr p-1 by omega) (show 0 < tr p-1 by omega)))
  grind only
end Gompf.Gram
