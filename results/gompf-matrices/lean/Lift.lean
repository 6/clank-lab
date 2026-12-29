import Corners
namespace Gompf.Gram
variable {a b c d f a' b' f' : Int} {p u : M} {s : Flag}

theorem dual_standard (l : CS (S a' b' c d 0 f')) (h : CS (S a b c d 0 f))
    (k : 70 ≤ N (S a' b' c d 0 f')) (lo : Gompf.h (S a' b' c d 0 f') ≤ d)
    (hi : d ≤ 2*(c+f)-5) (hn : 30000 < c+f)
    (du : Dual (S a' b' c d 0 f')) : Dual (S a b c d 0 f) := by
  intro w nw
  have n : N (S a b c d 0 f) = c+f := by simp [N,tr,S]; omega
  rw [n,ite_eq_right (by omega)]
  apply Classical.byContradiction; intro stop
  unfold Gompf.h at lo
  have hd : 135 ≤ d := by omega
  obtain ⟨Y,Z,z,e,r⟩ := balanced_small h (by omega) (by omega) hn nw (by omega)
  obtain ⟨m,o,j⟩ := corners h hd z e
  have mt : mag (2*(c+f')-5) = 2*N (S a' b' c d 0 f')-5 := by
    simp [N,tr,S,mag]; omega
  exact transfer hn k mt lo hi m o j r e (s_val l (by omega) Y Z) (du _ z)

theorem lift_pos (a : Has p s) (b : Has u s)
    (k : 70 ≤ N p) (lo : Gompf.h p ≤ s.d)
    (hi : s.d ≤ 2*tr u-5) (hn : 30000 < tr u)
    (du : Dual p) : Dual u := by
  have i := canonicalForm a
  have j := canonicalForm b
  have h : N p = N (canonical s (tr p)) := by unfold N; rw [←simTrace i]
  apply sim_dual (simRev j)
  rw [h] at k
  unfold Gompf.h at lo
  rw [h] at lo
  exact dual_standard (simCS i a.1) (simCS j b.1) k lo (by omega) (by omega) (sim_dual i du)

theorem ray_cap (r : Ray p u s) (lt : N p < N u) : s.d ≤ Gompf.h u := by
  have i := r.1.2.1
  have j := r.1.2.2.1
  have e := r.2.2
  unfold Gompf.h N at *
  by_cases t : tr p < tr u
  · have l := Int.le_of_dvd (show 0 < tr u-tr p by omega) e
    omega
  have l := Int.le_of_dvd (show 0 < -(tr u-tr p) by omega) (Int.dvd_neg.mpr e)
  omega

theorem liftDual (r : Ray p u s) (k : 70 ≤ N p) (lo : Gompf.h p ≤ s.d)
    (lt : N p < N u) (hi : 30000 < N u) (du : Dual p) : Dual u := by
  have cap := ray_cap r lt
  unfold Gompf.h at cap
  by_cases hn : 30000 < tr u
  · unfold N at cap
    exact lift_pos r.1 r.2.1 k lo (by omega) hn du
  obtain ⟨f,l⟩ := partner r.1.1 r.1.2
  have a := r.1.1
  have b := r.2.1.1
  have e : tr (reflect u) = N u := by rw [refl_tr b]; unfold N at *; omega
  have h := lift_pos (s:=f) (p:=reflect p) (u:=reflect u)
    ⟨refl_cs a,l.index a r.1.2⟩ ⟨refl_cs b,l.index b r.2.1.2⟩
    (by rw [refl_N a]; exact k)
    (by unfold Gompf.h; rw [l.eq,refl_N a]; exact lo)
    (by rw [l.eq,e]; exact cap) (by omega) (refl_dual a du)
  intro w nw
  have t := h w nw
  rw [←refl_tp,refl_value (cs_tp b),refl_N b] at t
  exact t

#print axioms liftDual
end Gompf.Gram
