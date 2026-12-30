/- Three fields of Spokes.Inputs derived from the Fox pairing and deletion. -/
import Projection
namespace Spokes
noncomputable section
open FreeGroup (mk)

theorem away_iff (k : ℕ) (v : Word) : Avoid k v ↔ mk v = del k (mk v) := by
  rw [Avoid, free_iff, mk_forget]

theorem bridge {m i j k l r} (hl : Frame m i k l) (hr : Frame m k j r) (_ : i ≠ j)
    (a : Good i k (core m l)) (b : Good k j (core m r))
    (small : Good (down k i) (down k j) (dropVertex k (core m l ++ core m r))) :
    Good i j (core m l ++ core m r) := by
  have hi := hl.2.2.2.2.1
  have hj := Ne.symm hr.2.2.2.2.1
  rw [good_iff, back_append, ← Z_go (frame_ordered hl)]
  rw [good_iff, ← Z_go (frame_ordered hl)] at a
  rw [good_iff] at b
  apply Z_delete a b
  rw [good_iff, drop_append, back_append, ← Z_go (drop_ordered k (frame_ordered hl))] at small
  have big := rename_Z (up_mono k) small
  rw [project_go k _ (inc_X hi), project_back k _ (inc_X hj)] at big
  exact big

theorem liftHigh {m i j s} (_ : Frame m i j s) (_ : core m s = s) (hi : i < m) (hj : j < m)
    (avoid : Avoid m (backward s j)) (small : Good (down m i) (down m j) (dropVertex m s)) :
    Good i j s := by
  rw [good_iff]
  rw [good_iff] at small
  rw [away_iff, mk_backward] at avoid
  have big := rename_Z (up_mono m) small
  rw [inc_X hi.ne, project_back m _ (inc_X hj.ne), ← avoid, del_X, ite_eq_right hi.ne] at big
  exact big

theorem liftLow {m i j s} (fr : Frame m i j s) (plain : core m s = s)
    (hi : 1 < i) (hj : 1 < j) (avoid : Avoid 1 (forward s i))
    (small : Good (down 1 i) (down 1 j) (dropVertex 1 s)) : Good i j s := by
  have ord := frame_ordered fr
  rw [plain] at ord
  rw [good_iff, ← Z_go ord]
  rw [good_iff, ← Z_go (drop_ordered 1 ord)] at small
  rw [away_iff, mk_forward] at avoid
  have big := rename_Z (up_mono 1) small
  rw [project_go 1 _ (inc_X hi.ne'), inc_X hj.ne', ← avoid, del_X, ite_eq_right hj.ne'] at big
  exact big

#print axioms bridge
#print axioms liftHigh
#print axioms liftLow

end
end Spokes
