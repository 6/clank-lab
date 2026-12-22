import Clean.Defs

namespace Clean
open Module LinearMap
universe u
variable {S : Type*} [Ring S]

lemma notStable {x y : S} (h : x*y = 1) (hn : y*x ≠ 1) : ¬StableOne S := by
  intro sr
  obtain ⟨c,w,hw⟩ := sr y (1-y*x) x 1 (by rw [mul_one,add_sub_cancel])
  let z := y+(1-y*x)*c
  change z*w = 1 at hw
  have xz : x*z = 1 := by
    unfold z
    rw [mul_add,h,← mul_assoc x (1-y*x),mul_sub,mul_one,← mul_assoc,h,one_mul,
        sub_self,zero_mul,add_zero]
  have xw : x = w := by
    calc
      x = x * (z*w) := by rw [hw,mul_one]
      _ = w := by rw [← mul_assoc,xz,one_mul]
  have zx : z*x = 1 := by rw [xw,hw]
  have yz : y = z := by
    calc
      y = z*x*y := by rw [zx,one_mul]
      _ = z := by rw [mul_assoc,h,mul_one]
  exact hn (yz.symm ▸ zx)

variable (K : Type u) [Field K]

def drop : End K (ℕ → K) where
  toFun a n := a (n+1)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def prepend : End K (ℕ → K) where
  toFun a := fun | 0 => 0 | n+1 => a n
  map_add' := by intros; ext n; cases n <;> simp
  map_smul' := by intros; ext n; cases n <;> simp

theorem shiftBad (h : Extension.{u,u} K) : Bad K := by
  obtain ⟨R,r,a,f,hf,sc⟩ := h (End K (ℕ → K))
  have hxy : f (drop K) * f (prepend K) = 1 := by
    rw [← map_mul,show drop K * prepend K = 1 from rfl,map_one]
  have hyx : f (prepend K) * f (drop K) ≠ 1 := by
    rw [← map_mul,← map_one f]
    intro e
    exact zero_ne_one (congrFun (LinearMap.congr_fun (hf e) (fun _ => 1)) 0 : (0 : K) = 1)
  exact ⟨R,r,a,sc,⟨_,_,hxy,hyx⟩,notStable hxy hyx⟩
end Clean
