import Rectangle.Sides

namespace Rectangle
variable {a b : ℝ}

theorem mixAdd (s : Weight) (x y z w : ℝ) :
    mix s x y + mix s z w = mix s (x+z) (y+w) := by unfold mix; ring
theorem mixSub (s : Weight) (x y z w : ℝ) :
    mix s x y - mix s z w = mix s (x-z) (y-w) := by unfold mix; ring
theorem mixMul (s : Weight) (x y t : ℝ) :
    t * mix s x y = mix s (t*x) (t*y) := by unfold mix; ring
theorem mixDiv (s : Weight) (x y t : ℝ) :
    mix s x y / t = mix s (x/t) (y/t) := by unfold mix; ring

/-- Reduce all the affine and disk tests to their two endpoints. -/
macro "endpoints" : tactic =>
  `(tactic| (try simp only [mixAdd, mixSub, mixMul, mixDiv])
            <;> first | exact mix_disk _ (by norm_num) (by norm_num)
                      | exact mix_open _ (by norm_num) (by norm_num)
                      | exact mix_le _ (by norm_num) (by norm_num))

set_option maxHeartbeats 1200000 in
theorem wide₁ : Region 10 1.59 1.73 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=2.8611) (z:=2.6631) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  subst a
  obtain ⟨z⟩ := ordered p
  have hb : 0 ≤ mix s 2.8611 2.6631 := le_trans ((p.hy 0).1.trans (p.hy 0).2) eb.le
  let m := mix s
  refine sides z eb (m 0.6400 0.5520) (m 0.6560 0.5920)
    (m 0.7320 0.8490) (m 0.6988 0.7461) hb ?_ ?_ ?_ ?_ ?_ ?_
  · refine boost (m 0.6090 0.5040) (m 0.3007 0.4604) (m 0.7434 0.8669)
      (m 0.5321 0.5050) (m 0.7329 0.6433) hb ?_ ?_ ?_ ?_ ?_ ?_
    · refine sixWall (m 0.7700 0.8837) ?_ ?_
      · apply simpleCut (m 0.7931 0.8637) (m 0.6380 0.4680) <;> unfold m <;> endpoints
      · unfold m; endpoints
    · unfold m; endpoints
    · apply simpleCut (m 0.7683 0.8338) (m 0.6688 0.4984) <;> unfold m <;> endpoints
    all_goals unfold m; endpoints
  · apply simpleCut (m 0.7547 0.8059) (m 0.6813 0.5283) <;> unfold m <;> endpoints
  · unfold m; endpoints
  · apply block (m 0.9507 0.7798) (m 0.9759 0.9443) (m 0.9759 0.9443) <;>
      unfold m <;> endpoints
  · apply block (m 0.9558 0.8103) (m 0.9679 0.9019) (m 0.9793 0.9573) <;>
      unfold m <;> endpoints
  · apply block (m 0.9605 0.8377) (m 0.9719 0.9200) (m 0.9719 0.9200) <;>
      unfold m <;> endpoints

set_option maxHeartbeats 1000000 in
theorem wide₂ : Region 10 1.73 1.86 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=2.6631) (z:=2.4966) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  subst a
  obtain ⟨z⟩ := ordered p
  have hb : 0 ≤ mix s 2.6631 2.4966 := le_trans ((p.hy 0).1.trans (p.hy 0).2) eb.le
  let m := mix s
  refine sides z eb (m 0.5530 0.6000) (m 0.5940 0.6450)
    (m 0.8490 0.8580) (m 0.7461 0.7812) hb ?_ ?_ ?_ ?_ ?_ ?_
  · refine sixWall (m 0.8837 0.9937) ?_ ?_
    · refine cut (m 0.8331 0.8000) (m 0.4680 0.1120) (m 0.0786 0.4428)
        (m 0.5931 0.8345) ?_ ?_ (.inr ?_) ?_ ?_ ?_ <;> unfold m <;> endpoints
    · unfold m; endpoints
  · apply simpleCut (m 0.8044 0.7641) (m 0.5283 0.5136) <;> unfold m <;> endpoints
  · unfold m; endpoints
  · apply block (m 0.7814 0.7512) (m 0.9446 0.9156) (m 0.9446 0.9156) <;>
      unfold m <;> endpoints
  · apply block (m 0.8124 0.7885) (m 0.9023 0.8779) (m 0.9579 0.9341) <;>
      unfold m <;> endpoints
  · apply block (m 0.8403 0.8216) (m 0.9208 0.9010) (m 0.9208 0.9010) <;>
      unfold m <;> endpoints

set_option maxHeartbeats 1000000 in
theorem wide₃ : Region 10 1.86 2.163 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=2.4966) (z:=2.1616) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  subst a
  obtain ⟨z⟩ := ordered p
  have hb : 0 ≤ mix s 2.4966 2.1616 := le_trans ((p.hy 0).1.trans (p.hy 0).2) eb.le
  let m := mix s
  refine sides z eb (m 0.5540 0.6930) (m 0.6450 0.7520)
    (m 0.9270 0.9070) (m 0.7812 0.8414) hb ?_ ?_ ?_ ?_ ?_ ?_
  · apply fourWall hb; unfold m; endpoints
  · refine cut (m 0.7641 0.6591) (m 0.3750 0.4211) (m 0.2494 0.5372)
      (m 0.7354 0.9291) ?_ ?_ (.inr ?_) ?_ ?_ ?_ <;> unfold m <;> endpoints
  · unfold m; endpoints
  · apply block (m 0.6591 0.6295) (m 0.9253 0.8264) (m 0.9253 0.8264) <;>
      unfold m <;> endpoints
  · apply block (m 0.7503 0.6960) (m 0.8512 0.7777) (m 0.9576 0.8637) <;>
      unfold m <;> endpoints
  · apply block (m 0.8216 0.7521) (m 0.9010 0.8219) (m 0.9010 0.8219) <;>
      unfold m <;> endpoints

end Rectangle
