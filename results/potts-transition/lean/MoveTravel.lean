import FlowBatch
import FlowCount
import MoveDefs

namespace Potts.FlowTest
open Cut Network SliceFinite

variable {d : Nat}

private theorem travel_append {a : V d} {N k l : Nat} {xs ys zs : List (V d)}
    (h : Travel a N k xs ys) (g : Travel a N l ys zs) :
    Travel a N (k + l) xs zs := by
  induction h with
  | stay => simpa using g
  | more i forward hn hw hm _ ih =>
    simpa [Nat.succ_add] using Travel.more i forward hn hw hm (ih g)

private theorem travel_map_more {a : V d} {N k : Nat} {us zs : List (V d)}
    {F G : V d → V d} (i : Fin d) (forward : Bool)
    (hn : (us.map F).Nodup) (hw : ∀ u ∈ us, dist a (F u) ≤ N)
    (hm : ∀ u ∈ us, G u = F u ∨ G u = step (F u) i (if forward then 1 else -1))
    (inj : ∀ u v, F u = F v → u = v)
    (tail : Travel a N k (us.map G) zs) : Travel a N (k + 1) (us.map F) zs := by
  classical
  let moved (x : V d) := if ∃ u ∈ us, F u = x ∧
      G u = step x i (if forward then 1 else -1)
    then step x i (if forward then 1 else -1) else x
  refine Travel.more i forward hn (fun x hx => ?_) ⟨moved, ?_, ?_⟩ tail
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hw u hu
  · rw [List.map_map]
    apply List.map_congr_left
    intro u hu
    change G u = moved (F u)
    by_cases h : ∃ v ∈ us, F v = F u ∧
        G v = step (F u) i (if forward then 1 else -1)
    · simp only [moved, h, ↓reduceIte]
      obtain ⟨v, _, hv, hs⟩ := h
      rw [inj v u hv] at hs
      exact hs
    · simp only [moved, h, ↓reduceIte]
      exact (hm u hu).resolve_right fun hs => h ⟨u, hu, rfl, hs⟩
  · intro x _
    by_cases h : ∃ u ∈ us, F u = x ∧ G u = step x i (if forward then 1 else -1)
    · exact Or.inr (by simp [moved, h])
    · exact Or.inl (by simp [moved, h])

private theorem travel_map_nodup {us : List (V d)} {F : V d → V d} (hn : us.Nodup)
    (inj : ∀ u v, F u = F v → u = v) : (us.map F).Nodup :=
  List.pairwise_map.mpr (hn.imp fun h he => h (inj _ _ he))

private theorem one_index (i : Fin d) (js : List (Fin d)) (hn : js.Nodup) :
    (js.map fun j => if i = j then 1 else 0).sum = if i ∈ js then 1 else 0 := by
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hn
    by_cases h : i = j
    · subst j
      simp [ih hjs, hj]
    · simp [h, ih hjs]

private theorem approach_dist (b o : V d) (i : Fin d) (forward : Bool)
    (h : if forward then b i < o i else o i < b i) :
    dist b o = dist (step b i (if forward then 1 else -1)) o + 1 := by
  unfold dist
  let B := step b i (if forward then 1 else -1)
  change ((List.finRange d).map fun j => (b j - o j).natAbs).sum =
    ((List.finRange d).map fun j => (B j - o j).natAbs).sum + 1
  have hm : (List.finRange d).map (fun j => (b j - o j).natAbs) =
      (List.finRange d).map (fun j => (B j - o j).natAbs + if i = j then 1 else 0) := by
    apply List.map_congr_left
    intro j _
    by_cases hj : i = j
    · subst j
      cases forward <;> simp [B, step] at h ⊢ <;> omega
    · simp [B, step, hj]
  rw [hm, SliceFinite.sum_add, one_index _ _ (List.nodup_finRange d)]
  simp

private theorem place_one_inj (b : V d) (u v : V d) (h : place b 1 u = place b 1 v) :
    u = v := by
  funext i
  have hi := congrFun h i
  simpa [place] using hi

private theorem place_one_dist (b u : V d) : dist b (place b 1 u) = dist (zero d) u := by
  unfold dist
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have he : b i - (b i + u i) = -u i := by omega
  simp [place, zero, he]

private theorem translate_travel {s N : Nat} {a o : V d} {us : List (V d)}
    (hu : gridOK s us) (b : V d) (hN : dist a b + dist b o + 6*s ≤ N) :
    Travel a N (dist b o) (us.map (place b 1)) (us.map (place o 1)) := by
  classical
  generalize hd : dist b o = n
  induction n using Nat.strongRecOn generalizing b with
  | ind n ih =>
    by_cases he : b = o
    · subst b
      rw [geometry_dist_self] at hd
      subst n
      exact Travel.stay _
    · have hne : ∃ i, b i ≠ o i := by
        apply Classical.byContradiction
        intro h
        exact he (funext fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := hne
      let forward := decide (b i < o i)
      let delta : Int := if forward then 1 else -1
      let B := step b i delta
      have hc : if forward then b i < o i else o i < b i := by
        by_cases h : b i < o i
        · simp [forward, h]
        · simpa [forward, h] using (show o i < b i by omega)
      have hd' : dist b o = dist B o + 1 := approach_dist b o i forward hc
      have hB : dist a B ≤ dist a b + 1 := by
        cases hf : forward <;> simpa [B, delta, hf] using
          geometry_dist_step a b i (if forward then 1 else -1)
      have ht := ih (dist B o) (by omega) B (by omega) rfl
      rw [← hd, hd']
      refine travel_map_more i forward (travel_map_nodup hu.1 (place_one_inj b))
        (fun u hm => ?_) (fun u _ => Or.inr ?_) (place_one_inj b) ht
      · have hb := geometry_dist_triangle a b (place b 1 u)
        rw [place_one_dist] at hb
        have h := (hu.2.2 u hm).2.2
        omega
      · funext j
        by_cases hj : i = j <;> simp [place, B, delta, step, hj, Int.add_right_comm]

private def stretchOffset (m p t j : Nat) (z : Int) : Int :=
  if j < p then (m : Int) * z else if j = p then min (t : Int) ((m : Int) * z) else 0

-- The first p coordinates are fully stretched. At time t, coordinate p has
-- moved by at most t steps toward its final offset m * u p.
private def stretchAt (o : V d) (m p t : Nat) (u : V d) : V d :=
  fun j => o j + (u j + stretchOffset m p t j.val (u j))

private theorem stretchOffset_mono (m p t j : Nat) {x y : Int} (h : x ≤ y) :
    stretchOffset m p t j x ≤ stretchOffset m p t j y := by
  have hm := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ m by omega)
  by_cases hlt : j < p
  · simpa [stretchOffset, hlt] using hm
  · by_cases he : j = p
    · simp only [stretchOffset, he, ↓reduceIte]
      omega
    · simp [stretchOffset, hlt, he]

private theorem stretchAt_inj (o : V d) (m p t : Nat) (u v : V d)
    (h : stretchAt o m p t u = stretchAt o m p t v) : u = v := by
  funext j
  have hj := congrFun h j
  change o j + (u j + stretchOffset m p t j.val (u j)) =
    o j + (v j + stretchOffset m p t j.val (v j)) at hj
  rcases Int.le_total (u j) (v j) with hle | hle
  · have hm := stretchOffset_mono m p t j.val hle
    omega
  · have hm := stretchOffset_mono m p t j.val hle
    omega

private theorem stretchOffset_bounds (m p t j : Nat) {z : Int} (hz : 0 ≤ z) :
    0 ≤ stretchOffset m p t j z ∧ stretchOffset m p t j z ≤ (m : Int) * z := by
  have hm := Int.mul_nonneg (show (0 : Int) ≤ m by omega) hz
  by_cases hlt : j < p
  · simp [stretchOffset, hlt, hm]
  · by_cases he : j = p
    · simp only [stretchOffset, he, ↓reduceIte]
      omega
    · simpa [stretchOffset, hlt, he] using hm

private theorem sum_map_le_scale {α : Type} (xs : List α) (c : Nat) (f g : α → Nat)
    (h : ∀ i, f i ≤ c * g i) : (xs.map f).sum ≤ c * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h i) ih

private theorem stretchAt_dist (o u : V d) (m p t : Nat) (hu : ∀ j, 0 ≤ u j) :
    dist o (stretchAt o m p t u) ≤ (m + 1) * dist (zero d) u := by
  unfold dist
  apply sum_map_le_scale
  intro j
  let z := u j + stretchOffset m p t j.val (u j)
  obtain ⟨hl, hr⟩ := stretchOffset_bounds m p t j.val (hu j)
  have hz : 0 ≤ z := by dsimp [z]; exact Int.add_nonneg (hu j) hl
  have he : o j - stretchAt o m p t u j = -z := by
    change o j - (o j + z) = -z
    omega
  rw [he, Int.natAbs_neg]
  change z.natAbs ≤ (m + 1) * (0 - u j).natAbs
  rw [Int.zero_sub, Int.natAbs_neg]
  have hc := Int.natAbs_of_nonneg hz
  have huc := Int.natAbs_of_nonneg (hu j)
  have hbound : z ≤ ((m : Int) + 1) * u j := by
    rw [Int.add_mul, Int.one_mul]
    dsimp [z]
    omega
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, hc, huc] using hbound)

private theorem stretchAt_next (o u : V d) (m p t : Nat) (i : Fin d) (hi : i.val = p) :
    stretchAt o m p (t + 1) u = stretchAt o m p t u ∨
      stretchAt o m p (t + 1) u = step (stretchAt o m p t u) i 1 := by
  have run : ∀ l : Nat, stretchAt o m p l u i =
      o i + (u i + min (l : Int) ((m : Int) * u i)) := by
    intro l
    simp [stretchAt, stretchOffset, hi]
  have hoff (j : Fin d) (hj : i ≠ j) :
      stretchAt o m p (t + 1) u j = stretchAt o m p t u j := by
    have hval : j.val ≠ p := fun h => hj (Fin.ext (hi.trans h.symm))
    simp [stretchAt, stretchOffset, hval]
  have hstep : min ((t + 1 : Nat) : Int) ((m : Int) * u i) =
      min (t : Int) ((m : Int) * u i) ∨
      min ((t + 1 : Nat) : Int) ((m : Int) * u i) =
        min (t : Int) ((m : Int) * u i) + 1 := by omega
  rcases hstep with hs | hs
  · left
    funext j
    by_cases hj : i = j
    · subst j
      rw [run, run, hs]
    · exact hoff j hj
  · right
    funext j
    by_cases hj : i = j
    · subst j
      simp only [step, ↓reduceIte, run, hs]
      omega
    · simpa [step, hj] using hoff j hj

private theorem stretchAt_done (o u : V d) (m p s : Nat)
    (hu : ∀ j, 0 ≤ u j ∧ u j < (s : Int)) :
    stretchAt o m p (m*s) u = stretchAt o m (p+1) 0 u := by
  funext j
  have h0 : 0 ≤ (m : Int) * u j :=
    Int.mul_nonneg (by omega) (hu j).1
  have hmul : (m : Int) * u j ≤ ((m*s : Nat) : Int) := by
    rw [Int.natCast_mul]
    exact Int.mul_le_mul_of_nonneg_left (by have h := (hu j).2; omega) (by omega)
  by_cases hlt : j.val < p
  · simp [stretchAt, stretchOffset, hlt, show j.val < p+1 by omega]
  · by_cases he : j.val = p
    · simp only [stretchAt, stretchOffset, he, ↓reduceIte, Nat.lt_succ_self]
      omega
    · simp only [stretchAt, stretchOffset, he, ↓reduceIte,
        show ¬ j.val < p+1 by omega, Int.natCast_zero]
      split <;> omega

private theorem stretch_run {s m p N : Nat} {a o : V d} {us : List (V d)}
    (hu : gridOK s us) (hN : dist a o + 6*(m+1)*s ≤ N)
    (i : Fin d) (hi : i.val = p) (l t : Nat) :
    Travel a N l (us.map (stretchAt o m p t)) (us.map (stretchAt o m p (t+l))) := by
  induction l generalizing t with
  | zero => exact Travel.stay _
  | succ l ih =>
    rw [show t + (l+1) = (t+1)+l by omega]
    refine travel_map_more i true (travel_map_nodup hu.1 (stretchAt_inj o m p t))
      (fun u hm => ?_) (fun u _ => stretchAt_next o u m p t i hi)
      (stretchAt_inj o m p t) (ih (t+1))
    have h := hu.2.2 u hm
    have htri := geometry_dist_triangle a o (stretchAt o m p t u)
    have hdist := stretchAt_dist o u m p t fun j => (h.1 j).1
    have hmul := Nat.mul_le_mul_left (m+1) h.2.2
    rw [← Nat.mul_assoc, Nat.mul_comm (m+1) 6] at hmul
    omega

private theorem stretch_axis {s m N : Nat} {a o : V d} {us : List (V d)}
    (hu : gridOK s us) (hN : dist a o + 6*(m+1)*s ≤ N) (p : Nat) :
    ∃ k ≤ m*s, Travel a N k (us.map (stretchAt o m p 0)) (us.map (stretchAt o m (p+1) 0)) := by
  by_cases hp : p < d
  · have hr := stretch_run hu hN (⟨p, hp⟩ : Fin d) rfl (m*s) 0
    simp only [Nat.zero_add] at hr
    have he := List.map_congr_left (l := us) fun u hm =>
      stretchAt_done o u m p s (hu.2.2 u hm).1
    rw [he] at hr
    exact ⟨m*s, Nat.le_refl _, hr⟩
  · have he : stretchAt o m p 0 = stretchAt o m (p+1) 0 := by
      funext u j
      have hj := j.isLt
      simp [stretchAt, stretchOffset, show j.val < p by omega, show j.val < p+1 by omega]
    rw [he]
    exact ⟨0, Nat.zero_le _, .stay _⟩

private theorem stretch_axes {s m N : Nat} {a o : V d} {us : List (V d)}
    (hu : gridOK s us) (hN : dist a o + 6*(m+1)*s ≤ N) (n p : Nat) :
    ∃ k ≤ n*(m*s), Travel a N k (us.map (stretchAt o m p 0))
      (us.map (stretchAt o m (p+n) 0)) := by
  induction n generalizing p with
  | zero => exact ⟨0, Nat.zero_le _, .stay _⟩
  | succ n ih =>
    obtain ⟨k, hk, h⟩ := stretch_axis hu hN p
    obtain ⟨l, hl, g⟩ := ih (p+1)
    rw [show p + (n+1) = (p+1)+n by omega]
    exact ⟨k+l, by rw [Nat.succ_mul]; omega, travel_append h g⟩

theorem terminal_travel {s c N : Nat} {a b o : V d} {us : List (V d)}
    (hu : gridOK s us) (hc : 1 ≤ c) (hN : dist a b + dist b o + 6*c*s ≤ N) :
    ∃ k ≤ dist b o + 6*c*s, Travel a N k (us.map (place b 1)) (us.map (place o c)) := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m+1 := ⟨c-1, by omega⟩
  have hm : 6*(m*s) ≤ 6*(m+1)*s := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right s (Nat.mul_le_mul_left 6 (by omega))
  have hs : 6*s ≤ 6*(m+1)*s := by
    exact Nat.mul_le_mul_right s (by simp [Nat.mul_succ])
  have htranslate := translate_travel (N := N) (a := a) (o := o) hu b (by omega)
  have ho : dist a o + 6*(m+1)*s ≤ N := by
    have h := geometry_dist_triangle a b o
    omega
  obtain ⟨k, hk, hstretch⟩ := stretch_axes hu ho 6 0
  have hstart : us.map (stretchAt o m 0 0) = us.map (place o 1) := by
    apply List.map_congr_left
    intro u hu'
    funext j
    have hz := Int.mul_nonneg (show (0 : Int) ≤ m by omega) ((hu.2.2 u hu').1 j).1
    simp only [stretchAt, stretchOffset, Nat.not_lt_zero, ↓reduceIte, Int.natCast_zero,
      place, Int.natCast_one, Int.one_mul]
    split <;> omega
  have hend : us.map (stretchAt o m (0+6) 0) = us.map (place o (m+1)) := by
    apply List.map_congr_left
    intro u hu'
    funext j
    by_cases hj : j.val < 6
    · simp [stretchAt, stretchOffset, hj, place, Int.add_mul, Int.add_comm]
    · have hz := (hu.2.2 u hu').2.1 j (by omega)
      simp [stretchAt, stretchOffset, hz, place, hj]
  rw [hstart, hend] at hstretch
  exact ⟨dist b o + k, by omega, travel_append htranslate hstretch⟩

end Potts.FlowTest
