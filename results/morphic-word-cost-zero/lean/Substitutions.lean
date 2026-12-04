import MixedGap

namespace MorphicWordCost

universe u
variable {A : Type u}

def tileWord (σ : Substitution A) (n : ℕ) (w : List A) : List A :=
  w.flatMap (tile σ n)

theorem tileWord_eq_iterate (σ : Substitution A) (n : ℕ) (w : List A) :
    tileWord σ n w = (substitute σ)^[n] w :=
  (iterate_substitute σ n w).symm

@[simp] theorem tileWord_zero (σ : Substitution A) (w : List A) : tileWord σ 0 w = w := by
  rw [tileWord_eq_iterate]
  rfl

@[simp] theorem tileWord_append (σ : Substitution A) (n : ℕ) (v w : List A) :
    tileWord σ n (v ++ w) = tileWord σ n v ++ tileWord σ n w :=
  List.flatMap_append

@[simp] theorem tileWord_cons (σ : Substitution A) (n : ℕ) (b : A) (w : List A) :
    tileWord σ n (b :: w) = tile σ n b ++ tileWord σ n w :=
  List.flatMap_cons

@[simp] theorem tileWord_nil (σ : Substitution A) (n : ℕ) : tileWord σ n [] = [] := rfl

theorem tileWord_add (σ : Substitution A) (m n : ℕ) (w : List A) :
    tileWord σ (m + n) w = tileWord σ m (tileWord σ n w) := by
  simp [tileWord_eq_iterate, Function.iterate_add_apply]

@[simp] theorem tile_zero (σ : Substitution A) (a : A) : tile σ 0 a = [a] := rfl

theorem tile_length_le_tileWord {σ : Substitution A} {n : ℕ} {w : List A} {a : A}
    (ha : a ∈ w) : (tile σ n a).length ≤ (tileWord σ n w).length := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    simp only [tileWord_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact (ih ha).trans (Nat.le_add_left _ _)

theorem nonempty_tileWord {σ : Substitution A} (hσ : Nonerasing σ) {w : List A}
    (hw : w ≠ []) (n : ℕ) : tileWord σ n w ≠ [] := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.add_comm, tileWord_add, tileWord]
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ih
    have htile : tile σ 1 a = σ a := (tile_succ σ 0 a).trans (tileWord_zero σ (σ a))
    intro he
    exact hσ a (by simpa [htile] using List.flatMap_eq_nil_iff.mp he a ha)

theorem nonempty_tile {σ : Substitution A} (hσ : Nonerasing σ) (n : ℕ) (a : A) :
    tile σ n a ≠ [] := by
  simpa [tileWord] using nonempty_tileWord hσ (w := [a]) (by simp) n

theorem tile_succ_prolongable {σ : Substitution A} {a : A} {w : List A}
    (h : σ a = a :: w) (n : ℕ) :
    tile σ (n + 1) a = tile σ n a ++ tileWord σ n w := by
  rw [tile_succ, h, List.flatMap_cons, tileWord]

theorem tile_prefix {σ : Substitution A} {a : A} {w : List A} (hw : σ a = a :: w)
    {m n : ℕ} (h : m ≤ n) : tile σ m a <+: tile σ n a := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact List.prefix_rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · exact (ih hmn).trans (by rw [tile_succ_prolongable hw]; exact List.prefix_append _ _)
    · have : m = n + 1 := by omega
      subst m
      exact List.prefix_rfl

theorem block_prefix {x : InfiniteWord A} {m n : ℕ} (h : m ≤ n) :
    block x 0 m <+: block x 0 n := by
  apply List.prefix_iff_getElem.mpr
  exact ⟨by simpa [block], fun i hi => by simp [block]⟩

theorem Prolongable.exists_generates {σ : Substitution A} {a : A} (h : Prolongable σ a) :
    ∃ x, Generates σ a x := by
  classical
  let index (i : ℕ) := (h.2 (i + 1)).choose
  have hindex (i : ℕ) : i < (tile σ (index i) a).length := (h.2 (i + 1)).choose_spec
  let x : InfiniteWord A := fun i => (tile σ (index i) a)[i]'(hindex i)
  obtain ⟨w, hw⟩ := h.1
  refine ⟨x, h, fun n => ?_⟩
  apply List.ext_getElem
  · simp [block]
  · intro i hi hi'
    simp only [block, List.getElem_ofFn, Nat.zero_add, x]
    rcases le_total n (index i) with hle | hle
    · exact ((tile_prefix hw hle).getElem hi').symm
    · exact (tile_prefix hw hle).getElem (hindex i)

theorem factor_of_prefix {x : InfiniteWord A} {v w : List A}
    (hv : block x 0 v.length = v) (hw : w <:+: v) : IsFactor x w := by
  obtain ⟨l, r, he⟩ := hw
  rw [List.append_assoc] at he
  refine ⟨l.length, ?_⟩
  apply List.ext_getElem
  · simp [block]
  · intro i hi hi'
    have hpos : l.length + i < v.length := by
      rw [← he, List.length_append, List.length_append]
      omega
    have hval := congrArg (fun z : List A => z[l.length + i]?) hv
    have hblock : (block x 0 v.length)[l.length + i]? = some (x (l.length + i)) := by
      have hi'' : l.length + i < (block x 0 v.length).length := by simpa [block] using hpos
      rw [List.getElem?_eq_getElem hi'']
      simp [block]
    rw [hblock, ← he, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi', List.getElem?_eq_getElem hi'] at hval
    simpa [block] using hval

end MorphicWordCost
