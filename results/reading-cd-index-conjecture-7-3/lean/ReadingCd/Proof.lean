import ReadingCd.Model

/-!
# Proofs of the three claims

* `bruhat_of_reach`: a checkable search certifies `π x ≤ π y` in Bruhat order for reduced words:
  `reach` deletes one letter at a time, staying among reduced words (`bruhatStep_del`).
* `level_eq`, `encard_level`: for reduced words `U`, `V`, the elements of length `r` in the
  interval `[π U, π V]` are the products of the words in `cand U V r` (the reduced subwords of `V`
  of length `r` containing `U`), once every such word is certified by `reach`; the products are
  distinct, so the level has `(cand U V r).length` elements.
* `claimInterval3`, `claimInterval6`: the rank sizes, by kernel evaluation of the finite checks.
* `claimBridge`: the coefficient identity in degree 5.
-/

namespace ReadingCd

open CoxeterSystem
open scoped List

variable {n : ℕ}

/-! ### Certified Bruhat relations between reduced words -/

/-- The words obtained by deleting one letter. -/
def dels : List (Fin n) → List (List (Fin n))
  | [] => []
  | a :: l => l :: (dels l).map (a :: ·)

theorem mem_dels {x y : List (Fin n)} (h : x ∈ dels y) :
    ∃ (A : List (Fin n)) (a : Fin n) (B : List (Fin n)), y = A ++ a :: B ∧ x = A ++ B := by
  induction y generalizing x with
  | nil => simp [dels] at h
  | cons b l ih =>
    simp only [dels, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨x', hx', rfl⟩
    · exact ⟨[], b, x, rfl, rfl⟩
    · obtain ⟨A, a, B, rfl, rfl⟩ := ih hx'
      exact ⟨b :: A, a, B, rfl, rfl⟩

/-- Deleting one letter from a reduced word, with a reduced result, is a step down in Bruhat
order: `π (A a B) = π (A B) · t` for the reflection `t = (π B)⁻¹ s_a (π B)`. -/
theorem bruhatStep_del {A B : List (Fin n)} {a : Fin n} (h1 : red (A ++ a :: B) = true)
    (h2 : red (A ++ B) = true) :
    BruhatStep n ((cs n).wordProd (A ++ B)) ((cs n).wordProd (A ++ a :: B)) := by
  refine ⟨((cs n).wordProd B)⁻¹ * (cs n).simple a * (cs n).wordProd B,
    ⟨((cs n).wordProd B)⁻¹, a, by rw [inv_inv]⟩, ?_, ?_⟩
  · rw [wordProd_append, wordProd_append, wordProd_cons]
    group
  · rw [length_wordProd_of_red h1, length_wordProd_of_red h2]
    simp

/-- Search for a chain of one-letter deletions through reduced words from `y` down to `x`, with
at most `k` deletions. -/
def reach : ℕ → List (Fin n) → List (Fin n) → Bool
  | 0, x, y => x == y
  | k + 1, x, y => x == y || (dels y).any fun y' => red y' && x.isSublist y' && reach k x y'

/-- A successful search certifies the Bruhat relation. -/
theorem bruhat_of_reach :
    ∀ (k : ℕ) {x y : List (Fin n)}, red y = true → reach k x y = true →
      Bruhat n ((cs n).wordProd x) ((cs n).wordProd y)
  | 0, x, y, _, h => by
    have hxy : x = y := by simpa [reach] using h
    subst hxy
    exact Relation.ReflTransGen.refl
  | k + 1, x, y, hy, h => by
    simp only [reach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨y', hy', ⟨hred, _⟩, hk⟩
    · have hxy : x = y := by simpa using h
      subst hxy
      exact Relation.ReflTransGen.refl
    · obtain ⟨A, a, B, rfl, rfl⟩ := mem_dels hy'
      exact Relation.ReflTransGen.tail (bruhat_of_reach k hred hk) (bruhatStep_del hy hred)

/-! ### Counting the elements of a given length in an interval -/

/-- The reduced subwords of `V` of length `r` that contain `U`, without repetition. -/
def cand (U V : List (Fin n)) (r : ℕ) : List (List (Fin n)) :=
  ((V.sublists).filter fun w => red w && w.length == r && U.isSublist w).dedup

theorem mem_cand {U V w : List (Fin n)} {r : ℕ} :
    w ∈ cand U V r ↔ w <+ V ∧ red w = true ∧ w.length = r ∧ U <+ w := by
  simp [cand, List.mem_sublists, and_assoc]

/-- The elements of length `r` in `[π U, π V]` are the products of the words of `cand U V r`. -/
theorem level_eq {U V : List (Fin n)} (hU : red U = true) (hV : red V = true) (r k : ℕ)
    (hreach : (cand U V r).all (fun w => reach k U w && reach k w V) = true) :
    level n ((cs n).wordProd U) ((cs n).wordProd V) r =
      (cs n).wordProd '' {w | w ∈ cand U V r} := by
  ext z
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨nf z, ?_, wordProd_nf z⟩
    have s1 := nf_sublist_of_bruhat h1
    have s2 := nf_sublist_of_bruhat h2
    rw [nf_wordProd_of_red hU] at s1
    rw [nf_wordProd_of_red hV] at s2
    rw [length_eq] at h3
    exact mem_cand.2 ⟨s2, red_nf z, h3, s1⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨_, hwr, hwl, _⟩ := mem_cand.1 hw
    have hw' := List.all_eq_true.1 hreach w hw
    simp only [Bool.and_eq_true] at hw'
    exact ⟨bruhat_of_reach k hwr hw'.1, bruhat_of_reach k hV hw'.2,
      by rw [length_wordProd_of_red hwr, hwl]⟩

/-- The number of elements of length `r` in `[π U, π V]`. -/
theorem encard_level {U V : List (Fin n)} (hU : red U = true) (hV : red V = true) (r k m : ℕ)
    (hreach : (cand U V r).all (fun w => reach k U w && reach k w V) = true)
    (hlen : (cand U V r).length = m) :
    (level n ((cs n).wordProd U) ((cs n).wordProd V) r).encard = m := by
  rw [level_eq hU hV r k hreach]
  have hinj : Set.InjOn (cs n).wordProd {w | w ∈ cand U V r} := by
    intro w1 h1 w2 h2 h
    have r1 := (mem_cand.1 h1).2.1
    have r2 := (mem_cand.1 h2).2.1
    rw [← nf_wordProd_of_red r1, ← nf_wordProd_of_red r2, h]
  rw [hinj.encard_image]
  have hset : {w | w ∈ cand U V r} = ((cand U V r).toFinset : Set (List (Fin n))) := by
    ext w
    simp
  have hnd : (cand U V r).Nodup := List.nodup_dedup _
  rw [hset, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hnd, hlen]

/-! ### The two intervals -/

theorem claimInterval3 : ClaimInterval3 := by
  have hU : red ([1, 2, 0, 1] : List (Fin 3)) = true := by decide
  have hV : red ([1, 2, 0, 1, 2, 0, 1, 2, 0, 1] : List (Fin 3)) = true := by decide
  refine ⟨length_wordProd_of_red hU, length_wordProd_of_red hV,
    bruhat_of_reach 6 hV (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast encard_level hU hV 4 6 1 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 5 6 7 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 6 6 28 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 7 6 51 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 8 6 38 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 9 6 10 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 10 6 1 (by decide +kernel) (by decide +kernel)

theorem claimInterval6 : ClaimInterval6 := by
  have hU : red ([1, 2, 3, 4] : List (Fin 6)) = true := by decide
  have hV : red ([1, 2, 3, 4, 5, 0, 1, 2, 3, 4] : List (Fin 6)) = true := by decide
  refine ⟨length_wordProd_of_red hU, length_wordProd_of_red hV,
    bruhat_of_reach 6 hV (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast encard_level hU hV 4 6 1 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 5 6 22 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 6 6 55 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 7 6 60 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 8 6 35 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 9 6 10 (by decide +kernel) (by decide +kernel)
  · exact_mod_cast encard_level hU hV 10 6 1 (by decide +kernel) (by decide +kernel)

/-! ### The coefficient identity in degree 5 -/

theorem claimBridge : ClaimBridge := by
  intro α
  have hw : cdWords 5 =
      [[CD.c, CD.c, CD.c, CD.c, CD.c], [CD.c, CD.c, CD.c, CD.d], [CD.c, CD.c, CD.d, CD.c],
        [CD.c, CD.d, CD.c, CD.c], [CD.c, CD.d, CD.d], [CD.d, CD.c, CD.c, CD.c],
        [CD.d, CD.c, CD.d], [CD.d, CD.d, CD.c]] := by decide
  have h00 : (expand [CD.c, CD.c, CD.c, CD.c, CD.c]).count [AB.a, AB.a, AB.a, AB.b, AB.a] = 1 := by decide
  have h01 : (expand [CD.c, CD.c, CD.c, CD.d]).count [AB.a, AB.a, AB.a, AB.b, AB.a] = 1 := by decide
  have h02 : (expand [CD.c, CD.c, CD.d, CD.c]).count [AB.a, AB.a, AB.a, AB.b, AB.a] = 1 := by decide
  have h03 : (expand [CD.c, CD.d, CD.c, CD.c]).count [AB.a, AB.a, AB.a, AB.b, AB.a] = 0 := by decide
  have h04 : (expand [CD.c, CD.d, CD.d]).count [AB.a, AB.a, AB.a, AB.b, AB.a] = 0 := by decide
  have h05 : (expand [CD.d, CD.c, CD.c, CD.c]).count [AB.a, AB.a, AB.a, AB.b, AB.a] = 0 := by decide
  have h06 : (expand [CD.d, CD.c, CD.d]).count [AB.a, AB.a, AB.a, AB.b, AB.a] = 0 := by decide
  have h07 : (expand [CD.d, CD.d, CD.c]).count [AB.a, AB.a, AB.a, AB.b, AB.a] = 0 := by decide
  have h10 : (expand [CD.c, CD.c, CD.c, CD.c, CD.c]).count [AB.a, AB.a, AB.a, AB.a, AB.b] = 1 := by decide
  have h11 : (expand [CD.c, CD.c, CD.c, CD.d]).count [AB.a, AB.a, AB.a, AB.a, AB.b] = 1 := by decide
  have h12 : (expand [CD.c, CD.c, CD.d, CD.c]).count [AB.a, AB.a, AB.a, AB.a, AB.b] = 0 := by decide
  have h13 : (expand [CD.c, CD.d, CD.c, CD.c]).count [AB.a, AB.a, AB.a, AB.a, AB.b] = 0 := by decide
  have h14 : (expand [CD.c, CD.d, CD.d]).count [AB.a, AB.a, AB.a, AB.a, AB.b] = 0 := by decide
  have h15 : (expand [CD.d, CD.c, CD.c, CD.c]).count [AB.a, AB.a, AB.a, AB.a, AB.b] = 0 := by decide
  have h16 : (expand [CD.d, CD.c, CD.d]).count [AB.a, AB.a, AB.a, AB.a, AB.b] = 0 := by decide
  have h17 : (expand [CD.d, CD.d, CD.c]).count [AB.a, AB.a, AB.a, AB.a, AB.b] = 0 := by decide
  simp only [abCoeff, hw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h00, h01, h02, h03, h04, h05, h06, h07,
    h10, h11, h12, h13, h14, h15, h16, h17]
  push_cast
  ring

end ReadingCd
