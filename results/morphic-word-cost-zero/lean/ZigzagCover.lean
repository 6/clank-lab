import Dictionaries
import MixedGap
import ZigzagLengths

namespace MorphicWordCost

universe u
variable {A : Type u} [Finite A]

/-- One dictionary and one budget for a family of finite words. -/
def FamilyCover (f : ℕ → List A) : Prop :=
  ∃ (D : Dictionary A) (K : ℕ), [] ∈ D ∧
    (∀ ε : ℝ, 0 < ε → HasGrowth D ε) ∧
    ∀ n v, v <:+: f n → UsesPieces D K v

omit [Finite A] in
theorem FamilyCover.of_constant (w : List A) : FamilyCover (fun _ => w) :=
  ⟨{v | v <:+: w}, 1, List.nil_infix, fun _ hε => HasGrowth.of_finite (finite_infixes w) hε.le,
    fun _ _ hv => UsesPieces.of_mem hv⟩

theorem FamilyCover.append {f g : ℕ → List A} (hf : FamilyCover f) (hg : FamilyCover g) :
    FamilyCover (fun n => f n ++ g n) := by
  obtain ⟨D, K, hnil, hD, hf⟩ := hf
  obtain ⟨E, L, _, hE, hg⟩ := hg
  refine ⟨D ∪ E, K + L, Or.inl hnil, fun ε hε => (hD ε hε).union (hE ε hε), ?_⟩
  intro n v hv
  exact infix_append_usesPieces
    (fun w hw => (hf n w hw).mono_dict Set.subset_union_left)
    (fun w hw => (hg n w hw).mono_dict Set.subset_union_right) hv

omit [Finite A] in
theorem FamilyCover.comp {f : ℕ → List A} (hf : FamilyCover f) (g : ℕ → ℕ) :
    FamilyCover (fun n => f (g n)) := by
  obtain ⟨D, K, hnil, hD, hf⟩ := hf
  exact ⟨D, K, hnil, hD, fun n => hf (g n)⟩

theorem FamilyCover.map {B : Type u} {f : ℕ → List A} (hf : FamilyCover f) (g : A → B) :
    FamilyCover (fun n => (f n).map g) := by
  obtain ⟨D, K, hnil, hD, hc⟩ := hf
  refine ⟨List.map g '' D, K, ⟨[], hnil, rfl⟩, fun ε hε => (hD ε hε).map g, ?_⟩
  intro n v hv
  obtain ⟨w, hw, rfl⟩ := List.infix_map_iff.mp hv
  exact (hc n w hw).map g

theorem FamilyCover.reverse {f : ℕ → List A} (hf : FamilyCover f) :
    FamilyCover (fun n => (f n).reverse) := by
  obtain ⟨D, K, hnil, hD, hc⟩ := hf
  refine ⟨List.reverse '' D, K, ⟨[], hnil, rfl⟩, fun ε hε => (hD ε hε).reverse, ?_⟩
  intro n v hv
  have hv' : v.reverse <:+: f n := by simpa using hv.reverse
  simpa using (hc n v.reverse hv').reverse

omit [Finite A] in
theorem FamilyCover.of_infix {f g : ℕ → List A} (hf : FamilyCover f)
    (hg : ∀ n, g n <:+: f n) : FamilyCover g := by
  obtain ⟨D, K, hnil, hD, hc⟩ := hf
  exact ⟨D, K, hnil, hD, fun n v hv => hc n v (hv.trans (hg n))⟩

theorem siblingIndices_zero (backward : Bool) (n : ℕ) :
    siblingIndices backward 0 n = if backward then (List.range n).reverse else List.range n := by
  simp [siblingIndices]

theorem infix_siblingIndices {backward : Bool} {n : ℕ} {w : List ℕ}
    (h : w <:+: siblingIndices backward 0 n) :
    ∃ i j, i ≤ j ∧ w = siblingIndices backward i j := by
  have forward {v : List ℕ} (hv : v <:+: List.range n) :
      ∃ i j, i ≤ j ∧ v = siblingIndices false i j := by
    obtain ⟨l, r, hr⟩ := hv
    have hlen : l.length + v.length + r.length = n := by
      simpa [Nat.add_assoc] using congrArg List.length hr
    have hdrop := congrArg (List.drop l.length) hr
    have hd : (v ++ r) = List.range' l.length (n - l.length) := by
      simpa [List.drop_append, List.range_eq_range', List.drop_range', List.append_assoc] using hdrop
    have htake := congrArg (List.take v.length) hd
    refine ⟨l.length, l.length + v.length, by omega, ?_⟩
    simpa [siblingIndices, ← List.range'_eq_map_range, List.take_append,
      List.take_range'_of_length_ge (by omega : v.length ≤ n - l.length)] using htake
  cases backward with
  | false => exact forward (by simpa [siblingIndices_zero] using h)
  | true =>
    have hf : w.reverse <:+: List.range n := by
      simpa [siblingIndices_zero] using h.reverse
    obtain ⟨i, j, hij, he⟩ := forward hf
    exact ⟨i, j, hij, by simpa [siblingIndices] using congrArg List.reverse he⟩

omit [Finite A] in
/-- The two boundary fragments use the child cover. All complete siblings are one piece. -/
theorem siblingInterval_usesPieces {f : ℕ → List A} {D : Dictionary A} {K n : ℕ}
    {backward : Bool} {v : List A}
    (hchild : ∀ j w, w <:+: f j → UsesPieces D K w)
    (hinterval : ∀ i j, i < j → siblingInterval backward f i j ∈ D)
    (hv : v <:+: siblingInterval backward f 0 n) : UsesPieces D (K + 1 + K) v := by
  by_cases hn : v = []
  · exact hn ▸ UsesPieces.nil D _
  rw [siblingInterval] at hv
  rcases factor_flatMap_cut hn hv with ⟨j, _, hj⟩ | ⟨b, d, mid, l, r, hi, hl, hr, rfl⟩
  · exact (hchild j _ hj).mono (by omega)
  have hmid : UsesPieces D 1 (mid.flatMap f) := by
    by_cases hm : mid = []
    · exact hm ▸ UsesPieces.nil D 1
    have hin : mid <:+: siblingIndices backward 0 n := by
      apply List.IsInfix.trans _ hi
      exact ⟨[b], [d], rfl⟩
    obtain ⟨i, j, hij, he⟩ := infix_siblingIndices hin
    have hlt : i < j := by
      by_contra! hge
      exact hm (by simpa [siblingIndices, Nat.sub_eq_zero_of_le hge] using he)
    exact UsesPieces.of_mem (by simpa only [siblingInterval, ← he] using hinterval i j hlt)
  exact ((hchild b _ hl.isInfix).append hmid).append (hchild d _ hr.isInfix)

namespace ZigzagTerm

theorem intervalFamilyCover (t : ZigzagTerm A) (backward : Bool) (ht : FamilyCover t.eval) :
    FamilyCover (fun n => siblingInterval backward t.eval 0 n) := by
  obtain ⟨D, K, hnil, hD, ht⟩ := ht
  refine ⟨D ∪ {w | ∃ i j, i < j ∧ siblingInterval backward t.eval i j = w},
    K + 1 + K, Or.inl hnil, fun ε hε => (hD ε hε).union (t.hasGrowth_allIntervals backward ε hε), ?_⟩
  intro n v hv
  exact siblingInterval_usesPieces (fun j w hw => (ht j w hw).mono_dict Set.subset_union_left)
    (fun i j h => Or.inr ⟨i, j, h, rfl⟩) hv

theorem familyCover (t : ZigzagTerm A) : FamilyCover t.eval := by
  induction t with
  | word a w => exact FamilyCover.of_constant (a :: w)
  | concat l r hl hr => exact hl.append hr
  | forward t ht => simpa [eval, siblingInterval, siblingIndices_zero] using (t.intervalFamilyCover false ht).comp (· + 1)
  | backward t ht => simpa [eval, siblingInterval, siblingIndices_zero] using (t.intervalFamilyCover true ht).comp (· + 1)

def depth : ZigzagTerm A → ℕ
  | .word _ _ => 1
  | .concat l r => max l.depth r.depth
  | .forward t | .backward t => t.depth + 1

end ZigzagTerm

/-- Smith's zigzag word, with the outer and inner iteration indices translated to start at zero. -/
def ZigzagOfDepth (x : InfiniteWord A) (k : ℕ) : Prop :=
  ∃ (q : List A) (t : ZigzagTerm A), t.depth = k ∧
    ∀ n, block x 0 (q ++ (List.range n).flatMap t.eval).length = q ++ (List.range n).flatMap t.eval

theorem subpowerCover_of_zigzag {x : InfiniteWord A} {k : ℕ}
    (hx : ZigzagOfDepth x k) : HasSubpowerCover x := by
  obtain ⟨q, t, _, hprefix⟩ := hx
  have hc : FamilyCover (fun n => q ++ (List.range n).flatMap t.eval) :=
    (FamilyCover.of_constant q).append
      (by simpa [siblingInterval, siblingIndices_zero] using t.intervalFamilyCover false t.familyCover)
  obtain ⟨D, K, hnil, hD, hc⟩ := hc
  refine ⟨K + 1, D, by omega, hnil, DictionaryCovers.of_usesPieces hnil ?_, hD⟩
  intro w hw
  obtain ⟨s, hs⟩ := hw
  let n := s + w.length
  have hlen : n ≤ ((List.range n).flatMap t.eval).length := by
    rw [ZigzagTerm.length_range_flatMap]
    calc
      n = ∑ _j ∈ Finset.range n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => t.length_pos j
  have hin := block_infix_prefix x s w.length (q ++ (List.range n).flatMap t.eval).length
    (by simp only [List.length_append]; omega)
  rw [hs, hprefix] at hin
  exact (hc n w hin).mono (by omega)

end MorphicWordCost
