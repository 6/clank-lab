import SpanTests
import Mathlib.Tactic.Positivity

/-! We clear denominators
for both targets, then use the word length to bound projections directly. -/
open Complex
noncomputable section
namespace Graham.Axes
variable {S : Type}

def Words (k : S → ℂ) (l : List ℂ) := ∀ z ∈ l, ∃ s, z = k s ∨ z = -k s

lemma Words.add {k : S → ℂ} {l m} (a : Words k l) (b : Words k m) :
    Words k (l ++ m) := fun z hz => (List.mem_append.mp hz).elim (a z) (b z)

lemma Words.scale {k : S → ℂ} {l} (a : Words k l) (n : ℕ) :
    ∃ m, Words k m ∧ m.sum = n * l.sum := by
  induction n with
  | zero => exact ⟨[],by simp [Words],by simp⟩
  | succ n ih =>
    obtain ⟨m,h,e⟩ := ih
    exact ⟨m++l,h.add a,by rw [List.sum_append,e]; push_cast; ring⟩

lemma Words.neg {k : S → ℂ} {l} (a : Words k l) :
    ∃ m, Words k m ∧ m.sum = -l.sum := by
  refine ⟨l.map Neg.neg,?_,by clear a; induction l with | nil => simp | cons a l ih => simp [ih,add_comm]⟩
  intro z h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨s,h|h⟩ := a x hx
  · exact ⟨s,.inr (congrArg Neg.neg h)⟩
  · exact ⟨s,.inl (by rw [h,neg_neg])⟩

def Clears (k : S → ℂ) (z : ℂ) (d : ℕ) := ∃ l, Words k l ∧ l.sum = d * z

lemma Clears.mul {k : S → ℂ} {z : ℂ} {d} (a : Clears k z d) (n : ℕ) :
    Clears k z (n*d) := by
  obtain ⟨l,hl,e⟩ := a
  obtain ⟨m,h,r⟩ := hl.scale n
  exact ⟨m,h,by rw [r,e,Nat.cast_mul,mul_assoc]⟩

lemma clear_one (k : S → ℂ) {z : ℂ} (hz : z ∈ Submodule.span ℚ (Set.range k)) :
    ∃ d : ℕ, 0 < d ∧ Clears k z d := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s,rfl⟩ := hx
    exact ⟨1,by decide,[k s],by simp [Words]; exact ⟨s,.inl rfl⟩,by simp⟩
  | zero => exact ⟨1,by decide,[],by simp [Words],by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d,hd,a⟩ := hx
    obtain ⟨n,hn,b⟩ := hy
    obtain ⟨l,h,e⟩ := a.mul n
    obtain ⟨m,g,r⟩ := b.mul d
    exact ⟨d*n,by positivity,l++m,h.add g,by rw [List.sum_append,e,r,Nat.mul_comm n]; ring⟩
  | smul q x _ hx =>
    obtain ⟨d,hd,l,h,e⟩ := hx
    obtain ⟨m,g,r⟩ := h.scale q.num.natAbs
    have hd' := q.den_pos
    refine ⟨q.den*d, by positivity, ?_⟩
    unfold Clears; rw [Rat.smul_def,Nat.cast_mul,show (q.den:ℂ) * d * ((q:ℂ) * x) =
        q.num * ((d:ℂ) * x) by rw [← show (q.den:ℂ) * (q:ℂ) = q.num by exact_mod_cast Rat.den_mul_eq_num q]; ring]
    rcases le_total 0 q.num with u|u
    · exact ⟨m,g,by rw [r,e,show (q.num.natAbs:ℂ) = q.num by rw [← Int.cast_natCast,Int.natAbs_of_nonneg u]]⟩
    obtain ⟨p,b,w⟩ := g.neg
    have w2 : (q.num.natAbs:ℂ) = -q.num := by rw [← Int.cast_natCast,Int.ofNat_natAbs_of_nonpos u,Int.cast_neg]
    exact ⟨p,b,by rw [w,r,e,w2]; ring⟩

lemma common {A : Type} [Finite A] (k : A → S → ℂ) (z : A → ℂ)
    (h : ∀ a, z a ∈ Submodule.span ℚ (Set.range (k a))) :
    ∃ d : ℕ, 0 < d ∧ ∀ a, Clears (k a) (z a) d := by
  classical
  let _ := Fintype.ofFinite A
  choose d hd c using fun a => clear_one (k a) (h a)
  refine ⟨∏ a, d a,Finset.prod_pos (fun a _ => hd a),fun a => ?_⟩
  obtain ⟨n,e⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ a)
  rw [e,mul_comm]
  exact (c a).mul n

/-- The lengths count repetitions, so these bound absolute coefficient sums. -/
theorem bounded_words {A : Type} [Finite A] (k : A → S → ℂ)
    (h : ∀ a, let V := Submodule.span ℚ (Set.range (k a))
              (1:ℂ) ∈ V ∧ I ∈ V) :
    ∃ d M : ℕ, 0 < d ∧ 0 < M ∧ ∀ a, ∀ z : ℂ, z = 1 ∨ z = I →
      ∃ l, Words (k a) l ∧ l.length ≤ M ∧ l.sum = d*z := by
  classical
  let B := A × Bool
  let _ := Fintype.ofFinite B
  obtain ⟨d,hd,c⟩ := common (fun b : B => k b.1) (fun b => if b.2 then I else 1)
    (by intro b; split; exacts [(h b.1).2,(h b.1).1])
  unfold Clears at c
  choose l hl e using c
  let m (b : B) := (l b).length
  refine ⟨d,Finset.univ.sup m + 1,hd,Nat.succ_pos _,fun a z hz => ?_⟩
  obtain ⟨b,hb⟩ : ∃ b : Bool, z = if b then I else 1 :=
    hz.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  exact ⟨l (a,b),hl (a,b),Nat.le_succ_of_le (Finset.le_sup (f := m)
    (Finset.mem_univ (a,b))),by rw [hb]; exact e (a,b)⟩

#print axioms bounded_words
end Graham.Axes
