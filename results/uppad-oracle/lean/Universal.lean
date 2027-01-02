import BitsOracle
import Tail

namespace BlackBox
open Separation Separation.Batch Function Finset
open scoped Classical
noncomputable section

def q (k : ℕ) := 2^k
def h (k : ℕ) := (2*k+4) + (b k+1)*q k
def L (k : ℕ) := 12*q k+5
abbrev Code (k : ℕ) := Fin (2^h k)
abbrev Program (k : ℕ) := Idx k → Tree Word (Vertex k) (q k)
abbrev Library := ∀ k, Code k → Program k

variable {k : ℕ}

lemma scale (k : ℕ) :
    2^(k+1) * (m k * (q k+1)) ≤ n k ∧
    h k + (3*k+4) + (k+1) ≤ (k+1) * L k := by
  have pos : 1 ≤ q k := Nat.one_le_pow _ _ (by decide)
  constructor
  · calc
      _ ≤ 2^(k+1) * (m k * (2^k*2)) := by
        gcongr
        unfold q at *
        omega
      _ = 2^(5*k+6) := by
        unfold m
        rw [← pow_succ,← pow_add,← pow_add]
        congr 1
        omega
      _ ≤ n k := by
        have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 5*k+6+1 ≤ b k by unfold b; omega)
        rw [pow_succ] at hh
        unfold n size
        omega
  · unfold h b L
    nlinarith

lemma small (k : ℕ) (N : ℚ) (hN : 0 ≤ N) :
    (Fintype.card (Code k):ℚ) * ((m k:ℚ) *
      (N * (((m k*(q k+1):ℕ):ℚ)/n k)^L k)) ≤ N * (1/2:ℚ)^(k+1) := by
  obtain ⟨ha,hb⟩ := scale k
  have hn : 0 < n k := lt_of_lt_of_le (by unfold m; positivity) ha
  have hp : (0:ℚ) < n k := by exact_mod_cast hn
  have ht : ((m k*(q k+1):ℕ):ℚ)/n k ≤ 1/2^(k+1) := by
    rw [div_le_div_iff₀ hp (by positivity),one_mul,mul_comm]
    exact_mod_cast ha
  have hs := pow_le_pow_left₀ (by positivity) ht (L k)
  have hu : (2:ℚ)^(h k + (3*k+4) + (k+1)) ≤ 2^((k+1)*L k) :=
    pow_le_pow_right₀ (by norm_num) hb
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs hN) (by positivity)) (by positivity)).trans ?_
  rw [show Fintype.card (Code k) = 2^h k by simp [Code]]
  unfold m
  push_cast
  rw [div_pow,one_pow,← pow_mul,div_pow,one_pow]
  rw [pow_add,pow_add] at hu
  have hc := mul_le_mul_of_nonneg_left hu hN
  field_simp
  linarith

def solved (a : Program k) (w : Wld Block) (i : Idx k) :=
  Wins (a i) (language (book w)) (graph (w k i) 1)

def excess (U : Library) (k : ℕ) (w : Wld Block) :=
  ∃ d, 2*((L k:ℚ)+1) ≤ ∑ i, ind (solved (U k d) w i)

lemma book_update (w : Wld Block) (u : Block k) :
    book (update w k u) = update (book w) k (full u) := by
  funext j
  by_cases e : j = k
  · subst j; simp [book]
  simp [book,update_of_ne e]

theorem rare (U : Library) : Rare (B:=Block) (excess U) := by
  intro k w
  let T := fun d => test (locality (book w) k) (U k d)
  have hn : 0 < n k := lt_of_lt_of_le (by unfold m; positivity) (scale k).1
  refine (sum_le_sum (g:=fun x => ind (∃ d, 2*((L k:ℚ)+1) ≤ count (T d) (full x)))
    fun x _ => ind_mono ?_).trans ((menu T hn (L k)).trans (small k _ (by positivity)))
  rintro ⟨d,hd⟩
  refine ⟨d,hd.trans (sum_le_sum fun i _ => ind_mono fun hsol => ?_)⟩
  unfold solved at hsol
  rw [book_update,update_self] at hsol
  exact ⟨hsol,x i,rfl⟩

/-- Finite dependence follows from finite branching, without an address cutoff. -/
def Stable {α : Type} (f : Wld Block → α) :=
  ∃ l : ℕ, ∀ x y, (∀ i < l, x i = y i) → f x = f y

lemma allStable {α β : Type} [Fintype α] (f : Wld Block → α → β)
    (h : ∀ a, Stable (fun w => f w a)) : Stable f := by
  unfold Stable at h
  choose l hl using h
  refine ⟨univ.sup l,fun x y e => funext fun a => hl a x y fun i hi =>
    e i (hi.trans_le (le_sup (mem_univ a)))⟩

lemma bitStable (s : Word) : Stable (fun w => language (book w) s) := by
  by_cases h : ∃ a, serial a = s
  · obtain ⟨a,rfl⟩ := h
    refine ⟨a.scale+1,fun x y e => ?_⟩
    simp only [at_serial,lookup,book,e a.scale (by omega)]
  exact ⟨0,fun _ _ _ => by simp [language,h]⟩

lemma splitStable {α : Type} (s : Word) (f : Bool → Wld Block → α)
    (h : ∀ a, Stable (f a)) :
    Stable (fun w => f (language (book w) s) w) := by
  obtain ⟨l,hl⟩ := bitStable s
  obtain ⟨t,ht⟩ := allStable (fun w a => f a w) h
  refine ⟨l+t,fun x y e => ?_⟩
  dsimp only at hl ⊢
  rw [hl x y (fun i hi => e i (by omega))]
  exact congrFun (ht x y (fun i hi => e i (by omega))) _

lemma bitsStable {α : Type} {t} (a : Bits Word α t) :
    Stable (fun w => a.run (language (book w))) := by
  induction a with
  | out => exact ⟨0,fun _ _ _ => rfl⟩
  | ask s f ih => exact splitStable s (fun i w => (f i).run (language (book w))) ih

lemma treeStable {α : Type} {t} (a : Tree Word α t) :
    Stable (fun w => a.run (language (book w))) := by
  induction a with
  | halt => exact ⟨0,fun _ _ _ => rfl⟩
  | ask s f ih => exact splitStable s (fun i w => (f i).run (language (book w))) ih
  | call P S f ih =>
    obtain ⟨l,hl⟩ := allStable (fun w a => (P a).run (language (book w))) (fun a => bitsStable _)
    obtain ⟨t,ht⟩ := allStable (fun w a => (S a).run (language (book w))) (fun a => bitsStable _)
    obtain ⟨r,hr⟩ := allStable (fun w a => (f a).run (language (book w))) ih
    refine ⟨l+t+r,fun x y e => ?_⟩
    have hp : ptr P S (language (book x)) = ptr P S (language (book y)) :=
      funext fun a => Prod.ext (congrFun (hl x y fun i hi => e i (by omega)) a)
        (congrFun (ht x y fun i hi => e i (by omega)) a)
    simp only [Tree.run,hp]
    split
    · exact congrFun (hr x y (fun i hi => e i (by omega))) _
    · rfl

theorem common (U : Library) :
    ∃ w : Wld Block, ∀ k d, (∑ i, ind (solved (U k d) w i)) < 2*((L k:ℚ)+1) := by
  have dep (k : ℕ) : ∃ l, ∀ x y, (∀ i < l, x i = y i) → excess U k x → excess U k y := by
    obtain ⟨l,hl⟩ := allStable (fun w d i => (U k d i).run (language (book w)))
      (fun d => allStable _ fun i => treeStable _)
    refine ⟨l+k+1,fun x y e => ?_⟩
    rintro ⟨d,hd⟩
    have hh := hl x y (fun i hi => e i (by omega))
    refine ⟨d,hd.trans (sum_le_sum fun i _ => ind_mono fun hsol => ?_)⟩
    unfold solved Wins at *
    rw [← e k (by omega),← show (U k d i).run (language (book x)) =
      (U k d i).run (language (book y)) from congrFun (congrFun hh d) i]
    exact hsol
  obtain ⟨w,hw⟩ := freeze _ (rare U) dep
  exact ⟨w,fun k d => lt_of_not_ge fun h => hw k ⟨d,h⟩⟩

#print axioms rare
#print axioms common
end
end BlackBox
