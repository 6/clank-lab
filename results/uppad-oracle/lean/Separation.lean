import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- A row gives the predecessor first. The second disjunct excludes the start. -/
namespace Separation
open Finset
noncomputable section
open scoped Classical
abbrev Table (V : Type) := V → V × V

def Sol {V : Type} (s : V) (x : Table V) (v : V) : Prop :=
  (x (x v).2).1 ≠ v ∨ ((x (x v).1).2 ≠ v ∧ v ≠ s)

structure Marks (V : Type) (q : ℕ) where
  good : Table V → Prop
  mark : Table V → Finset V
  bound : ∀ x, (mark x).card ≤ q

structure Scheme (V : Type) (s : V) (q : ℕ) extends Marks V q where
  label : Table V → V
  valid : ∀ x, good x → Sol s x (label x)
  replay : ∀ x y, good x → good y → (∀ v ∈ mark x, x v = y v) → label x = label y

/-- A candidate solution can be verified locally, with a local decoder.
    Its name can include the target instance description and earlier answers. -/
structure Reduction (V W : Type) (s : V) (q : ℕ) where
  good : Table V → Prop
  witness : Table V → W
  accepts : Table V → W → Prop
  decode : Table V → W → V
  unique : ∀ x, good x → ∀ w, accepts x w ↔ w = witness x
  valid : ∀ x, good x → Sol s x (decode x (witness x))
  probes : Table V → W → Finset V
  bound : ∀ x w, (probes x w).card ≤ q
  localCheck : ∀ x y w, accepts x w → (∀ v ∈ probes x w, x v = y v) →
    accepts y w ∧ decode x w = decode y w

def Reduction.scheme {V W : Type} {s : V} {q : ℕ} (r : Reduction V W s q) :
    Scheme V s q where
  good := r.good
  label x := r.decode x (r.witness x)
  mark x := r.probes x (r.witness x)
  bound x := r.bound x _
  valid := r.valid
  replay x y hx hy h := by
    obtain ⟨ha, hd⟩ := r.localCheck x y _ ((r.unique x hx _).mpr rfl) h
    exact hd.trans (congrArg (r.decode y) ((r.unique y hy _).mp ha))

variable {n : ℕ}
abbrev V (n : ℕ) := Option (Fin (n+1) ⊕ Fin n)
def A (i : Fin (n+1)) : V n := some (.inl i)
def B (i : Fin n) : V n := some (.inr i)
abbrev Ω (n : ℕ) := Equiv.Perm (Fin (n+1)) × Equiv.Perm (Fin n)

def pred (i : Fin (n+1)) : V n := Fin.cases none B i

def graph (x : Ω n) (k : ℕ) : Table (V n)
  | none => (none, A 0)
  | some (.inl a) => (pred a,
    if h : k < (x.1.symm a).val then B (x.2 ⟨(x.1.symm a).val-1, by omega⟩) else A a)
  | some (.inr b) => (if (x.2.symm b).val < k then B b else A (x.1 (x.2.symm b).succ),
      A b.succ)

@[simp] theorem start (x : Ω n) (k : ℕ) : graph x k none = (none, A 0) := rfl

@[simp] theorem arow (x : Ω n) (k : ℕ) (i : Fin (n+1)) :
    graph x k (A (x.1 i)) = (pred (x.1 i),
      if h : k < i.val then B (x.2 ⟨i.val-1, by omega⟩) else A (x.1 i)) := by
  simp [A, graph]

@[simp] theorem brow (x : Ω n) (k : ℕ) (i : Fin n) :
    graph x k (B (x.2 i)) =
      (if i.val < k then B (x.2 i) else A (x.1 i.succ), A (x.2 i).succ) := by
  simp [B, graph]

@[simp] theorem apred (x : Ω n) (k : ℕ) (a : Fin (n+1)) :
    (graph x k (A a)).1 = pred a := rfl
@[simp] theorem bsucc (x : Ω n) (k : ℕ) (b : Fin n) :
    (graph x k (B b)).2 = A b.succ := rfl

@[simp] theorem fixedA (x : Ω n) (k : ℕ) (a : Fin (n+1)) :
    (graph x k (pred a)).2 = A a := by
  cases a using Fin.cases <;> rfl

@[simp] theorem solA (x : Ω n) (k : ℕ) (i : Fin (n+1)) :
    Sol none (graph x k) (A (x.1 i)) ↔ i.val ≤ k := by
  unfold Sol
  rw [arow]
  simp only [fixedA, ne_eq, not_true_eq_false, false_and, or_false]
  split
  next h =>
    rw [brow]
    simp [show ¬ i.val-1 < k by omega, show (⟨i.val-1, by omega⟩ : Fin n).succ = i by
      ext; simp; omega, h.not_ge]
  next h =>
    simp only [apred, not_lt.mp h, iff_true]
    generalize x.1 i = j
    cases j using Fin.cases <;> simp [pred, A, B]

@[simp] theorem solB (x : Ω n) (k : ℕ) (i : Fin n) :
    Sol none (graph x k) (B (x.2 i)) ↔ i.val < k := by
  unfold Sol
  rw [brow]
  simp only [apred, pred, Fin.cases_succ, ne_eq, not_true_eq_false, false_or]
  split
  next h => simp [h, A, B, graph]
  next h => simp [arow, h]; omega

@[simp] theorem notStart (x : Ω n) (k : ℕ) : ¬ Sol none (graph x k) none := by
  simp [Sol, pred]

/- A counting lemma for exchangeable positions. No measure theory. -/
def ind (p : Prop) : ℚ := if p then 1 else 0
@[simp] lemma ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
@[simp] lemma ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
lemma ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
lemma ind_mono {p r : Prop} (h : p → r) : ind p ≤ ind r := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nn _
lemma ind_or (p r : Prop) : ind (p ∨ r) ≤ ind p + ind r := by
  unfold ind; split_ifs <;> first | norm_num; done | tauto

variable {I X : Type} [Fintype X]
def mass (p : X → Prop) := ∑ x, ind (p x)
lemma mass_nn (p : X → Prop) : 0 ≤ mass p := sum_nonneg fun _ _ => ind_nn _
lemma mass_mono {p r : X → Prop} (h : ∀ x, p x → r x) : mass p ≤ mass r :=
  sum_le_sum fun x _ => ind_mono (h x)

lemma mass_ex_le (S : Finset I) (p : X → I → Prop) :
    mass (fun x => ∃ i ∈ S, p x i) ≤ ∑ i ∈ S, mass (fun x => p x i) := by
  unfold mass
  rw [sum_comm (s := S)]
  refine sum_le_sum fun x _ => ?_
  by_cases h : ∃ i ∈ S, p x i
  · rw [ind_true h]
    obtain ⟨i, hi, hp⟩ := h
    exact (ind_true hp).symm.le.trans (single_le_sum (f := fun j => ind (p x j))
      (fun j _ => ind_nn _) hi)
  · rw [ind_false h]
    exact sum_nonneg fun _ _ => ind_nn _

lemma exchange (S T : Finset I) (sub : T ⊆ S) (p : X → I → Prop)
    (symm : ∀ i ∈ S, ∀ j ∈ S, ∃ e : X ≃ X, ∀ x, p x i ↔ p (e x) j) :
    (S.card : ℚ) * (∑ i ∈ T, mass (fun x => p x i)) =
      (T.card : ℚ) * ∑ x, ∑ i ∈ S, ind (p x i) := by
  rw [sum_comm (s := univ) (t := S)]
  simp only [← nsmul_eq_mul, ← sum_const]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  obtain ⟨e, he⟩ := symm i (sub hi) j hj
  exact Fintype.sum_equiv e _ _ fun x => congrArg ind (propext (he x))

def early (n k : ℕ) := univ.filter fun i : Fin n => i.val < k
def late (n k : ℕ) := univ.filter fun i : Fin n => k ≤ i.val
@[simp] lemma mem_early {i : Fin n} {k : ℕ} : i ∈ early n k ↔ i.val < k := by simp [early]
@[simp] lemma mem_late {i : Fin n} {k : ℕ} : i ∈ late n k ↔ k ≤ i.val := by simp [late]
lemma sizeEarly {k : ℕ} (h : k ≤ n) : (early n k).card = k := by
  refine Eq.trans ?_ (card_fin k)
  exact card_bij (fun i hi => (⟨i.val, mem_early.mp hi⟩ : Fin k))
    (fun _ _ => mem_univ _) (fun i _ j _ he => Fin.ext (congrArg (fun t : Fin k => t.val) he))
    (fun i _ => ⟨⟨i.val, by omega⟩, mem_early.mpr i.isLt, rfl⟩)
lemma sizeLate {k : ℕ} (h : k ≤ n) : (late n k).card = n-k := by
  have H : (early n k).card + (late n k).card = n := by
    simpa [early, late] using card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => i.val < k)
  rw [sizeEarly h] at H
  omega

/-- Any permutation changing only the absent slots preserves the table. -/
lemma graph_eq {x y : Ω n} {k : ℕ}
    (a : ∀ i : Fin n, k ≤ i.val → x.1 i.succ = y.1 i.succ)
    (b : ∀ i : Fin n, k ≤ i.val → x.2 i = y.2 i) :
    graph x k = graph y k := by
  funext v
  rcases v with _ | (u|u)
  · rfl
  · change graph x k (A u) = graph y k (A u)
    by_cases hu : ∃ i : Fin n, k ≤ i.val ∧ x.1 i.succ = u
    · obtain ⟨i, hi, rfl⟩ := hu
      rw [arow, a i hi, arow]
      simp [b i hi]
    · have hh (z : Ω n) (hz : ∀ i : Fin n, k ≤ i.val → x.1 i.succ = z.1 i.succ) :
          (z.1.symm u).val ≤ k := by
        by_contra! hl
        let i : Fin n := ⟨(z.1.symm u).val-1, by omega⟩
        have h : k ≤ i.val := by dsimp [i]; omega
        apply hu
        refine ⟨i, h, ?_⟩
        rw [hz i h, show i.succ = z.1.symm u by ext; simp [i]; omega, Equiv.apply_symm_apply]
      simp [A, graph, not_lt.mpr (hh x (by intros; rfl)), not_lt.mpr (hh y a)]
  · change graph x k (B u) = graph y k (B u)
    by_cases hu : ∃ i : Fin n, k ≤ i.val ∧ x.2 i = u
    · obtain ⟨i, hi, rfl⟩ := hu
      rw [brow, b i hi, brow, a i hi]
    · have hh (z : Ω n) (hz : ∀ i : Fin n, k ≤ i.val → x.2 i = z.2 i) :
          (z.2.symm u).val < k := by
        by_contra! hl
        exact hu ⟨_, hl, (hz _ hl).trans (z.2.apply_symm_apply u)⟩
      simp [B, graph, hh x (by intros; rfl), hh y b]

/-- Swapping both ends of two surviving edges changes their order only. -/
def both (i j : Fin n) : Ω n ≃ Ω n :=
  (Equiv.mulRight (Equiv.swap i.succ j.succ)).prodCongr
    (Equiv.mulRight (Equiv.swap i j))

lemma graph_both {k : ℕ} (i j : Fin n) (hi : k ≤ i.val) (hj : k ≤ j.val)
    (x : Ω n) : graph (both i j x) k = graph x k := by
  let y := both i j x
  have swap : ∀ t : Fin n, (Equiv.swap i.succ j.succ) t.succ =
      ((Equiv.swap i j) t).succ := by
    intro t
    simp only [Equiv.swap_apply_def, Fin.succ_inj]
    split_ifs <;> rfl
  have f (t : Fin n) : y.1 t.succ = x.1 ((Equiv.swap i j t).succ) := by
    rw [← swap]; rfl
  have g (t : Fin n) : y.2 t = x.2 (Equiv.swap i j t) := rfl
  have h (t : Fin n) : (Equiv.swap i j t).val < k ↔ t.val < k := by
    rw [Equiv.swap_apply_def]; split_ifs <;> subst_vars <;> omega
  change graph y k = graph x k
  funext v
  rcases v with _ | (u|u)
  · rfl
  · obtain ⟨t, rfl⟩ := y.1.surjective u
    change graph y k (A (y.1 t)) = graph x k (A (y.1 t))
    cases t using Fin.cases with
    | zero =>
      have e : y.1 0 = x.1 0 := by
        change x.1 (Equiv.swap i.succ j.succ 0) = _
        simp [Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero i), Ne.symm (Fin.succ_ne_zero j)]
      rw [arow, e, arow]; simp
    | succ t =>
      rw [arow, f, arow]
      have hl := not_congr (h t)
      simp only [not_lt] at hl
      simp [g, Nat.lt_succ_iff, hl]
  · obtain ⟨t, rfl⟩ := y.2.surjective u
    change graph y k (B (y.2 t)) = graph x k (B (y.2 t))
    rw [brow, g, brow, f]; simp [h]

variable {q : ℕ} (m : Marks (V n) q)

def touch (k : ℕ) (x : Ω n) (i : Fin n) : Prop :=
  A (x.1 i.succ) ∈ m.mark (graph x k) ∨ B (x.2 i) ∈ m.mark (graph x k)

lemma touch_count (k : ℕ) (x : Ω n) :
    ∑ i ∈ late n k, ind (touch m k x i) ≤ (q : ℚ) := by
  have hcard : ((late n k).filter (touch m k x)).card ≤ (m.mark (graph x k)).card := by
    let f (i : Fin n) :=
      if A (x.1 i.succ) ∈ m.mark (graph x k) then A (x.1 i.succ) else B (x.2 i)
    apply card_le_card_of_injOn f
    · intro i hi
      have ht := (mem_filter.mp hi).2
      simp only [touch] at ht
      simp only [mem_coe, f]
      split <;> tauto
    · intro i _ j _ he
      dsimp [f] at he
      split_ifs at he <;> simp [A, B] at he <;> assumption
  unfold ind
  rw [sum_boole]
  exact_mod_cast hcard.trans (m.bound _)

lemma touch_symm (k : ℕ) (i : Fin n) (hi : i ∈ late n k) (j : Fin n) (hj : j ∈ late n k) :
    ∃ e : Ω n ≃ Ω n, ∀ x, (m.good (graph x k) ∧ touch m k x i) ↔
      (m.good (graph (e x) k) ∧ touch m k (e x) j) := by
  refine ⟨both i j, fun x => ?_⟩
  have fa : (both i j x).1 j.succ = x.1 i.succ := by
    change x.1 (Equiv.swap i.succ j.succ j.succ) = _
    simp
  have fb : (both i j x).2 j = x.2 i := by
    change x.2 (Equiv.swap i j j) = _
    simp
  unfold touch
  rw [graph_both i j (mem_late.mp hi) (mem_late.mp hj), fa, fb]

def changed (n k L : ℕ) := early n L \ early n k
@[simp] lemma mem_changed {i : Fin n} {k L : ℕ} :
    i ∈ changed n k L ↔ i.val < L ∧ k ≤ i.val := by simp [changed]

def keep (k L : ℕ) (x : Ω n) :=
  m.good (graph x k) ∧ ¬∃ i ∈ changed n k L, touch m k x i

lemma retention {k L : ℕ} (hk : k ≤ L) (hl : L ≤ n) :
    mass (fun x => m.good (graph x k)) * (1 - (q : ℚ) * (L-k : ℕ) / (n-k : ℕ)) ≤
      mass (keep m k L) := by
  let T := changed n k L
  let p (x : Ω n) (i : Fin n) := m.good (graph x k) ∧ touch m k x i
  let G := mass (fun x => m.good (graph x k))
  have sub : T ⊆ late n k := fun _ hi => mem_late.mpr (mem_changed.mp hi).2
  have ct : T.card = L-k := by
    have u : early n k ⊆ early n L :=
      fun _ hi => mem_early.mpr ((mem_early.mp hi).trans_le hk)
    rw [show T = early n L \ early n k from rfl, card_sdiff_of_subset u,
      sizeEarly hl, sizeEarly (hk.trans hl)]
  have loss : G ≤ mass (keep m k L) + ∑ i ∈ T, mass (fun x => p x i) := by
    refine le_trans ?_ (add_le_add_right (mass_ex_le T p) _)
    unfold G mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    apply le_trans _ (ind_or _ _)
    apply ind_mono
    unfold keep p T
    grind
  change G * _ ≤ _
  by_cases h : k = n
  · have lt : T = ∅ := card_eq_zero.mp (by omega)
    simpa [h, lt] using loss
  have eq := exchange (late n k) T sub p (touch_symm m k)
  rw [sizeLate (hk.trans hl), ct] at eq
  have upper : (∑ x, ∑ i ∈ late n k, ind (p x i)) ≤ G * q := by
    unfold G mass
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : m.good (graph x k)
    · simpa [p, hx] using touch_count m k x
    · simp [p, hx]
  have hn : (0:ℚ) < ↑(n-k : ℕ) := by exact_mod_cast (show 0 < n-k by omega)
  have hu := eq.le.trans (mul_le_mul_of_nonneg_left upper (by positivity))
  have hh := mul_le_mul_of_nonneg_left loss hn.le
  field_simp
  nlinarith

lemma untouched {x : Ω n} {k j L : ℕ} (hk : k ≤ j) (hj : j ≤ L)
    (h : keep m k L x) : ∀ v ∈ m.mark (graph x k), graph x k v = graph x j v := by
  intro v hv
  rcases v with _ | (a|b)
  · rfl
  · obtain ⟨t, rfl⟩ := x.1.surjective a
    change graph x k (A (x.1 t)) = graph x j (A (x.1 t))
    rw [arow, arow]
    cases t using Fin.cases with
    | zero => simp
    | succ i =>
      have he : k ≤ i.val ↔ j ≤ i.val := by
        refine ⟨fun hi => ?_, fun hi => hk.trans hi⟩
        by_contra! hij
        exact h.2 ⟨i, mem_changed.mpr ⟨hij.trans_le hj, hi⟩, Or.inl hv⟩
      simp [Nat.lt_succ_iff, he]
  · obtain ⟨i, rfl⟩ := x.2.surjective b
    change graph x k (B (x.2 i)) = graph x j (B (x.2 i))
    rw [brow, brow]
    have he : i.val < j ↔ i.val < k := by
      refine ⟨fun hi => ?_, fun hi => hi.trans_le hk⟩
      by_contra! hik
      exact h.2 ⟨i, mem_changed.mpr ⟨hi.trans_le hj, hik⟩, Or.inr hv⟩
    simp [he]


variable (r : Scheme (V n) none q)
lemma stable {x : Ω n} {k j L : ℕ} (hk : k ≤ j) (hj : j ≤ L)
    (h : keep r.toMarks k L x) (g : r.good (graph x j)) :
    r.label (graph x k) = r.label (graph x j) :=
  r.replay _ _ h.1 g (untouched _ hk hj h)

def finalAt (j L : ℕ) (x : Ω n) : Prop :=
  r.good (graph x j) ∧ ∀ m, j < m → m ≤ L → ¬ r.good (graph x m)

lemma final_congr {j L : ℕ} {x y : Ω n} (h : ∀ m, j ≤ m → graph x m = graph y m) :
    finalAt r j L x ↔ finalAt r j L y := by
  unfold finalAt
  rw [h j le_rfl]
  exact and_congr_right fun _ => forall_congr' fun m => forall_congr' fun hm => by
    rw [h m (Nat.le_of_lt hm)]

lemma final_unique {j l L : ℕ} {x : Ω n} (hj : j ≤ L) (hl : l ≤ L)
    (u : finalAt r j L x) (v : finalAt r l L x) : j = l := by
  rcases lt_trichotomy j l with h|h|h
  · exact (u.2 _ h hl v.1).elim
  · exact h
  · exact (v.2 _ h hj u.1).elim

def hitA (j L : ℕ) (x : Ω n) (i : Fin (n+1)) :=
  finalAt r j L x ∧ r.label (graph x j) = A (x.1 i)
def hitB (j L : ℕ) (x : Ω n) (i : Fin n) :=
  finalAt r j L x ∧ r.label (graph x j) = B (x.2 i)

lemma symmA (j L : ℕ) (a : Fin (n+1)) (ha : a ∈ early (n+1) (j+1))
    (b : Fin (n+1)) (hb : b ∈ early (n+1) (j+1)) :
    ∃ e : Ω n ≃ Ω n, ∀ x, hitA r j L x a ↔ hitA r j L (e x) b := by
  let e : Ω n ≃ Ω n := (Equiv.mulRight (Equiv.swap a b)).prodCongr (Equiv.refl _)
  refine ⟨e, fun x => ?_⟩
  have H (m : ℕ) (hm : j ≤ m) : graph (e x) m = graph x m := by
    refine graph_eq (fun i hi => ?_) (by intros; rfl)
    change x.1 (Equiv.swap a b i.succ) = x.1 _
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => by have := mem_early.mp ha; subst a; simp at this; omega
    · exact fun h => by have := mem_early.mp hb; subst b; simp at this; omega
  have E : (e x).1 b = x.1 a := by
    change x.1 (Equiv.swap a b b) = _
    simp
  unfold hitA
  rw [final_congr r H, H j le_rfl, E]

lemma symmB (j L : ℕ) (a : Fin n) (ha : a ∈ early n j)
    (b : Fin n) (hb : b ∈ early n j) :
    ∃ e : Ω n ≃ Ω n, ∀ x, hitB r j L x a ↔ hitB r j L (e x) b := by
  let e : Ω n ≃ Ω n := (Equiv.refl _).prodCongr (Equiv.mulRight (Equiv.swap a b))
  refine ⟨e, fun x => ?_⟩
  have H (m : ℕ) (hm : j ≤ m) : graph (e x) m = graph x m := by
    refine graph_eq (by intros; rfl) (fun i hi => ?_)
    change x.2 (Equiv.swap a b i) = x.2 _
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => by have := mem_early.mp ha; subst a; omega
    · exact fun h => by have := mem_early.mp hb; subst b; omega
  have E : (e x).2 b = x.2 a := by
    change x.2 (Equiv.swap a b b) = _
    simp
  unfold hitB
  rw [final_congr r H, H j le_rfl, E]

lemma mass_single {I : Type} (s : Finset I) (p : X → I → Prop)
    (uniq : ∀ x i j, p x i → p x j → i = j) :
    (∑ x, ∑ i ∈ s, ind (p x i)) = mass (fun x => ∃ i ∈ s, p x i) := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∃ i ∈ s, p x i
  · rw [ind_true h]
    obtain ⟨i, hi, hp⟩ := h
    rw [sum_eq_single_of_mem i hi, ind_true hp]
    exact fun j _ ne => ind_false fun h => ne (uniq x j i h hp)
  · rw [ind_false h]
    exact sum_eq_zero fun i hi => ind_false fun hp => h ⟨i, hi, hp⟩

def past (k j L : ℕ) (x : Ω n) : Prop :=
  finalAt r j L x ∧ Sol none (graph x k) (r.label (graph x j))

lemma past_eq (k j L : ℕ) :
    mass (past r k j L) =
    (∑ i ∈ early (n+1) (k+1), mass (fun x => hitA r j L x i)) +
    (∑ i ∈ early n k, mass (fun x => hitB r j L x i)) := by
  unfold mass
  rw [sum_comm (s := early _ _), sum_comm (s := early n k), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold past hitA hitB
  generalize he : r.label (graph x j) = v
  by_cases h : finalAt r j L x
  · rcases v with _ | (a|b)
    · simp [he, A, B]
    · obtain ⟨t, rfl⟩ := x.1.surjective a
      change ind (_ ∧ Sol none _ (A (x.1 t))) = _
      rw [solA]
      simp [he, A, B, h, ind, -sum_boole, Nat.lt_succ_iff]
    · obtain ⟨t, rfl⟩ := x.2.surjective b
      change ind (_ ∧ Sol none _ (B (x.2 t))) = _
      rw [solB]
      simp [he, A, B, h, ind, -sum_boole]
  · simp [h]

lemma earlier_ratio {k j L : ℕ} (hk : k ≤ j) (hj : j ≤ n) :
    mass (past r k j L) / (k+1 : ℚ) ≤ mass (finalAt r j L) / (j+1 : ℚ) := by
  have hself : past r j j L = finalAt r j L := by
    funext x
    exact propext ⟨fun h => h.1, fun h => ⟨h, r.valid _ h.1⟩⟩
  have incl {m a b : ℕ} (h : a ≤ b) : early m a ⊆ early m b :=
    fun _ hi => mem_early.mpr ((mem_early.mp hi).trans_le h)
  have hA := exchange _ _ (incl (Nat.succ_le_succ hk)) _ (symmA r j L)
  have hB := exchange _ _ (incl hk) _ (symmB r j L)
  have e (m : ℕ) (p : Ω n → Fin m → Prop) (s : Finset (Fin m)) :
      (∑ x, ∑ i ∈ s, ind (p x i)) = ∑ i ∈ s, mass (fun x => p x i) := by
    unfold mass; rw [sum_comm]
  rw [e, sizeEarly (Nat.succ_le_succ hj), sizeEarly (Nat.succ_le_succ (hk.trans hj))] at hA
  rw [e, sizeEarly hj, sizeEarly (hk.trans hj)] at hB
  have leB : (∑ i ∈ early n k, mass (fun x => hitB r j L x i)) ≤
      ∑ i ∈ early n j, mass (fun x => hitB r j L x i) :=
    sum_le_sum_of_subset_of_nonneg (incl hk) (fun _ _ _ => mass_nn _)
  rw [← hself, past_eq, past_eq]
  push_cast at hA
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

lemma charge {k L : ℕ} (hk : k ≤ L) (hl : L ≤ n) :
    mass (keep r.toMarks k L) / (k+1 : ℚ) ≤
    ∑ j ∈ range (L+1), if k ≤ j then mass (finalAt r j L) / (j+1 : ℚ) else 0 := by
  let p (x : Ω n) (j : ℕ) := k ≤ j ∧ past r k j L x
  have H : mass (keep r.toMarks k L) ≤ ∑ j ∈ range (L+1), mass (fun x => p x j) := by
    apply le_trans _ (mass_ex_le _ p)
    refine mass_mono fun x hx => ?_
    let s := (range (L+1)).filter fun j => r.good (graph x j)
    have hsk : k ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), hx.1⟩
    have hs : s.Nonempty := ⟨k, hsk⟩
    let j := s.max' hs
    have hj : j ∈ s := max'_mem s hs
    have hjL := (mem_filter.mp hj).1
    have hgj := (mem_filter.mp hj).2
    have hkj : k ≤ j := le_max' _ _ hsk
    refine ⟨j, hjL, hkj, ⟨hgj, ?_⟩, ?_⟩
    · intro m hm hL hg
      have he : m ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), hg⟩
      exact hm.not_ge (le_max' _ _ he)
    · rw [← stable r hkj (Nat.le_of_lt_succ (mem_range.mp hjL)) hx hgj]
      exact r.valid _ hx.1
  refine le_trans (div_le_div_of_nonneg_right H (by positivity)) ?_
  rw [sum_div]
  refine sum_le_sum fun j hj => ?_
  by_cases h : k ≤ j
  · simpa [p, h] using earlier_ratio (L := L) r h
      ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hl)
  · simp [p, h, mass]

lemma final_budget (L : ℕ) :
    ∑ j ∈ range (L+1), mass (finalAt r j L) ≤ Fintype.card (Ω n) := by
  unfold mass
  rw [sum_comm]
  have hs := mass_single (range (L+1)) (fun x j => finalAt r j L x ∧ j ≤ L)
    (fun _ _ _ a b => final_unique r a.2 b.2 a.1 b.1)
  have eq : (∑ x, ∑ j ∈ range (L+1), ind (finalAt r j L x)) =
      ∑ x, ∑ j ∈ range (L+1), ind (finalAt r j L x ∧ j ≤ L) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun j hj => ?_
    simp [Nat.le_of_lt_succ (mem_range.mp hj)]
  rw [eq, hs]
  have h := mass_mono (p := fun x => ∃ j ∈ range (L+1), finalAt r j L x ∧ j ≤ L)
    (r := fun _ => True) (fun _ _ => trivial)
  simpa [mass] using h

def weight (n q L k : ℕ) : ℚ :=
  (1 - (q : ℚ) * (L-k : ℕ) / (n-k : ℕ)) / (k+1 : ℚ)

/-- Main finite inequality for one tape, in unnormalized counts. -/
theorem budget {L : ℕ} (hl : L ≤ n) :
    ∑ k ∈ range (L+1), mass (fun x => r.good (graph x k)) * weight n q L k ≤
      Fintype.card (Ω n) := by
  apply le_trans _ (final_budget r L)
  have hh (k : ℕ) (hk : k ∈ range (L+1)) :
      mass (fun x => r.good (graph x k)) * weight n q L k ≤
        ∑ j ∈ range (L+1), if k ≤ j then mass (finalAt r j L) / (j+1 : ℚ) else 0 := by
    have h := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold weight
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (retention r.toMarks h hl) (by positivity)).trans (charge r h hl)
  apply le_trans (sum_le_sum hh)
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  have HE : (range (L+1)).filter (fun k => k ≤ j) = range (j+1) := by
    ext k; simp; have := mem_range.mp hj; omega
  rw [← sum_filter, HE, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)]

/-- Two levels already exclude an everywhere successful small scheme. -/
theorem deterministic (hn : 0 < n)
    (h : ∀ (x : Ω n) k, k ≤ 1 → r.good (graph x k)) : n ≤ 2*q := by
  have hb := budget r (show 1 ≤ n from hn)
  have h₀ : mass (fun x => r.good (graph x 0)) = (Fintype.card (Ω n) : ℚ) := by
    simp [mass, fun x => h x 0 (by decide)]
  have h₁ : mass (fun x => r.good (graph x 1)) = (Fintype.card (Ω n) : ℚ) := by
    simp [mass, fun x => h x 1 (by decide)]
  rw [sum_range_succ, sum_range_succ, h₀, h₁] at hb
  have hp : (0 : ℚ) < Fintype.card (Ω n) := by exact_mod_cast Fintype.card_pos
  have ht : (0 : ℚ) < n := by exact_mod_cast hn
  simp [weight] at hb
  have hle : (1 - (q : ℚ) / n) + 1 / (1+1) ≤ (1:ℚ) := by
    apply le_of_mul_le_mul_left _ hp
    simpa [mul_add] using hb
  field_simp at hle
  exact_mod_cast (show (n : ℚ) ≤ 2*q by linarith)

variable {C : Type} [Fintype C] [Nonempty C]
def rate (R : C → Scheme (V n) none q) (t : Table (V n)) : ℚ :=
  mass (fun c => (R c).good t) / Fintype.card C

lemma aggregate (R : C → Scheme (V n) none q) {L : ℕ} (hl : L ≤ n) :
    ∑ k ∈ range (L+1), (∑ x, rate R (graph x k)) * weight n q L k ≤
      Fintype.card (Ω n) := by
  have hp : (0:ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h (k : ℕ) : (∑ x, rate R (graph x k)) * weight n q L k =
      (∑ c, mass (fun x => (R c).good (graph x k)) * weight n q L k) / Fintype.card C := by
    unfold rate mass
    rw [← sum_div, sum_comm, div_mul_eq_mul_div, sum_mul]
  simp_rw [h]
  rw [← sum_div, sum_comm, div_le_iff₀ hp]
  simpa [mul_comm] using sum_le_sum (s := (univ : Finset C)) (fun c _ => budget (R c) hl)

def harmonic (m : ℕ) : ℚ := ∑ k ∈ range m, 1 / (k+1 : ℚ)

lemma harmonic_dyadic (d : ℕ) : 1 + (d : ℚ) / 2 ≤ harmonic (2^d) := by
  induction d with
  | zero => simp [harmonic]
  | succ d ih =>
    have add : harmonic (2^(d+1)) = harmonic (2^d) +
        ∑ i ∈ range (2^d), 1 / ((2:ℚ)^d + i + 1) := by
      unfold harmonic
      rw [pow_succ, Nat.mul_two, sum_range_add]
      push_cast
      rfl
    have lb : (1:ℚ)/2 ≤ ∑ i ∈ range (2^d), 1 / ((2:ℚ)^d + i + 1) := by
      have he : (1:ℚ)/2 = ∑ _i ∈ range (2^d), 1 / ((2:ℚ)^d * 2) := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
      rw [he]
      refine sum_le_sum fun i hi => ?_
      apply one_div_le_one_div_of_le (by positivity)
      have hi' : (i:ℚ)+1 ≤ 2^d := by exact_mod_cast (mem_range.mp hi : i+1 ≤ 2^d)
      linarith
    rw [add, Nat.cast_succ]
    linarith

theorem difficult (R : C → Scheme (V n) none q) {L : ℕ} {p a : ℚ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hl : L ≤ n)
    (hw : ∀ k ≤ L, a ≤ 1 - (q : ℚ) * (L-k : ℕ) / (n-k : ℕ))
    (big : 1 < p * a * harmonic (L+1)) :
    ∃ k ≤ L, ∃ x : Ω n, rate R (graph x k) < p := by
  by_contra! H
  have h (k : ℕ) (hk : k ∈ range (L+1)) :
      (Fintype.card (Ω n) : ℚ) * (p*a) * (1/(k+1 : ℚ)) ≤
        (∑ x, rate R (graph x k)) * weight n q L k := by
    have hkl := Nat.le_of_lt_succ (mem_range.mp hk)
    have hh : (Fintype.card (Ω n) : ℚ) * p ≤ ∑ x, rate R (graph x k) := by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using
        sum_le_sum (s := (univ : Finset (Ω n))) (fun x _ => H k hkl x)
    rw [mul_one_div, ← mul_assoc, weight, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hh (hw k hkl) ha ((by positivity : 0 ≤ (Fintype.card (Ω n) : ℚ) * p).trans hh))
      (by positivity)
  have total := (sum_le_sum h).trans (aggregate R hl)
  rw [← mul_sum, mul_assoc] at total
  have pos : (0:ℚ) < Fintype.card (Ω n) := by exact_mod_cast Fintype.card_pos
  exact (mul_lt_mul_of_pos_left big pos).not_ge (by
    rw [mul_one, harmonic]
    exact total)

theorem low_success (R : C → Scheme (V n) none q) {d : ℕ} (hd : 0 < d)
    (large : (2*q+1) * 2^(4*d) ≤ n) :
    ∃ k < 2^(4*d), ∃ x : Ω n, rate R (graph x k) < 1/(d : ℚ) := by
  let L := 2^(4*d)-1
  have he : L+1 = 2^(4*d) := Nat.sub_add_cancel (show 0 < 2^(4*d) by positivity)
  have hlo : (2*q+1) * (L+1) ≤ n := by rw [he]; exact large
  have hl : L < n := by nlinarith
  have hw (k : ℕ) (hk : k ≤ L) : (1:ℚ)/2 ≤ 1 - (q : ℚ) * (L-k : ℕ) / (n-k : ℕ) := by
    have hn : (0:ℚ) < ↑(n-k : ℕ) := by exact_mod_cast (show 0 < n-k by omega)
    have hmul : 2*q*(L-k) ≤ n-k := by
      have h := Nat.mul_le_mul_left (2*q) (Nat.sub_le L k)
      apply Nat.le_sub_of_add_le
      nlinarith
    have hmul' : 2 * (q:ℚ) * (L-k : ℕ) ≤ (n-k : ℕ) := by exact_mod_cast hmul
    field_simp
    linarith
  have big : 1 < 1/(d:ℚ) * (1/2) * harmonic (L+1) := by
    rw [he]
    have h := harmonic_dyadic (4*d)
    push_cast at h
    field_simp
    linarith
  obtain ⟨k, hk, x, h⟩ := difficult R (by positivity) (by positivity) hl.le hw big
  exact ⟨k, by omega, x, h⟩

/-- The model uses b+1 bits per vertex. Block b has 2^(b+1) rows. -/
def size (b : ℕ) := 2^b-1
lemma size_add (b : ℕ) : size b + 1 = 2^b :=
  Nat.sub_add_cancel (show 0 < 2^b by positivity)
lemma size_large (b : ℕ) : b ≤ size b := by
  have h : b < 2^b := Nat.lt_two_pow_self
  unfold size
  omega

lemma rows (b : ℕ) : Fintype.card (V (size b)) = 2^(b+1) := by
  simp only [V, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ]
  have := size_add b
  omega

abbrev Oracle := (b : ℕ) → Table (V (size b))
def agrees (B : ℕ) (o o' : Oracle) := ∀ i < B, o i = o' i

/-- Uniform candidates may read arbitrary other blocks. 'stop' is an exclusive
    length bound for the *success event*, including negative promise checks.
    'locality' only concerns positive transcripts on a single changed block. -/
structure Candidate where
  q : ℕ → ℕ
  coins : ℕ → ℕ
  stop : ℕ → ℕ
  good : (b : ℕ) → Fin (coins b + 1) → Oracle → Prop
  label : (b : ℕ) → Fin (coins b + 1) → Oracle → V (size b)
  finiteUse : ∀ b c o o', agrees (stop b) o o' → (good b c o ↔ good b c o')
  sound : ∀ b c o, good b c o → (∃ x k, o b = graph x k) → Sol none (o b) (label b c o)
  locality : ∀ b c o, ∃ Q : Finset (V (size b)), Q.card ≤ q b ∧
    ∀ o', good b c o → good b c o' → (∀ i, i ≠ b → o i = o' i) →
      (∀ v ∈ Q, o b v = o' b v) → label b c o = label b c o'
  sparse : ∀ d B : ℕ, ∃ b ≥ B, (2*q b+1) * 2^(4*d) ≤ size b

namespace Candidate
variable (M : Candidate)
def block (b : ℕ) (o : Oracle) (c : Fin (M.coins b + 1)) :
    Scheme (V (size b)) none (M.q b) where
  good t := M.good b c (Function.update o b t) ∧ ∃ x k, t = graph x k
  label t := M.label b c (Function.update o b t)
  mark t := (M.locality b c (Function.update o b t)).choose
  bound t := (M.locality b c (Function.update o b t)).choose_spec.1
  valid t h := by
    have hh := M.sound b c (Function.update o b t) h.1 (by simpa using h.2)
    simpa using hh
  replay t u ht hu h := by
    apply (M.locality b c (Function.update o b t)).choose_spec.2 _ ht.1 hu.1
    · intro i hi
      rw [Function.update_of_ne hi, Function.update_of_ne hi]
    · simpa using h

def score (b : ℕ) (o : Oracle) : ℚ :=
  mass (fun c => M.good b c o) / Fintype.card (Fin (M.coins b+1))

lemma score_agrees (b : ℕ) {o o' : Oracle} (h : agrees (M.stop b) o o') :
    M.score b o = M.score b o' := by
  have H : (fun c => M.good b c o) = (fun c => M.good b c o') :=
    funext fun c => propext (M.finiteUse b c _ _ h)
  unfold score
  rw [H]

lemma defeat (B d : ℕ) (hd : 0 < d) (o : Oracle) :
    ∃ b ≥ B, ∃ u : Oracle, agrees B o u ∧
      (∃ x k, u b = graph x k) ∧ M.score b u < 1/(d:ℚ) := by
  obtain ⟨b, hb, hs⟩ := M.sparse d B
  obtain ⟨k, _, x, h⟩ := low_success (M.block b o) hd hs
  let t := graph x k
  refine ⟨b, hb, Function.update o b t, ?_, ?_, ?_⟩
  · intro i hi
    exact (Function.update_of_ne (show i ≠ b by omega) t o).symm
  · exact ⟨x, k, by simp [t]⟩
  · have hg : ∃ z m, graph x k = graph z m := ⟨x,k,rfl⟩
    simpa only [rate, score, block, hg, and_true, t] using h
end Candidate

abbrev Stage := ℕ × Oracle

structure Task where
  M : Candidate
  goal : (b : ℕ) → Table (V (size b)) → ℚ → Prop
  find : ∀ B (o : Oracle), ∃ b ≥ B, ∃ u, agrees B o u ∧ goal b (u b) (M.score b u)

def advances (T : Task) (s t : Stage) : Prop :=
  s.1 < t.1 ∧ agrees s.1 s.2 t.2 ∧
  ∃ b ≥ s.1, b < t.1 ∧ T.M.stop b ≤ t.1 ∧
    T.goal b (t.2 b) (T.M.score b t.2)

lemma next_exists (T : Task) (s : Stage) :
    ∃ t, advances T s t := by
  obtain ⟨b, hb, u, hu, h⟩ := T.find s.1 s.2
  refine ⟨(max (b+1) (T.M.stop b), u), ?_⟩
  simp only [advances]
  exact ⟨by omega, hu, b, hb, by omega, by omega, h⟩

variable (F : ℕ → Task)
def stage : ℕ → Stage
  | 0 => (0,fun _ _ => (none, none))
  | i+1 => (next_exists (F i) (stage i)).choose

lemma stage_succ (i : ℕ) : advances (F i) (stage F i) (stage F (i+1)) := by
  conv => rhs; rw [stage]
  exact (next_exists _ _).choose_spec

lemma reaches (i : ℕ) : i ≤ (stage F i).1 := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (stage_succ F i).1

lemma stable_prefix {i j : ℕ} (h : i ≤ j) :
    (stage F i).1 ≤ (stage F j).1 ∧ agrees (stage F i).1 (stage F i).2 (stage F j).2 := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ j _ ih =>
    obtain ⟨hlt, ha, _⟩ := stage_succ F j
    exact ⟨ih.1.trans hlt.le,fun k hk => (ih.2 k hk).trans (ha k (hk.trans_le ih.1))⟩

def limit : Oracle := fun b => (stage F (b+1)).2 b

lemma limit_agrees (i : ℕ) : agrees (stage F i).1 (stage F i).2 (limit F) := by
  intro b hb
  rcases le_total i (b+1) with h|h
  · exact (stable_prefix F h).2 b hb
  · exact ((stable_prefix F h).2 b (reaches F (b+1))).symm

/-- Use a list in which each machine occurs infinitely often. -/
theorem diagonal_tasks : ∃ o : Oracle, ∀ i : ℕ, ∃ b ≥ i,
    (F i).goal b (o b) ((F i).M.score b o) := by
  refine ⟨limit F, fun i => ?_⟩
  obtain ⟨_, _, b, hb, he, hs, h⟩ := stage_succ F i
  refine ⟨b, (reaches F i).trans hb, ?_⟩
  have hh : agrees ((F i).M.stop b) (stage F (i+1)).2 (limit F) :=
    fun k hk => limit_agrees F _ k (hk.trans_le hs)
  rwa [← (F i).M.score_agrees b hh, ← limit_agrees F (i+1) b he]

theorem diagonal (D : ℕ → Candidate) : ∃ o : Oracle, ∀ i : ℕ, ∃ b ≥ i,
    (∃ x k, o b = graph x k) ∧ (D i).score b o < 1/((i:ℚ)+1) := by
  apply diagonal_tasks (fun i => ⟨D i,fun _ z r => (∃ x k, z = graph x k) ∧
    r < 1/((i:ℚ)+1),fun B o => ?_⟩)
  simpa using (D i).defeat B (i+1) (by omega) o

lemma square_lt_pow {t : ℕ} (ht : 5 ≤ t) : t*t < 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    rw [pow_succ]
    nlinarith

/-- A polynomial probe bound gives arbitrarily late hard lengths. -/
theorem sparse_of_poly (q : ℕ → ℕ) (C D : ℕ) (hq : ∀ b, q b ≤ C*(b+1)^D) :
    ∀ d B : ℕ, ∃ b ≥ B, (2*q b+1) * 2^(4*d) ≤ size b := by
  intro d B
  let t := B + 5 + 2*C+1 + 2*D + 4*d
  have ht : 5 ≤ t := by unfold t; omega
  have ht' : 2*C+1+D+D+4*d ≤ t := by unfold t; omega
  let b := 2^t
  have hb : t < b := Nat.lt_two_pow_self
  refine ⟨b, le_trans (show B ≤ t by unfold t; omega) hb.le, ?_⟩
  have hm : 1 ≤ (b+1)^D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hc : 2*C+1 ≤ 2^(2*C+1) := Nat.lt_two_pow_self.le
  have he : b+1 ≤ 2^(t+1) := by rw [pow_succ]; change b+1 ≤ b*2; omega
  have hf : (2*C+1)+(t+1)*D+4*d < b := by
    have h : (2*C+1+D+D+4*d)*t ≤ t*t := Nat.mul_le_mul_right _ ht'
    have hh : (2*C+1+D+4*d) ≤ (2*C+1+D+4*d)*t := by nlinarith
    have hsq : t*t < b := square_lt_pow ht
    nlinarith
  apply Nat.le_sub_one_of_lt
  calc
    _ ≤ ((2*C+1)*(b+1)^D)*2^(4*d) := by
        apply Nat.mul_le_mul_right
        nlinarith [hq b]
    _ ≤ (2^(2*C+1)*(2^(t+1))^D)*2^(4*d) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (Nat.pow_le_pow_left he D))
    _ = 2^((2*C+1)+(t+1)*D+4*d) := by rw [← Nat.pow_mul, ← pow_add, ← pow_add]
    _ < 2^b := Nat.pow_lt_pow_right (by decide) hf


/-- Adaptive row decision trees. Count one per read, marking only active rows.
    All reads, including the other blocks, have index strictly below l. -/
inductive Probes (b l : ℕ) : {α : Type} → ℕ → (Oracle → α) → Prop
  | pure {α} (a : α) : Probes b l 0 (fun _ => a)
  | read (i : ℕ) (hi : i < l) (v : V (size i)) :
      Probes b l 1 (fun o => o i v)
  | bind {α β p q} {f : Oracle → α} (g : α → Oracle → β) :
      Probes b l p f → (∀ a, Probes b l q (g a)) →
      Probes b l (p+q) (fun o => g (f o) o)
  | weaken {α p q} {f : Oracle → α} :
      Probes b l p f → p ≤ q → Probes b l q f

namespace Probes
variable {b l p q : ℕ} {α β : Type} {f : Oracle → α}
lemma map (g : α → β) (h : Probes b l p f) :
    Probes b l p (fun o => g (f o)) :=
  bind (fun a _ => g a) h (fun _ => pure _)

lemma use (h : Probes b l p f) {o u} (a : agrees l o u) : f o = f u := by
  induction h with
  | pure => rfl
  | read i hi v => exact congrFun (a i hi) v
  | bind g _ _ ih jh => exact (jh _).trans (congrArg (fun x => g x u) ih)
  | weaken _ _ ih => exact ih

lemma trace (h : Probes b l p f) (o : Oracle) :
    ∃ Q : Finset (V (size b)), Q.card ≤ p ∧
    ∀ u : Oracle, (∀ i, i ≠ b → o i = u i) → (∀ v ∈ Q, o b v = u b v) → f o = f u := by
  induction h with
  | pure => exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  | read i hi v =>
    by_cases e : i = b
    · subst i
      exact ⟨{v}, by simp, fun _ _ h => h v (by simp)⟩
    · exact ⟨∅, by simp, fun _ h _ => congrFun (h i e) v⟩
  | @bind α β p q f g _ _ ih jh =>
    obtain ⟨Q, hQ, a⟩ := ih
    obtain ⟨R, hR, c⟩ := jh (f o)
    refine ⟨Q ∪ R, (card_union_le _ _).trans (Nat.add_le_add hQ hR), fun u e h => ?_⟩
    have h₁ := a u e (fun v hv => h v (mem_union_left _ hv))
    have h₂ := c u e (fun v hv => h v (mem_union_right _ hv))
    exact h₂.trans (congrArg (fun x => g x u) h₁)
  | weaken _ le ih =>
    obtain ⟨Q, h, a⟩ := ih
    exact ⟨Q, h.trans le, a⟩
end Probes

/-- A fixed-tape many-one attempt at an input length. W may contain
    strings of several widths. Pad each descriptor with isolated self-loops. -/
structure Attempt (b l p t d : ℕ) where
  G : Type
  W : Type
  finiteW : Finite W
  build : Oracle → G
  syntaxOK : G → Prop
  zero : G → W
  P : G → W → Oracle → W
  S : G → W → Oracle → W
  dec : G → W → Oracle → Option (V (size b))
  /-- The four query bounds in the definition of an attempt. -/
  costs : Probes b l p build ∧
    (∀ g w, Probes b l t (P g w)) ∧
    (∀ g w, Probes b l t (S g w)) ∧
    (∀ g w, Probes b l d (dec g w))

namespace Attempt
variable {b l p t d : ℕ} (a : Attempt b l p t d)

abbrev buildCost := a.costs.1
abbrev predCost := a.costs.2.1
abbrev succCost := a.costs.2.2.1
abbrev decCost := a.costs.2.2.2

def ptr (g : a.G) (o : Oracle) : Table a.W := fun w => (a.P g w o, a.S g w o)

def admissible (o : Oracle) : Prop :=
  let g := a.build o
  a.syntaxOK g ∧ a.P g (a.zero g) o = a.zero g ∧ a.S g (a.zero g) o ≠ a.zero g

def answer (w : a.W) (o : Oracle) : Prop :=
  let g := a.build o
  Sol (a.zero g) (a.ptr g o) w

def output (w : a.W) (o : Oracle) := a.dec (a.build o) w o

def success (o : Oracle) : Prop :=
  a.admissible o ∧ ∃ w, (∀ z, a.answer z o ↔ z = w) ∧
    ∃ v, a.output w o = some v ∧ Sol none (o b) v

def label (o : Oracle) : V (size b) :=
  if h : a.success o then h.2.choose_spec.2.choose else none

lemma sound {o} (h : a.success o) : Sol none (o b) (a.label o) := by
  simp only [label, h, ↓reduceDIte]
  exact h.2.choose_spec.2.choose_spec.2

lemma finite {o u} (hu : agrees (max (b+1) l) o u) :
    a.success o ↔ a.success u := by
  have h : agrees l o u := fun i hi => hu i (by omega)
  have hp : ∀ g w, a.P g w o = a.P g w u := fun g w => (a.predCost g w).use h
  have hs : ∀ g w, a.S g w o = a.S g w u := fun g w => (a.succCost g w).use h
  have hd : ∀ g w, a.dec g w o = a.dec g w u := fun g w => (a.decCost g w).use h
  simp only [success, admissible, answer, Sol, ptr, output, a.buildCost.use h,
    hp, hs, hd, hu b (by omega)]

lemma localCost (w : a.W) :
    Probes b l (p + (t+t + (t+t) + d)) (fun o => (a.answer w o, a.output w o)) := by
  let left := fun g o => a.P g (a.S g w o) o
  let right := fun g o => a.S g (a.P g w o) o
  let test := fun g x y => (x ≠ w ∨ (y ≠ w ∧ w ≠ a.zero g))
  have hleft g : Probes b l (t+t) (left g) :=
    Probes.bind (a.P g) (a.succCost g w) (a.predCost g)
  have hright g : Probes b l (t+t) (right g) :=
    Probes.bind (a.S g) (a.predCost g w) (a.succCost g)
  have htest g : Probes b l (t+t + (t+t)) (fun o => test g (left g o) (right g o)) :=
    Probes.bind (fun x o => test g x (right g o)) (hleft g)
      (fun x => (hright g).map (test g x))
  exact Probes.bind (fun g o => (test g (left g o) (right g o), a.dec g w o)) a.buildCost
    (fun g => Probes.bind (fun v o => (v, a.dec g w o)) (htest g)
      (fun v => (a.decCost g w).map (Prod.mk v)))

theorem replay (o : Oracle) :
    ∃ Q : Finset (V (size b)), Q.card ≤ p + 4*t + d ∧
    ∀ u, a.success o → a.success u → (∀ i, i ≠ b → o i = u i) →
      (∀ v ∈ Q, o b v = u b v) → a.label o = a.label u := by
  by_cases ho : a.success o
  · let w := ho.2.choose
    obtain ⟨Q, hQ, e⟩ := (a.localCost w).trace o
    refine ⟨Q, by omega, fun u _ hu same marks => ?_⟩
    obtain ⟨he,hd⟩ := Prod.mk.inj (e u same marks)
    have hw : a.answer w o := (ho.2.choose_spec.1 w).mpr rfl
    have hw' : w = hu.2.choose := (hu.2.choose_spec.1 w).mp (he ▸ hw)
    have h₁ : a.output w o = some ho.2.choose_spec.2.choose := ho.2.choose_spec.2.choose_spec.1
    rw [h₁,hw',hu.2.choose_spec.2.choose_spec.1] at hd
    simpa only [label, ho, hu, ↓reduceDIte] using Option.some.inj hd
  · exact ⟨∅, by simp, fun _ h => (ho h).elim⟩
end Attempt

structure Machine where
  l : ℕ → ℕ
  p : ℕ → ℕ
  t : ℕ → ℕ
  d : ℕ → ℕ
  coins : ℕ → ℕ
  run : ∀ b, Fin (coins b + 1) → Attempt b (l b) (p b) (t b) (d b)
  poly : ∃ C D : ℕ, ∀ b, p b + 4*t b + d b ≤ C*(b+1)^D

def Machine.candidate (m : Machine) : Candidate where
  q b := m.p b + 4*m.t b + m.d b
  stop b := max (b+1) (m.l b)
  coins := m.coins
  good b c := (m.run b c).success
  label b c := (m.run b c).label
  finiteUse b c _ _ h := (m.run b c).finite h
  sound b c _ h _ := (m.run b c).sound h
  locality b c := (m.run b c).replay
  sparse := by
    obtain ⟨C,D,h⟩ := m.poly
    exact sparse_of_poly _ C D h

theorem separation (M : ℕ → Machine) :
    ∃ o : Oracle, ∀ i : ℕ, ∃ b ≥ i, (∃ x k, o b = graph x k) ∧
      mass (fun c => ((M i).run b c).success o) / Fintype.card (Fin ((M i).coins b+1)) <
        1/((i:ℚ)+1) :=
  diagonal (fun i => (M i).candidate)

/-- Totality supplies a mark even at a failed input. -/
def Covered {V : Type} {s : V} {q : ℕ} (R : Scheme V s q) (Q : ℕ) :=
  ∀ x : Table V, ∃ T : Finset V, T.card ≤ Q ∧
    ∀ y, R.good y → (∀ v ∈ T, x v = y v) → Sol s x (R.label y)

theorem one_deletion {Q : ℕ} (hn : 0 < n) (hc : Covered r Q) :
    mass (fun x => r.good (graph x 1)) * n ≤
      (Fintype.card (Ω n) : ℚ) * (2*Q) := by
  let m : Marks (V n) Q :=
    ⟨fun _ => True, fun x => (hc x).choose, fun x => (hc x).choose_spec.1⟩
  let G := fun x => r.good (graph x 1)
  let K := keep m 0 1
  have hr : (Fintype.card (Ω n) : ℚ) * (1 - (Q:ℚ)/n) ≤ mass K := by
    have hh : mass (fun x : Ω n => m.good (graph x 0)) = Fintype.card (Ω n) := by
      simp [mass,m]
    have H := retention m (show 0 ≤ 1 by decide) hn
    rw [hh] at H
    simpa only [Nat.sub_zero, Nat.cast_one, mul_one] using H
  have hf : finalAt r 1 1 = G := by
    funext x
    exact propext ⟨fun h => h.1,fun h => ⟨h,fun _ a b => (a.not_ge b).elim⟩⟩
  have he := earlier_ratio (L:=1) r (show 0 ≤ 1 by decide) hn
  rw [hf] at he
  norm_num at he
  have htot : mass G + mass K ≤ mass (past r 0 1 1) + Fintype.card (Ω n) := by
    have h : (Fintype.card (Ω n) : ℚ) = ∑ _x : Ω n, (1:ℚ) := by simp
    rw [h]
    unfold mass
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hboth (g : G x) (k : K x) : past r 0 1 1 x :=
      ⟨by rw [hf]; exact g,
        (hc _).choose_spec.2 _ g (untouched m (by decide : 0 ≤ 1) le_rfl k)⟩
    unfold ind
    split_ifs <;> first | norm_num; done | tauto
  have hpos : 0 < (n : ℚ) := by exact_mod_cast hn
  change mass G * n ≤ _
  have H : mass G / 2 ≤ (Fintype.card (Ω n) : ℚ) * (Q/n) := by linarith
  field_simp at H
  linarith

theorem small_rate (R : C → Scheme (V n) none q) {Q : ℕ}
    (hn : 0 < n) (hc : ∀ c, Covered (R c) Q) :
    ∃ x : Ω n, rate R (graph x 1) * n ≤ (2:ℚ)*Q := by
  have h := sum_le_sum (s := (univ : Finset C)) (fun c _ => one_deletion (R c) hn (hc c))
  have h' : (∑ x : Ω n, rate R (graph x 1) * n) ≤ ∑ _x : Ω n, (2:ℚ)*Q := by
    unfold rate mass
    simp only [sum_const, card_univ, nsmul_eq_mul] at h ⊢
    rw [← sum_mul, ← sum_div, sum_comm, div_mul_eq_mul_div]
    apply (div_le_iff₀ (show (0:ℚ) < Fintype.card C by exact_mod_cast Fintype.card_pos)).mpr
    unfold mass at h
    rw [← sum_mul] at h
    simpa only [mul_comm (Fintype.card C : ℚ)] using h
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le univ_nonempty h'
  exact ⟨x, hx⟩


lemma solution_exists {W : Type} [Finite W] (s : W) (z : Table W)
    (hp : (z s).1 = s) (hs : (z s).2 ≠ s) : ∃ w, (z (z w).2).1 ≠ w := by
  by_contra! no
  have inv : Function.LeftInverse (fun v => (z v).1) (fun v => (z v).2) :=
    fun v => no v
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective inv.injective s
  have he := inv w
  change (z (z w).2).1 = w at he
  change (z w).2 = s at hw
  rw [hw, hp] at he
  exact hs (he.symm ▸ hw)

/-- In our hard distribution an output is witnessed by its own row. -/
lemma transfers {z : Table (V n)} {x : Ω n} {k : ℕ} {v : V n}
    (h : Sol none (graph x k) v) (e : z v = graph x k v) : Sol none z v := by
  rcases v with _ | (a|b)
  · exact (notStart x k h).elim
  · obtain ⟨i,rfl⟩ := x.1.surjective a
    change Sol _ _ (A (x.1 i)) at h ⊢
    change z (A (x.1 i)) = graph x k (A (x.1 i)) at e
    have he : (graph x k (A (x.1 i))).2 = A (x.1 i) := by
      simp only [arow, not_lt.mpr ((solA x k i).mp h), ↓reduceDIte]
    have hh : (graph x k (A (x.1 i))).1 ≠ A (x.1 i) := by
      rw [apred]
      generalize x.1 i = a
      cases a using Fin.cases <;> simp [pred,A,B]
    left
    rw [e,he,e]
    exact hh
  · obtain ⟨i,rfl⟩ := x.2.surjective b
    change Sol _ _ (B (x.2 i)) at h ⊢
    change z (B (x.2 i)) = graph x k (B (x.2 i)) at e
    have he : (graph x k (B (x.2 i))).1 = B (x.2 i) := by
      simp only [brow, (solB x k i).mp h, ↓reduceIte]
    right
    rw [e,he,e,bsucc]
    simp [A,B]

namespace Attempt
variable {b l p t d : ℕ} (a : Attempt b l p t d)

lemma startCost : Probes b l (p+(t+t)) a.admissible := by
  let test := fun g v w => a.syntaxOK g ∧ v = a.zero g ∧ w ≠ a.zero g
  exact Probes.bind (fun g o => test g (a.P g (a.zero g) o) (a.S g (a.zero g) o))
    a.buildCost (fun g => Probes.bind (fun v o => test g v (a.S g (a.zero g) o))
      (a.predCost g _) (fun v => (a.succCost g _).map (test g v)))

lemma forwardCost (w : a.W) :
    Probes b l (p + (t+t+d)) (fun o =>
      (a.P (a.build o) (a.S (a.build o) w o) o, a.output w o)) :=
  Probes.bind (fun g o => (a.P g (a.S g w o) o, a.dec g w o)) a.buildCost
    (fun g => Probes.bind (fun v o => (v, a.dec g w o))
      (Probes.bind (a.P g) (a.succCost g w) (a.predCost g))
      (fun v => (a.decCost g w).map (Prod.mk v)))

theorem protect (o : Oracle) :
    ∃ Q : Finset (V (size b)), Q.card ≤ p + 2*t + d + 1 ∧
    ∀ u, a.success u → (∃ x k, u b = graph x k) → (∀ i, i ≠ b → o i = u i) →
      (∀ v ∈ Q, o b v = u b v) → Sol none (o b) (a.label u) := by
  by_cases h : a.admissible o
  · let _ := a.finiteW
    obtain ⟨w,hw⟩ := solution_exists (a.zero (a.build o)) (a.ptr (a.build o) o) h.2.1 h.2.2
    obtain ⟨Q,hQ,e⟩ := (a.forwardCost w).trace o
    let v := (a.output w o).getD none
    let R : Finset (V (size b)) := {v}
    have hR : R.card = 1 := card_singleton _
    refine ⟨Q ∪ R, (card_union_le Q R).trans (by omega), fun u hu hg same marks => ?_⟩
    obtain ⟨he,hd⟩ := Prod.mk.inj (e u same (fun z hz => marks z (mem_union_left _ hz)))
    have ha : a.answer w u := Or.inl (fun h' => hw (he.trans h'))
    have hw' := (hu.2.choose_spec.1 w).mp ha
    have hv : v = a.label u := by
      unfold v
      rw [hd, hw', hu.2.choose_spec.2.choose_spec.1]
      simp only [label,hu,↓reduceDIte,Option.getD_some]
    have hsol := a.sound hu
    have hrow := marks (a.label u) (mem_union_right _ (by simp [R,hv]))
    obtain ⟨x,k,hx⟩ := hg
    rw [hx] at hsol hrow
    exact transfers hsol hrow
  · obtain ⟨Q,hQ,e⟩ := a.startCost.trace o
    exact ⟨Q, by omega, fun u hu _ same marks => (h ((e u same marks).mpr hu.1)).elim⟩
def scheme (o : Oracle) : Scheme (V (size b)) none (p+4*t+d) where
  good z := a.success (Function.update o b z) ∧ ∃ x k, z = graph x k
  label z := a.label (Function.update o b z)
  mark z := (a.replay (Function.update o b z)).choose
  bound z := (a.replay (Function.update o b z)).choose_spec.1
  valid z h := by simpa using a.sound h.1
  replay z y hz hy e := by
    apply (a.replay (Function.update o b z)).choose_spec.2 _ hz.1 hy.1
    · intro i hi
      rw [Function.update_of_ne hi, Function.update_of_ne hi]
    · simpa using e

lemma covered (o : Oracle) : Covered (a.scheme o) (p+2*t+d+1) := by
  intro z
  obtain ⟨Q,hQ,h⟩ := a.protect (Function.update o b z)
  refine ⟨Q,hQ,fun y hy same => ?_⟩
  have hh := h (Function.update o b y) hy.1 (by simpa using hy.2)
    (fun i hi => by rw [Function.update_of_ne hi,Function.update_of_ne hi]) (by simpa using same)
  rw [Function.update_self] at hh
  exact hh

/-- Distributional statement for an arbitrary fixed tape, with arbitrary background. -/
theorem average (o : Oracle) (hb : 0 < b) :
    mass (fun x : Ω (size b) => a.success (Function.update o b (graph x 1))) * size b ≤
      (Fintype.card (Ω (size b)) : ℚ) * (2 * ↑(p + 2*t + d + 1)) := by
  have he : (fun x : Ω (size b) => (a.scheme o).good (graph x 1)) =
      (fun x => a.success (Function.update o b (graph x 1))) := by
    funext x
    exact propext ⟨And.left,fun h => ⟨h,x,1,rfl⟩⟩
  have hh := one_deletion (a.scheme o) (hb.trans_le (size_large b)) (a.covered o)
  rwa [he] at hh

end Attempt

theorem Machine.covered (m : Machine) (b : ℕ) (o : Oracle)
    (c : Fin (m.candidate.coins b + 1)) :
    Covered (m.candidate.block b o c) (m.p b + 2*m.t b + m.d b + 1) := by
  exact (m.run b c).covered o

def Machine.task (m : Machine) : Task where
  M := m.candidate
  goal b z s := 0 < b ∧ (∃ x, z = graph x 1) ∧
    s * size b ≤ (2:ℚ) * ↑(m.p b + 2*m.t b + m.d b + 1)
  find B o := by
    let b := B+1
    obtain ⟨x,h⟩ := small_rate (m.candidate.block b o) (lt_of_lt_of_le (Nat.succ_pos B) (size_large b)) (m.covered b o)
    refine ⟨b, by omega, Function.update o b (graph x 1), ?_, by omega, ?_, ?_⟩
    · exact fun i hi => (Function.update_of_ne (show i ≠ b by omega) _ o).symm
    · exact ⟨x, Function.update_self ..⟩
    · have hg : ∃ y m, graph x 1 = graph y m := ⟨x,1,rfl⟩
      simpa only [rate, Candidate.score, Candidate.block, hg, and_true] using h

/-- One common oracle. The score is the fraction of tapes satisfying
    both obligations. Repeat each machine infinitely often in the list. -/
theorem exponential (M : ℕ → Machine) :
    ∃ o : Oracle, ∀ i : ℕ, ∃ b ≥ i, 0 < b ∧ (∃ x, o b = graph x 1) ∧
      (mass (fun c => ((M i).run b c).success o) / Fintype.card (Fin ((M i).coins b+1))) *
        size b ≤ (2:ℚ) * ↑((M i).p b + 2*(M i).t b + (M i).d b + 1) :=
  diagonal_tasks (fun i => (M i).task)

/-- Matching experiment. Try q independent A labels and make one last guess. -/
abbrev Draws (n q : ℕ) := Fin q → Fin (n+1)

def guess (n : ℕ) : (q : ℕ) → Draws n (q+1) → Table (V n) → V n
  | 0, f, _ => A (f 0)
  | q+1, f, z => if (z (A (f 0))).2 = A (f 0) then A (f 0)
                 else guess n q (fun i => f i.succ) z

lemma guessCost (b q : ℕ) (f : Draws (size b) (q+1)) :
    Probes b (b+1) q (fun o => guess (size b) q f (o b)) := by
  induction q with
  | zero => exact Probes.pure (A (f 0))
  | succ q ih =>
    let a : V (size b) := A (f 0)
    refine Probes.weaken (p := 1+q) ?_ (by omega)
    exact Probes.bind (fun (r : V (size b) × V (size b)) o => if r.2 = a then a
      else guess (size b) q (fun i => f i.succ) (o b))
      (Probes.read b (Nat.lt_succ_self b) a) (fun r => by
        by_cases h : r.2 = a
        · simp only [h, ↓reduceIte]
          exact (Probes.pure _).weaken (Nat.zero_le _)
        · simp only [h, ↓reduceIte]
          exact ih _)

lemma hole (x : Ω n) (i : Fin (n+1)) : Sol none (graph x 1) (A i) ↔
    (graph x 1 (A i)).2 = A i := by
  obtain ⟨j,rfl⟩ := x.1.surjective i
  rw [solA, arow]
  split <;> simp [A,B] <;> omega

lemma guess_success (x : Ω n) (f : Draws n (q+1)) :
    Sol none (graph x 1) (guess n q f (graph x 1)) ↔
      ∃ i, Sol none (graph x 1) (A (f i)) := by
  induction q with
  | zero => simp [guess]
  | succ q ih =>
    rw [guess]
    split
    next h =>
      have ha := (hole x _).mpr h
      exact iff_of_true ha ⟨0,ha⟩
    next h =>
      rw [ih]
      refine ⟨fun ⟨i,hi⟩ => ⟨i.succ,hi⟩,fun ⟨i,hi⟩ => ?_⟩
      cases i using Fin.cases with
      | zero => exact (h ((hole x _).mp hi)).elim
      | succ i => exact ⟨i,hi⟩

def trial (b q : ℕ) (f : Draws (size b) (q+1)) : Attempt b (b+1) 0 0 q where
  G := Unit
  W := Bool
  finiteW := inferInstance
  build _ := ()
  syntaxOK _ := True
  zero _ := false
  P _ _ _ := false
  S _ _ _ := true
  dec _ _ o := some (guess _ q f (o b))
  costs := ⟨Probes.pure _, fun _ _ => Probes.pure _, fun _ _ => Probes.pure _,
    fun _ _ => (guessCost b q f).map some⟩

lemma trial_iff {b : ℕ} (x : Ω (size b)) (f : Draws (size b) (q+1))
    {o : Oracle} (ho : o b = graph x 1) :
    (trial b q f).success o ↔ ∃ i, Sol none (graph x 1) (A (f i)) := by
  rw [← guess_success]
  have h : ∀ w : Bool, (trial b q f).answer w o ↔ w = true := by
    intro w
    cases w <;> simp [Attempt.answer, trial, Sol, Attempt.ptr]
  constructor
  · rintro ⟨_,w,_,v,hv,hs⟩
    change some (guess _ q f (o b)) = some v at hv
    rw [ho] at hv hs
    rwa [Option.some.inj hv]
  · intro hs
    exact ⟨⟨trivial,rfl,(show true ≠ false by decide)⟩, true,h,_,rfl, by rwa [ho]⟩

lemma nonholes (x : Ω n) (hn : 0 < n) :
    Fintype.card {v : Fin (n+1) // ¬Sol none (graph x 1) (A v)} = n-1 := by
  let e := Equiv.subtypeEquiv (p := fun i : Fin (n+1) => i.val < 2)
    (q := fun v => Sol none (graph x 1) (A v)) x.1 (fun i => by rw [solA]; omega)
  rw [Fintype.card_subtype_compl, ← Fintype.card_congr e, Fintype.card_subtype, Fintype.card_fin]
  change n+1 - (early (n+1) 2).card = _
  rw [sizeEarly (by omega)]
  omega

/-- Exact probability with replacement. Count the tapes on which all guesses miss. -/
theorem matching {b : ℕ} (x : Ω (size b)) (hb : 0 < b) {o : Oracle}
    (ho : o b = graph x 1) (q : ℕ) :
    Fintype.card {f : Draws (size b) (q+1) // ¬(trial b q f).success o} = (size b - 1)^(q+1)
    ∧ Fintype.card (Draws (size b) (q+1)) = (size b + 1)^(q+1) := by
  let Bad := {v : Fin (size b + 1) // ¬Sol none (graph x 1) (A v)}
  let e : {f : Draws (size b) (q+1) // ¬(trial b q f).success o} ≃ (Fin (q+1) → Bad) :=
    { toFun f i := ⟨f.val i, fun h => f.property ((trial_iff x _ ho).mpr ⟨i,h⟩)⟩
      invFun g := ⟨fun i => (g i).val, fun h => by
        obtain ⟨i,hi⟩ := (trial_iff x _ ho).mp h
        exact (g i).property hi⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  constructor
  · rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    exact congrArg (· ^ (q+1)) (nonholes x (hb.trans_le (size_large b)))
  · simp [Draws]

end
end Separation

#print axioms Separation.solA
#print axioms Separation.solB
#print axioms Separation.notStart
#print axioms Separation.budget
#print axioms Separation.aggregate
#print axioms Separation.deterministic
#print axioms Separation.difficult
#print axioms Separation.low_success
#print axioms Separation.diagonal
#print axioms Separation.sparse_of_poly
#print axioms Separation.Attempt.replay
#print axioms Separation.separation
#print axioms Separation.one_deletion
#print axioms Separation.small_rate
#print axioms Separation.solution_exists
#print axioms Separation.Attempt.protect
#print axioms Separation.Machine.covered
#print axioms Separation.Attempt.average
#print axioms Separation.exponential
#print axioms Separation.transfers
#print axioms Separation.matching
