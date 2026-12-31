import Witness
import NormalizeWords
import Normalized
import Coprime
import Inertia
import AltSign
import Overlap

/-! The only external inputs here are the two finite trees and a local
linear identity per period. All index reductions, arbitrary delays,
and extension to unbounded degree are done in Lean. -/
namespace HJ.Cases
open Bridge NormalizeWords Witness
noncomputable section

def left (r : Row) := periodic r.a r.x
def right (r : Row) := periodic r.b r.y
def bits (x : Word) := ∀ i < 16, x i = 0 ∨ x i = 1

def correction (U : Word) (p l d : ℕ) (x R : Word) :=
  ∀ i < 16, delayed d R i = difference p (fun j => x j - delayed d U (l+j)) i

def tests (r : Row) (m : ℕ) (g : Bool) : Prop :=
  ∀ l d : ℕ, 56 ≤ l → l < 56+m →
    (d = 0 ∨ (r ∈ rows.take 2 ∧ d%2 = 1 ∧ d ≤ 19)) →
  ∀ x y R S : Word, bits x → bits y →
    correction (left r) r.x.length l d x R →
    correction (right r) r.x.length l d y S →
    (x 0 = delayed d (left r) l ∧ y 0 = delayed d (right r) l) ∨
    (d = 0 ∧ r ∈ rows.take 2 ∧ l%2 = 1 ∧
      x 0 = delayed l (left r) l ∧ y 0 = delayed l (right r) l) ∨
    rejects (l+16) (Bridge.split l (difference r.x.length (left r)) R)
      (Bridge.split l (difference r.x.length (right r)) S) g

structure Inputs : Prop where
  short : ∀ n a, 21 ≤ n → n ≤ 70 → bad n → binary (n+1) a → a n = 1 →
    rejects n a (rev n a) false ∨ alt n a ≤ 0
  initial : ∀ a b, binary 71 a → binary 71 b → rejects 71 a b false ∨ good 56 a b
  cases : ∀ r ∈ rows, ∃ (m : ℕ) (W : Vec →ₗ[ℝ] Vec) (g : Bool),
    0 < m ∧ m ≤ 30 ∧ r.x.length ∣ m ∧
    (∀ z, guard g z → localLaw m W (difference r.x.length (left r))
      (difference r.x.length (right r)) z ∧ guard g (insertAt m W z)) ∧ tests r m g

private theorem shape :
    ∀ r ∈ rows, 0 < r.x.length ∧ r.x.length ≤ 8 ∧ r.x.length = r.y.length ∧
      r.a.length + r.x.length ≤ 9 ∧ r.b.length + r.x.length ≤ 9 := by decide +kernel

private theorem pairShape :
    ∀ r ∈ rows.take 2, r.a.length = 1 ∧ r.b.length = 1 ∧ r.x.length = 4 := by
  decide +kernel

private theorem stable (u v : List ℤ) {i j p : ℕ}
    (hi : u.length ≤ i) (hj : u.length ≤ j) (hp : p = v.length)
    (e : i ≡ j [MOD p]) : periodic u v i = periodic u v j := by
  subst p
  have h := e.sub hi hj (Nat.ModEq.refl u.length)
  simp only [periodic, not_lt.mpr hi, not_lt.mpr hj, ite_false, show
    (i-u.length)%v.length = (j-u.length)%v.length from h]

private theorem constantTail (u v : List ℤ) {p : ℕ}
    (hp : p = v.length) (hu : u.length + p ≤ 9) (i : ℕ) (hi : 9 ≤ i) :
    periodic u v i = periodic u v (i-p) := by
  apply stable u v (by omega) (by omega) hp
  change i%p = (i-p)%p
  exact Nat.mod_eq_sub_mod (by omega)

def rep (d : ℕ) := if d < 16 then d else if d%4 = 1 then 17 else 19

private theorem predict (u v : List ℤ) {k l d p : ℕ}
    (hu : u.length + p ≤ 9) (hp : p = v.length) (hk : 56 ≤ k) (hl : 56 ≤ l)
    (he : k ≡ l [MOD p]) (hd : d = 0 ∨ (u.length = 1 ∧ p = 4 ∧ d%2 = 1 ∧ d < k))
    (j : ℕ) : delayed d (periodic u v) (k+j) =
               delayed (rep d) (periodic u v) (l+j) := by
  have e := he.add (Nat.ModEq.refl j)
  unfold delayed
  rw [stable u v (by omega) (by omega) hp e]
  rcases hd with h | ⟨h1,h4,ho,hlt⟩
  · simp [h, rep]
  have hmod : (k+j)%4 = (l+j)%4 := by rw [← h4]; exact e
  unfold rep
  split_ifs <;> try omega
  all_goals
    congr 1
    apply stable u v (by omega) (by omega) hp
    unfold Nat.ModEq
    rw [h4]
    omega

private theorem copyCorrection {U a R : Word} {p l k d : ℕ}
    (pred : ∀ j, delayed d U (k+j) = delayed (rep d) U (l+j))
    (hR : ∀ i < 16, delayed d R i = difference p (departure k d U a) i) :
    correction U p l (rep d) (fun j => a (k+j)) R := by
  intro i hi
  have h : delayed (rep d) R i = delayed d R i := by
    unfold delayed rep
    split_ifs <;> first | rfl | omega
  rw [h, hR i hi]
  simp only [departure, difference, pred]

theorem extend (h : Inputs) (k : ℕ) (a b : Word) (hk : 56 ≤ k)
    (ok : live (k+16) a b) (prev : good k a b) : good (k+1) a b := by
  obtain ⟨r, hr, d, hd, hpre⟩ := prev
  obtain ⟨m,W,G,hm,_,hmul,law,probe⟩ := h.cases r hr
  let l := 56 + (k-56)%m
  let t := (k-56)/m
  have hl : 56 ≤ l := Nat.le_add_right _ _
  have hu : l < 56+m := Nat.add_lt_add_left (Nat.mod_lt _ hm) 56
  have hkl : k = l + t*m := by
    unfold l t
    rw [Nat.mul_comm, Nat.add_assoc, Nat.mod_add_div]; omega
  have he : k ≡ l [MOD r.x.length] := by
    apply Nat.ModEq.of_dvd hmul
    rw [hkl]
    simp [Nat.ModEq, Nat.add_mod]
  obtain ⟨hp,hp8,hp',hu1,hu2⟩ := shape r hr
  obtain ⟨R, S, hR, hS, hn⟩ := exists_normal (p := r.x.length) (d := d) (k := k)
    (U := left r) (V := right r) (a := a) (b := b) hp hp8
    (constantTail _ _ rfl hu1) (constantTail _ _ hp' hu2)
    (fun i hi => (hpre i hi).1) (fun i hi => (hpre i hi).2)
  have eu : ∀ j, delayed d (left r) (k+j) = delayed (rep d) (left r) (l+j) := by
    apply predict _ _ hu1 rfl hk hl he
    rcases hd with h0 | ⟨h2,ho,hk'⟩
    · exact .inl h0
    · exact .inr ⟨(pairShape r h2).1, (pairShape r h2).2.2, ho, hk'⟩
  have ev : ∀ j, delayed d (right r) (k+j) = delayed (rep d) (right r) (l+j) := by
    apply predict _ _ hu2 hp' hk hl he
    rcases hd with h0 | ⟨h2,ho,hk'⟩
    · exact .inl h0
    · exact .inr ⟨(pairShape r h2).2.1, (pairShape r h2).2.2, ho, hk'⟩
  have hd' : rep d = 0 ∨ (r ∈ rows.take 2 ∧ rep d%2 = 1 ∧ rep d ≤ 19) := by
    rcases hd with h0 | ⟨h2,ho,_⟩
    · simp [h0, rep]
    · right
      refine ⟨h2, ?_⟩
      unfold rep
      split_ifs <;> omega
  have test := probe l (rep d) hl hu hd' (fun j => a (k+j)) (fun j => b (k+j)) R S
    (fun i hi => ok.1.2 _ (by omega)) (fun i hi => ok.2.1.2 _ (by omega))
    (copyCorrection eu hR) (copyCorrection ev hS)
  rcases test with ⟨ha,hb⟩ | ⟨hz,h2,ho,ha,hb⟩ | failed
  · refine ⟨r,hr,d,?_,?_⟩
    · rcases hd with h0 | ⟨h2,ho,hlt⟩
      · exact .inl h0
      · exact .inr ⟨h2,ho,by omega⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
      · subst i
        exact ⟨ha.trans (eu 0).symm, hb.trans (ev 0).symm⟩
      · exact hpre _ h
  · have hd0 : d = 0 := by unfold rep at hz; split_ifs at hz; omega
    subst d
    have h4 := (pairShape r h2).2.2
    have hmod : k%4 = l%4 := by rw [← h4]; exact he
    refine ⟨r, hr, k, .inr ⟨h2, by omega, by omega⟩, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
    · subst i
      have e1 : left r k = left r l := stable _ _ (by omega) (by omega) rfl he
      have e2 : right r k = right r l := stable _ _ (by omega) (by omega) hp' he
      change a k = delayed k (left r) k ∧ b k = delayed k (right r) k
      simp only [Nat.add_zero, delayed, Nat.sub_self, show 0 < l by omega,
        show 0 < k by omega, le_refl, and_self, ite_true, e1, e2] at ha hb ⊢
      exact ⟨ha,hb⟩
    · have hi' := hpre i h
      simpa [delayed, Nat.not_le.mpr h] using hi'
  · have fail := transport m W _ _ _ _ (guard G) law hl (Witness.start hl failed) t
    rw [← hkl] at fail
    exact (Normalized.no_plane _ _ _ _ _ _ _ hk ok hn fail).elim

theorem main_of_inputs (h : Inputs) : Claim := by
  intro n a hn hb ha he ht
  have pos := AltSign.sign n a ha he ht
  have blocks := (Inertia.schur n a hn ha he ht (Coprime.coprime n a hn ha he ht)).1
  by_cases low : n ≤ 70
  · exact ((h.short n a hn low hb ha he).resolve_left fun h => dead h (blocks n le_rfl)).not_gt pos
  have all (m : ℕ) (h₁ : 56 ≤ m) (h₂ : m ≤ n-15) : good m a (rev n a) := by
    induction m, h₁ using Nat.le_induction with
    | base =>
      have ok := blocks 71 (by omega)
      exact (h.initial _ _ ok.1 ok.2.1).resolve_left fun h => dead h ok
    | succ k hk ih => exact extend h k _ _ hk (blocks _ (by omega)) (ih (by omega))
  exact (Overlap.overlap n a (by omega) hb ha he (all _ (by omega) le_rfl)).not_gt pos

#print axioms main_of_inputs
end
end HJ.Cases
