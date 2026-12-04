import HomForestGeometry

open SimpleGraph SimpleGraph.Walk

namespace HomForestPath

variable {V : Type*} {G : SimpleGraph V}

theorem support_take_subset {a b : V} (q : G.Walk a b) (n : ℕ) :
    (q.take n).support ⊆ q.support := by
  induction q generalizing n with
  | nil => simp [Walk.take]
  | cons h q ih =>
    cases n with
    | zero => simp [Walk.take, support_cons]
    | succ n =>
      simpa only [Walk.take, support_cons] using List.cons_subset_cons _ (ih n)

theorem take_isPath {a b : V} (q : G.Walk a b) (hq : q.IsPath) (n : ℕ) :
    (q.take n).IsPath := by
  refine IsPath.mk' (hq.support_nodup.sublist ?_)
  clear hq
  induction q generalizing n with
  | nil => simp [Walk.take]
  | cons h q ih =>
    cases n with
    | zero => simp [Walk.take, support_cons]
    | succ n => simpa only [Walk.take, support_cons] using List.Sublist.cons_cons _ (ih n)

theorem take_length {a b : V} (q : G.Walk a b) (n : ℕ) :
    (q.take n).length = min n q.length := by
  induction q generalizing n with
  | nil => simp [Walk.take]
  | cons h q ih =>
    cases n with
    | zero => simp [Walk.take]
    | succ n => simp [Walk.take, ih, min_add_add_right]

theorem getVert_take {a b : V} (q : G.Walk a b) (n i : ℕ) :
    (q.take n).getVert i = q.getVert (min i n) := by
  induction q generalizing n i with
  | nil => simp [Walk.take]
  | cons h q ih =>
    cases n with
    | zero => simp [Walk.take]
    | succ n =>
      cases i with
      | zero => simp
      | succ i => simp [Walk.take, getVert_cons_succ, ih, min_add_add_right]

theorem first_good {a b : V} (q : G.Walk a b) (P : V → Prop)
    (hex : ∃ n, 0 < n ∧ n ≤ q.length ∧ P (q.getVert n)) :
    ∃ n, 0 < n ∧ n ≤ q.length ∧ P (q.getVert n) ∧
      ∀ i, 0 < i → i < n → ¬P (q.getVert i) := by
  classical
  let Q : ℕ → Prop := fun n => 0 < n ∧ n ≤ q.length ∧ P (q.getVert n)
  let n := Nat.find hex
  have hn : Q n := Nat.find_spec hex
  refine ⟨n,hn.1,hn.2.1,hn.2.2,?_⟩
  intro i hi hin hPi
  exact Nat.find_min hex hin ⟨hi, Nat.le_trans (Nat.le_of_lt hin) hn.2.1, hPi⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem diameter_snd_bounds (p : ℕ) (hG : G.IsAcyclic) (ht : HomPrune.Terminal p G)
    {a b : V} (q : G.Walk a b) (hq : q.IsPath) (hlen : 2 ≤ q.length)
    (hmax : ∀ x y (r : G.Walk x y), r.IsPath → r.length ≤ q.length) :
    2 ≤ G.degree q.snd ∧ G.degree q.snd ≤ p := by
  cases q with
  | nil => simp at hlen
  | cons hab q =>
    cases q with
    | nil => simp at hlen
    | cons hbc r =>
      exact HomForestGeometry.second_degree_bounds p hG ht hab hbc r hq hmax

theorem diameter_penultimate_bounds (p : ℕ) (hG : G.IsAcyclic) (ht : HomPrune.Terminal p G)
    {a b : V} (q : G.Walk a b) (hq : q.IsPath) (hlen : 2 ≤ q.length)
    (hmax : ∀ x y (r : G.Walk x y), r.IsPath → r.length ≤ q.length) :
    2 ≤ G.degree q.penultimate ∧ G.degree q.penultimate ≤ p := by
  have h := diameter_snd_bounds p hG ht q.reverse hq.reverse (by simpa using hlen)
      (by simpa only [length_reverse] using hmax)
  rw [SimpleGraph.Walk.snd_reverse] at h
  exact h

/-- A terminal forest with a diameter of length at least three contains
exactly the degree-residue path required by HomTree. -/
theorem degree_residue_path (p : ℕ) (hG : G.IsAcyclic) (ht : HomPrune.Terminal p G)
    {a b : V} (q : G.Walk a b) (hq : q.IsPath) (hlen : 3 ≤ q.length)
    (hmax : ∀ x y (r : G.Walk x y), r.IsPath → r.length ≤ q.length) :
    ∃ (x y : V) (r : G.Walk x y), r.IsPath ∧ 0 < r.length ∧
      G.degree x % p ≠ 1 ∧ G.degree y % p ≠ 1 ∧
      ∀ i, 0 < i → i < r.length → G.degree (r.getVert i) % p = 1 := by
  have hs := diameter_snd_bounds p hG ht q hq (by omega) hmax
  have ht' := diameter_penultimate_bounds p hG ht q hq (by omega) hmax
  have hsg := HomForestGeometry.degree_mod_ne_one hs.1 hs.2
  have htg := HomForestGeometry.degree_mod_ne_one ht'.1 ht'.2
  cases q with
  | nil => simp at hlen
  | cons hab r =>
    have hrlen : 2 ≤ r.length := by simp only [length_cons] at hlen; omega
    have hpeneq : (r.cons hab).penultimate = r.getVert (r.length - 1) := by
      simp only [penultimate, length_cons]
      rw [show r.length + 1 - 1 = (r.length - 1) + 1 by omega, getVert_cons_succ]
    rw [hpeneq] at htg
    obtain ⟨n,hn,hnb,hng,hni⟩ := first_good r
        (fun v => G.degree v % p ≠ 1) ⟨r.length-1,by omega,by omega,htg⟩
    refine ⟨_,_,r.take n, take_isPath r hq.of_cons n, ?_,?_,hng,?_⟩
    · rw [take_length,Nat.min_eq_left hnb]
      exact hn
    · rw [show (r.cons hab).snd = r.getVert 0 from rfl, SimpleGraph.Walk.getVert_zero] at hsg
      exact hsg
    · intro i hi hin
      rw [take_length,Nat.min_eq_left hnb] at hin
      rw [getVert_take,Nat.min_eq_left (Nat.le_of_lt hin)]
      exact not_not.mp (hni i hi hin)

#print axioms take_isPath
#print axioms degree_residue_path

end HomForestPath
