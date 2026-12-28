import Assemble

/-!
A mixture of finite rising walks. All changes are executed, even when
their recorded weight is zero. No price or distance enters the choice.
-/
namespace Traffic.V2
noncomputable section
open Finset Curl

variable {m : ℕ} {g : Grid}

def excess (p q : Profile m) : ℝ :=
  (∑ i, max 0 (q i - p i)) / (m : ℝ)

lemma distance_excess {h : Profile g.m → ℝ} (hd : Distance g h)
    {p q : Profile g.m} (hp : g.has p) (hq : g.has q) : h q - h p ≤ excess p q := by
  apply hd.2 _ _ hp hq
  intro k _
  rw [stamp, stamp, ← sub_div, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  by_cases hi : i.val < k
  · simp [hi]
  · simp [hi]

theorem valid_bump {p : Profile g.m} {i : Fin g.m} {τ a : ℝ}
    (hp : g.has p) (hq : g.has (p + bump i τ)) (hτ : 0 < τ) (ha : 0 ≤ a) :
    Event.Valid g ⟨p, p + bump i τ, i, a⟩ := by
  refine ⟨hp, hq, ha, by simpa [bump] using hτ, ?_, ?_⟩
  · intro j hj
    simp [bump, hj]
  intro j
  have ht : 0 ≤ τ / g.m := div_nonneg hτ.le (Nat.cast_nonneg _)
  rcases lt_or_ge j i with hj | hj
  · left
    have h₁ : ¬ i.val < j.val := not_lt.mpr (Fin.le_def.mp hj.le)
    have h₂ : ¬ i.val < j.val+1 := not_lt.mpr (show j.val+1 ≤ i.val from hj)
    simp [stamp_bump, h₁, h₂, Event.served, not_le_of_gt hj]
  · right
    have h₂ : i.val < j.val+1 := Nat.lt_succ_of_le hj
    simp only [stamp_bump, add_sub_cancel_left, sub_zero, h₂, ite_true]
    refine ⟨?_, ht, by simp [Event.served, hj]⟩
    split
    · exact ht
    · exact le_rfl

structure Walk (g : Grid) where
  start : Profile g.m
  count : ℕ
  site : ℕ → Fin g.m
  step : ℕ → ℝ
  keep : ℕ → ℝ

namespace Walk
variable (T : Walk g)

def row (k : ℕ) : Profile g.m :=
  T.start + ∑ r ∈ range k, bump (T.site r) (T.step r)

lemma first : T.row 0 = T.start := by simp [row]

lemma next (r : ℕ) : T.row (r+1) = T.row r + bump (T.site r) (T.step r) := by
  simp [row, sum_range_succ, add_assoc]

structure Good : Prop where
  grid : ∀ k ≤ T.count, g.has (T.row k)
  pos : ∀ k < T.count, 0 < T.step k
  retained : ∀ k < T.count, T.keep k ∈ Set.Icc (0 : ℝ) 1

def event (a : ℝ) (r : ℕ) : Event g.m :=
  ⟨T.row r, T.row (r+1), T.site r, a * T.keep r⟩

theorem valid (ht : T.Good) {a : ℝ} (ha : 0 ≤ a) {r : ℕ} (hr : r < T.count) :
    Event.Valid g (T.event a r) := by
  have hq := ht.grid _ hr
  change g.has (T.row (r+1)) at hq
  rw [next] at hq
  unfold event
  rw [next]
  exact valid_bump (ht.grid _ hr.le) hq (ht.pos r hr)
    (mul_nonneg ha (ht.retained r hr).1)

def loss : ℝ :=
  g.s + excess (flat g.m g.s) T.start + excess (T.row T.count) (flat g.m 1) +
    ∑ r ∈ range T.count, (1 - T.keep r) * (T.step r / g.m)

def gain (h : Profile g.m → ℝ) : ℝ :=
  ∑ r ∈ range T.count, T.keep r * (h (T.row (r+1)) - h (T.row r))

theorem cover (ht : T.Good) {h : Profile g.m → ℝ} (hd : Distance g h) :
    h (flat g.m 1) ≤ T.loss + T.gain h := by
  have h₀ : g.has T.start := T.first ▸ ht.grid 0 (Nat.zero_le _)
  have hs := distance_excess hd (p := flat _ g.s) (fun _ => g.botMem) h₀
  have he := distance_excess hd (ht.grid _ le_rfl) (q := flat _ 1) (fun _ => g.topMem)
  have hgap : h (T.row T.count) - h T.start ≤
      (∑ r ∈ range T.count, (1 - T.keep r) * (T.step r / g.m)) + T.gain h := by
    rw [← T.first, ← sum_range_sub (fun r => h (T.row r)), gain, ← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    have hlt := mem_range.mp hr
    have hl : h (T.row (r+1)) - h (T.row r) ≤ T.step r / g.m := by
      apply hd.2 _ _ (ht.grid r hlt.le) (ht.grid (r+1) hlt)
      intro k _
      rw [next, stamp_bump, add_sub_cancel_left]
      split
      · exact le_rfl
      · exact div_nonneg (ht.pos r hlt).le (Nat.cast_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (ht.retained r hlt).2)
    linarith
  unfold loss
  linarith [hd.1]

def charge (P : Profile g.m → Profile g.m) (r : ℕ) : ℝ :=
  let i := T.site r
  T.keep r * (T.row (r+1) i * (P (T.row (r+1)) i - P (T.row r) i))

def future (P : Profile g.m → Profile g.m) (r : ℕ) : ℝ :=
  T.keep r * ∑ j, if T.site r < j then
    T.row r j * (P (T.row (r+1)) j - P (T.row r) j) else 0

theorem own_charge (P : Profile g.m → Profile g.m) (a : ℝ) (r : ℕ) :
    (T.event a r).own ⟨fun _ => 0, P⟩ = a * T.charge P r := by
  simp [event, Event.own, charge, mul_assoc]

theorem later_future (P : Profile g.m → Profile g.m) (a : ℝ) (r : ℕ) :
    (T.event a r).later ⟨fun _ => 0, P⟩ = a * T.future P r := by
  simp only [event, Event.later, future, mul_assoc]
  congr 2
  apply sum_congr rfl
  intro j _
  by_cases hj : T.site r < j
  · simp [hj, T.next, bump, (ne_of_lt hj).symm]
  · simp [hj]

end Walk

structure Mixture (g : Grid) where
  Ω : Type
  S : Finset Ω
  μ : Ω → ℝ
  prob : ∀ x ∈ S, 0 ≤ μ x
  mass : ∑ x ∈ S, μ x = 1
  T : Ω → Walk g
  good : ∀ x ∈ S, (T x).Good

namespace Mixture
variable (M : Mixture g)

def events (x : M.Ω) : List (Event g.m) :=
  (range (M.T x).count).toList.map ((M.T x).event (M.μ x))

abbrev sample : Sample := ⟨g, (M.S.toList.map M.events).flatten⟩

theorem valid : ∀ e ∈ M.sample.W, Event.Valid M.sample.g e := by
  intro e he
  change e ∈ (M.S.toList.map M.events).flatten at he
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hel
  have hs := mem_toList.mp hx
  exact (M.T x).valid (M.good x hs) (M.prob x hs) (mem_range.mp (mem_toList.mp hr))

theorem expand (f : Event g.m → ℝ) :
    (M.sample.W.map f).sum = ∑ x ∈ M.S, ∑ r ∈ range (M.T x).count,
      f ((M.T x).event (M.μ x) r) := by
  simp only [List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def, sum_map_toList, events]

def mean (F : Walk g → ℝ) := ∑ x ∈ M.S, M.μ x * F (M.T x)

theorem amount (h : Profile g.m → ℝ) :
    M.sample.amount h = M.mean (fun T => T.gain h) := by
  unfold Sample.amount
  rw [M.expand]
  simp only [mean, Walk.gain, Walk.event, mul_sum, mul_assoc]

theorem covers {ε : ℝ} (hcost : M.mean Walk.loss ≤ ε) : M.sample.Covers ε := by
  intro h hd
  rw [M.amount]
  have hsum : h (flat g.m 1) ≤ M.mean Walk.loss + M.mean (fun T => T.gain h) := by
    calc
      _ = ∑ x ∈ M.S, M.μ x * h (flat g.m 1) := by rw [← sum_mul, M.mass, one_mul]
      _ ≤ _ := by
        rw [mean, mean, ← sum_add_distrib]
        apply sum_le_sum
        intro x hx
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left ((M.T x).cover (M.good x hx) hd) (M.prob x hx)
  exact hsum.trans (add_le_add_left hcost _)

theorem own {ε : ℝ} (hcost : ∀ P, Charges g P →
    M.mean (fun T => ∑ r ∈ range T.count, T.charge P r) ≤ ε) : M.sample.Own ε := by
  intro P hp
  rw [M.expand]
  simpa only [Walk.own_charge, mean, mul_sum] using hcost P hp

theorem later {ε : ℝ} (hcost : ∀ P, Charges g P →
    M.mean (fun T => ∑ r ∈ range T.count, T.future P r) ≤ ε) : M.sample.Later ε := by
  intro P hp
  rw [M.expand]
  simpa only [Walk.later_future, mean, mul_sum] using hcost P hp

end Mixture

theorem of_mixtures (G : ℝ → Grid) (M : ∀ ε : ℝ, Mixture (G ε))
    (cover : ∀ ε, 0 < ε → (M ε).mean Walk.loss ≤ ε)
    (own : ∀ ε, 0 < ε → ∀ P, Charges (G ε) P →
      (M ε).mean (fun T => ∑ r ∈ range T.count, T.charge P r) ≤ ε)
    (later : ∀ ε, 0 < ε → ∀ P, Charges (G ε) P →
      (M ε).mean (fun T => ∑ r ∈ range T.count, T.future P r) ≤ ε)
    (realization : ∀ (N : Network) (m : ℕ), Phases N m → N.Equilibrium) :
    Claim :=
  finish (A := fun ε => (M ε).sample) (fun ε _ => (M ε).valid)
    (fun ε he => (M ε).covers (cover ε he))
    (fun ε he => (M ε).own (own ε he))
    (fun ε he => (M ε).later (later ε he)) realization

end
end Traffic.V2

#print axioms Traffic.V2.valid_bump
#print axioms Traffic.V2.Walk.valid
#print axioms Traffic.V2.Walk.cover
#print axioms Traffic.V2.Mixture.valid
#print axioms Traffic.V2.Mixture.expand
#print axioms Traffic.V2.Mixture.covers
#print axioms Traffic.V2.Mixture.own
#print axioms Traffic.V2.Mixture.later
#print axioms Traffic.V2.of_mixtures
