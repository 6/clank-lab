import FlowTest

/- Rational budgets for parallel transport steps. -/
namespace Potts.FlowTest
open Cut Network SliceFinite
variable {ε : Type}

private theorem square_pos (x : Rat) : 0 ≤ x*x := by
  rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with h | h
  · exact Rat.mul_nonneg h h
  · have : 0 ≤ -x := by grind
    have := Rat.mul_nonneg this this
    grind

private theorem combine (es : List ε) (u v : ε → Rat) {B a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (hu : dot es u u ≤ B*a*a) (hv : dot es v v ≤ B*b*b) :
    dot es (fun e => u e+v e) (fun e => u e+v e) ≤ B*(a+b)*(a+b) := by
  let s := fun e => u e + v e
  have h : a*b*dot es s s ≤ (a+b)*b*dot es u u + (a+b)*a*dot es v v := by
    unfold dot
    change _ * total es _ ≤ _ * total es _ + _ * total es _
    rw [linear,linear,linear,add]
    apply monoSum
    intro e
    have := square_pos (b*u e-a*v e)
    unfold s
    grind
  have hp := Rat.le_of_lt ha
  have hq := Rat.le_of_lt hb
  have hh := Rat.add_nonneg hp hq
  have h₁ := Rat.mul_le_mul_of_nonneg_left hu (Rat.mul_nonneg hh hq)
  have h₂ := Rat.mul_le_mul_of_nonneg_left hv (Rat.mul_nonneg hh hp)
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos ha hb)
  change a*b*dot es s s ≤ _
  grind

structure Layer (ε : Type) where
  fee : Rat
  current : ε → Rat

def current (ls : List (Layer ε)) (e : ε) := total ls (fun l => l.current e)

theorem triangle (es : List ε) (ls : List (Layer ε)) (B : Rat)
    (h : ∀ l ∈ ls, 0 < l.fee ∧ dot es l.current l.current ≤ B*l.fee*l.fee) :
    (ls ≠ [] → 0 < total ls Layer.fee) ∧
    dot es (current ls) (current ls) ≤ B * total ls Layer.fee * total ls Layer.fee := by
  induction ls with
  | nil =>
    simp only [current,total,dot,List.map_nil,List.sum_nil,Rat.mul_zero]
    constructor
    · simp
    · clear h
      induction es <;> simp_all [List.sum_cons,Rat.zero_add]
  | cons l ls ih =>
    have ⟨ha,hu⟩ := h l (by simp)
    obtain ⟨hp,hk⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    by_cases he : ls = []
    · subst ls
      have single : current [l] = l.current := by funext e; simp [current,total,Rat.add_zero]
      simpa [single,total,Rat.add_zero] using And.intro ha hu
    · have hb := hp he
      change (_ → 0 < l.fee + total ls Layer.fee) ∧ _
      exact ⟨fun _ => by grind,combine es l.current (current ls) ha hb hu hk⟩

theorem transport_of_layers {d q N : Nat} {bs rs : List (V d)} {j : Fin q}
    (ls : List (Layer (Edge d)))
    (cost : total ls Layer.fee ≤ 1)
    (bound : ∀ l ∈ ls, 0 < l.fee ∧ dot (edges d N) l.current l.current ≤
      ↑(4*(bs.length * strength d)*strength d : Nat)*l.fee*l.fee)
    (balance : ∀ s, (rs.length : Rat) *
      (dot (edges d N) (current ls) (diff N (lamp j s)) + ↑(source N bs j s)) =
      ↑(bs.length * strength d * (2*d) * marksAt N rs j rs.length s : Nat)) :
    Transport N bs rs j := by
  refine ⟨current ls,?_,balance⟩
  let B : Rat := ↑(4*(bs.length * strength d)*strength d : Nat)
  obtain ⟨hp,hb⟩ := triangle (edges d N) ls B bound
  have h₀ : 0 ≤ total ls Layer.fee := by
    by_cases h : ls = []
    · subst ls; exact Rat.le_refl
    · exact Rat.le_of_lt (hp h)
  have hb₀ : 0 ≤ B := Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left cost hb₀
  have := Rat.mul_le_mul_of_nonneg_left cost (Rat.mul_nonneg hb₀ h₀)
  have hB : 5*B ≤ ↑(32*(bs.length*strength d)*strength d : Nat) := by
    unfold B
    rw [show (5 : Rat) = ↑(5 : Nat) from rfl,← Rat.natCast_mul,Rat.natCast_le_natCast,
        ← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  grind

#print axioms transport_of_layers
end Potts.FlowTest
