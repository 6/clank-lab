import Slice

/-! Replace the screen outside each triple by the existence of an
admissible completion. The final screen only needs three edits of slack. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset CutSum TripleLaw

variable {g : Grid} {Y : Prices g.m} {s : Params} {P : Fin g.m → Law ℕ}
variable {e : ℕ → Fin g.m} {n D : ℕ} {z : ℝ} {i j k : ℕ}

def apart {α : Type} (x y : α → ℕ) (u v w : α) :=
  ∀ a, a ≠ u → a ≠ v → a ≠ w → x a = y a

theorem apart_replace {m : ℕ} (x y : Fin m → ℕ) (u v w : Fin m) (a b c : ℕ) :
    apart (replace u v w x a b c) y u v w ↔ apart x y u v w := by
  constructor <;> intro h l hl hv hw <;>
    simpa only [replace_other x a b c hl hv hw] using h l hl hv hw

def Slack (P : Fin g.m → Law ℕ) (e : ℕ → Fin g.m) (n : ℕ)
    (small large : (Fin g.m → ℕ) → Prop) :=
  ∀ x y, (prod P).live x → (prod P).live y → small y →
    ∀ i j k, i < j → j < k → k < n → apart x y (e i) (e j) (e k) → large x

theorem sum_triples {ω : Type} (L : Law ω) (test : ω → Prop) (F : ω → Coeff) (n : ℕ) :
    L.avg (fun x => Law.flag (test x) * triples n (F x)) =
    triples n (fun i j k => L.avg (fun x => Law.flag (test x) * F x i j k)) := by
  simp only [triples, mul_sum]
  rw [L.linear (Ico 0 n) (fun i x =>
    ∑ j ∈ Ico (i+1) n, ∑ k ∈ Ico (j+1) n, Law.flag (test x) * F x i j k)]
  refine sum_congr rfl fun i _ => ?_
  rw [L.linear (Ico (i+1) n) (fun j x =>
    ∑ k ∈ Ico (j+1) n, Law.flag (test x) * F x i j k)]
  exact sum_congr rfl fun j _ =>
    L.linear (Ico (j+1) n) (fun k x => Law.flag (test x) * F x i j k)

theorem Slice.sum (d : Slice s P e D n z) (ht : Tests g Y)
    {small large light : (Fin g.m → ℕ) → Prop} (hs : Slack P e n small large)
    (hl : ∀ x, light x → ∀ j < n, s.p (x (e j)) ≤ s.U / 2) :
    (prod P).avg (fun x => Law.flag (small x) * s.prices Y e n x (s.row D z x)) ≤
    (prod P).avg (fun x => Law.flag (large x) *
      triples n (s.cost (x ∘ e) (light x) (s.payments Y e D z x))) := by
  simp_rw [← read_prices]
  rw [sum_triples _ _ (s.price Y e D z),
    sum_triples _ _ (fun x => s.cost (x ∘ e) (light x) (s.payments Y e D z x))]
  apply le_triples
  intro i j k hij hjk hk
  let outside := fun x => ∃ y, (prod P).live y ∧ small y ∧ apart x y (e i) (e j) (e k)
  apply d.compare ht small outside large light hij hjk hk
  · intro x hx h
    exact ⟨x, hx, h, fun _ _ _ _ => rfl⟩
  · rintro x hx ⟨y, hy, h, he⟩
    exact hs x y hx hy h i j k hij hjk hk he
  · intro x _ a b c
    simp only [outside, apart_replace]
  · exact fun x h => hl x h j (hjk.trans hk)

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.Slice.sum
