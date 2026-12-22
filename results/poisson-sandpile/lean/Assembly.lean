import Connectivity
import Charges
import SweepRank

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}

structure Scales (d : Nat) where
  L : Nat → Int
  n : Nat → Int
  H : Nat → Int → Prop
  unit : ∀ j, 0 < n j
  pos : ∀ j, 0 < L j
  next : ∀ j, n (j+1) = n j * L j
  mono : ∀ j p, j ≤ p → ∀ u, H p u → H j u
  space : ∀ j p, j+1 ≤ p → Spaced (H p) (n j*L j)
  topSpace : ∀ r, 0 < r → Spaced (H r) (2*n r)
  S : ∀ j, Family d (Hits (n j) (H (j+1)))
  B : ∀ j, Family d (Hits (n j) (H (j+1)))
  shortS : ∀ j, ((S j).D:Int)+1 < L j
  shortB : ∀ j, ((B j).D:Int)+1 < L j
  gap : ∀ j, Separated (B j).B (((S j).D:Int)+2)
  base : ∀ x, ¬deferred (S 0) (B 0) x

namespace Scales
variable (g : Scales d)

def E (j : Nat) := deferred (g.S j) (g.B j)
def G := grid g.L g.n g.E g.H
def stage (j p : Nat) (hp : j+1 ≤ p) : Stage d :=
  ⟨g.L j,g.n j,g.pos j,g.unit j,g.H (j+1),g.H p,g.mono _ _ hp,
    g.space _ _ hp,g.S j,g.B j⟩

theorem sizes (j p : Nat) (hp : j+1 ≤ p) : (g.stage j p hp).Sizes :=
  ⟨g.shortS j,g.shortB j,g.gap j⟩

def addr : Nat → Site d → Site d
  | 0, y => y
  | j+1, y => g.G.parent j (addr j y)

theorem retain {U : Site d → Prop} (j : Nat) (x : Site d)
    (h : ∀ y, g.addr j y = x → (∀ k, k < j → ¬g.E k (g.addr k y)) → U y) :
    retained g.G U j x := by
  induction j generalizing x with
  | zero => exact h x rfl (by intros; omega)
  | succ j ih =>
    rw [retained]
    intro z hz ne
    apply ih z
    intro y hy avoids
    apply h y (by rw [addr,hy,hz])
    intro k hk
    by_cases e : k = j
    · rw [e,hy]; exact ne
    · exact avoids k (by omega)

def Tests (η : Site d → Int) (r : Nat) : Prop :=
  ∀ j, j < r → ∀ x, retained g.G (seed g.G η) (j+1) x ∨
    (g.stage j (j+1) (Nat.le_refl _)).Seeded x (retained g.G (seed g.G η) j)
      ((r-(j+1):Nat):Int)

theorem assemble {η : Site d → Int} {r : Nat} (hr : 0 < r) (room : r+9 ≤ d)
    (tests : g.Tests η r)
    (bound : ∀ j y, (∀ k, k < j → ¬g.E k (g.addr k y)) →
      Hierarchy.lower g.G η r j 0 y ∧ Hierarchy.lower g.G η r (j+1) 2 y) :
    Witness g.G η r := by
  refine ⟨g.base,fun x => g.retain r x (fun y _ h => (bound r y h).1),
    top_order _ _ _ _ r (g.unit r) (g.topSpace r hr) (Int.le_refl _),?_,
    fun j _ _ x => g.retain j x (fun y _ h => (bound j y h).2),
    fun j _ _ => return_order _ _ _ _ j r (by omega) (g.S j) (g.B j) rfl⟩
  intro j hj p hp δ hd x F hm
  rcases tests j hj x with ok|test
  · rw [retained] at ok
    exact ⟨fun _ => 0,fun y e ne => Or.inl (ok y e ne)⟩
  let v := g.stage j p hp
  let a := demand r δ j
  let seeds := retained g.G (seed g.G η) j
  have db : ∀ i, v.both x i → ∀ t, F (move x i t) := by
    intro i h
    apply hm.2
    change Hits (g.n (j+1)) (g.H p) (x i)
    rw [g.next]; exact h
  have q : (demand r δ (j+1):Int) ≤ weight (served F x) := hm.1
  have enough : a+7 ≤ d := by unfold a demand; split <;> omega
  have many : (a:Int) ≤ weight (served F x)+1 := by
    rcases hd with hj|hj <;> simp [a,demand,hj] at q ⊢ <;> omega
  have test' (h : weight (served F x) < a) : v.Seeded x seeds (weight (served F x)) := by
    have eq : weight (served F x) = ((r-(j+1):Nat):Int) := by
      rcases hd with he|he <;> simp [a,demand,he] at q h <;> omega
    rw [eq]; exact test
  have full := v.sweep_full x F _ enough (g.shortS j) (g.shortB j) seeds
    (v.final_valid x F seeds a) db many test' (v.connectivity (g.sizes j p hp) x _)
  obtain ⟨rank,h⟩ := v.rank_of_full x F seeds a full
  exact ⟨rank,fun y e ne => h y ⟨e,ne⟩⟩

#print axioms assemble
end Scales
end
end Sandpile.Lattice
