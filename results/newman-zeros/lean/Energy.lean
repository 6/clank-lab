import Reduction

namespace HJ.Bridge
noncomputable section

abbrev Vec := ℕ → ℝ
def pad (n : ℕ) (x : Vec) : Prop := ∀ i, n ≤ i → x i = 0

def low (A : Word) (x : Vec) (i : ℕ) : ℝ :=
  ∑ h ∈ Finset.range 9, (A h : ℝ) * x (i+h)

def high (k : ℕ) (R : Word) (x : Vec) (i : ℕ) : ℝ :=
  ∑ h ∈ Finset.range 16, (R h : ℝ) * x (i+k+h)

def term (k : ℕ) (A B R S : Word) (x : Vec) (i : ℕ) : ℝ :=
  (low A x i + high k R x i)^2 - (low B x i + high k S x i)^2

def energy (k : ℕ) (A B R S : Word) (x : Vec) : ℝ :=
  ∑ i ∈ Finset.range (k+16), term k A B R S x i

def split (k : ℕ) (A R : Word) : Word := fun i =>
  (if i < 9 then A i else 0) + if k ≤ i then R (i-k) else 0

def conv (u a : Word) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (i+1), u j * a (i-j)

def normal (k : ℕ) (a b A B R S : Word) : Prop :=
  ∃ u : Word, u 0 = 1 ∧ ∀ i < k+16,
    conv u a i = split k A R i ∧ conv u b i = split k B S i

def plane (k : ℕ) (A B R S : Word) : Prop :=
  ∃ F : (Fin 3 → ℝ) →ₗ[ℝ] Vec, Function.Injective F ∧
    ∀ v, pad (k+16) (F v) ∧ energy k A B R S (F v) ≤ 0

end
end HJ.Bridge
