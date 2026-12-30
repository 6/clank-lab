import Seed
namespace LV
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem extend {n : Nat} (a : ∀ i, i < n → batch i = true)
    (b : batch n = true) : ∀ i, i < n+1 → batch i = true := by
  intro i hi
  by_cases e : i = n
  · exact e ▸ b
  exact a i (by omega)

private theorem base : ∀ i, i < 0 → batch i = true := by simp

private theorem b0 : batch 0 = true := by decide +kernel
private theorem b1 : batch 1 = true := by decide +kernel
private theorem b2 : batch 2 = true := by decide +kernel
private theorem b3 : batch 3 = true := by decide +kernel
private theorem b4 : batch 4 = true := by decide +kernel
private theorem b5 : batch 5 = true := by decide +kernel
private theorem b6 : batch 6 = true := by decide +kernel
private theorem b7 : batch 7 = true := by decide +kernel
private theorem c7 : ∀ i, i < 8 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (base) b0) b1) b2) b3) b4) b5) b6) b7

private theorem b8 : batch 8 = true := by decide +kernel
private theorem b9 : batch 9 = true := by decide +kernel
private theorem b10 : batch 10 = true := by decide +kernel
private theorem b11 : batch 11 = true := by decide +kernel
private theorem b12 : batch 12 = true := by decide +kernel
private theorem b13 : batch 13 = true := by decide +kernel
private theorem b14 : batch 14 = true := by decide +kernel
private theorem b15 : batch 15 = true := by decide +kernel
private theorem c15 : ∀ i, i < 16 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c7) b8) b9) b10) b11) b12) b13) b14) b15

private theorem b16 : batch 16 = true := by decide +kernel
private theorem b17 : batch 17 = true := by decide +kernel
private theorem b18 : batch 18 = true := by decide +kernel
private theorem b19 : batch 19 = true := by decide +kernel
private theorem b20 : batch 20 = true := by decide +kernel
private theorem b21 : batch 21 = true := by decide +kernel
private theorem b22 : batch 22 = true := by decide +kernel
private theorem b23 : batch 23 = true := by decide +kernel
private theorem c23 : ∀ i, i < 24 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c15) b16) b17) b18) b19) b20) b21) b22) b23

private theorem b24 : batch 24 = true := by decide +kernel
private theorem b25 : batch 25 = true := by decide +kernel
private theorem b26 : batch 26 = true := by decide +kernel
private theorem b27 : batch 27 = true := by decide +kernel
private theorem b28 : batch 28 = true := by decide +kernel
private theorem b29 : batch 29 = true := by decide +kernel
private theorem b30 : batch 30 = true := by decide +kernel
private theorem b31 : batch 31 = true := by decide +kernel
private theorem c31 : ∀ i, i < 32 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c23) b24) b25) b26) b27) b28) b29) b30) b31

private theorem b32 : batch 32 = true := by decide +kernel
private theorem b33 : batch 33 = true := by decide +kernel
private theorem b34 : batch 34 = true := by decide +kernel
private theorem b35 : batch 35 = true := by decide +kernel
private theorem b36 : batch 36 = true := by decide +kernel
private theorem b37 : batch 37 = true := by decide +kernel
private theorem b38 : batch 38 = true := by decide +kernel
private theorem b39 : batch 39 = true := by decide +kernel
private theorem c39 : ∀ i, i < 40 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c31) b32) b33) b34) b35) b36) b37) b38) b39

private theorem b40 : batch 40 = true := by decide +kernel
private theorem b41 : batch 41 = true := by decide +kernel
private theorem b42 : batch 42 = true := by decide +kernel
private theorem b43 : batch 43 = true := by decide +kernel
private theorem b44 : batch 44 = true := by decide +kernel
private theorem b45 : batch 45 = true := by decide +kernel
private theorem b46 : batch 46 = true := by decide +kernel
private theorem b47 : batch 47 = true := by decide +kernel
private theorem c47 : ∀ i, i < 48 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c39) b40) b41) b42) b43) b44) b45) b46) b47

private theorem b48 : batch 48 = true := by decide +kernel
private theorem b49 : batch 49 = true := by decide +kernel
private theorem b50 : batch 50 = true := by decide +kernel
private theorem b51 : batch 51 = true := by decide +kernel
private theorem b52 : batch 52 = true := by decide +kernel
private theorem b53 : batch 53 = true := by decide +kernel
private theorem b54 : batch 54 = true := by decide +kernel
private theorem b55 : batch 55 = true := by decide +kernel
private theorem c55 : ∀ i, i < 56 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c47) b48) b49) b50) b51) b52) b53) b54) b55

private theorem b56 : batch 56 = true := by decide +kernel
private theorem b57 : batch 57 = true := by decide +kernel
private theorem b58 : batch 58 = true := by decide +kernel
private theorem b59 : batch 59 = true := by decide +kernel
private theorem b60 : batch 60 = true := by decide +kernel
private theorem b61 : batch 61 = true := by decide +kernel
private theorem b62 : batch 62 = true := by decide +kernel
private theorem b63 : batch 63 = true := by decide +kernel
private theorem c63 : ∀ i, i < 64 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c55) b56) b57) b58) b59) b60) b61) b62) b63

private theorem b64 : batch 64 = true := by decide +kernel
private theorem b65 : batch 65 = true := by decide +kernel
private theorem b66 : batch 66 = true := by decide +kernel
private theorem b67 : batch 67 = true := by decide +kernel
private theorem b68 : batch 68 = true := by decide +kernel
private theorem b69 : batch 69 = true := by decide +kernel
private theorem b70 : batch 70 = true := by decide +kernel
private theorem b71 : batch 71 = true := by decide +kernel
private theorem c71 : ∀ i, i < 72 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c63) b64) b65) b66) b67) b68) b69) b70) b71

private theorem b72 : batch 72 = true := by decide +kernel
private theorem b73 : batch 73 = true := by decide +kernel
private theorem b74 : batch 74 = true := by decide +kernel
private theorem b75 : batch 75 = true := by decide +kernel
private theorem b76 : batch 76 = true := by decide +kernel
private theorem b77 : batch 77 = true := by decide +kernel
private theorem b78 : batch 78 = true := by decide +kernel
private theorem b79 : batch 79 = true := by decide +kernel
private theorem c79 : ∀ i, i < 80 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c71) b72) b73) b74) b75) b76) b77) b78) b79

private theorem b80 : batch 80 = true := by decide +kernel
private theorem b81 : batch 81 = true := by decide +kernel
private theorem b82 : batch 82 = true := by decide +kernel
private theorem b83 : batch 83 = true := by decide +kernel
private theorem b84 : batch 84 = true := by decide +kernel
private theorem b85 : batch 85 = true := by decide +kernel
private theorem b86 : batch 86 = true := by decide +kernel
private theorem b87 : batch 87 = true := by decide +kernel
private theorem c87 : ∀ i, i < 88 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c79) b80) b81) b82) b83) b84) b85) b86) b87

private theorem b88 : batch 88 = true := by decide +kernel
private theorem b89 : batch 89 = true := by decide +kernel
private theorem b90 : batch 90 = true := by decide +kernel
private theorem b91 : batch 91 = true := by decide +kernel
private theorem b92 : batch 92 = true := by decide +kernel
private theorem b93 : batch 93 = true := by decide +kernel
private theorem b94 : batch 94 = true := by decide +kernel
private theorem b95 : batch 95 = true := by decide +kernel
private theorem c95 : ∀ i, i < 96 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c87) b88) b89) b90) b91) b92) b93) b94) b95

private theorem b96 : batch 96 = true := by decide +kernel
private theorem b97 : batch 97 = true := by decide +kernel
private theorem b98 : batch 98 = true := by decide +kernel
private theorem b99 : batch 99 = true := by decide +kernel
private theorem b100 : batch 100 = true := by decide +kernel
private theorem b101 : batch 101 = true := by decide +kernel
private theorem b102 : batch 102 = true := by decide +kernel
private theorem b103 : batch 103 = true := by decide +kernel
private theorem c103 : ∀ i, i < 104 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c95) b96) b97) b98) b99) b100) b101) b102) b103

private theorem b104 : batch 104 = true := by decide +kernel
private theorem b105 : batch 105 = true := by decide +kernel
private theorem b106 : batch 106 = true := by decide +kernel
private theorem b107 : batch 107 = true := by decide +kernel
private theorem b108 : batch 108 = true := by decide +kernel
private theorem b109 : batch 109 = true := by decide +kernel
private theorem b110 : batch 110 = true := by decide +kernel
private theorem b111 : batch 111 = true := by decide +kernel
private theorem c111 : ∀ i, i < 112 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c103) b104) b105) b106) b107) b108) b109) b110) b111

private theorem b112 : batch 112 = true := by decide +kernel
private theorem b113 : batch 113 = true := by decide +kernel
private theorem b114 : batch 114 = true := by decide +kernel
private theorem b115 : batch 115 = true := by decide +kernel
private theorem b116 : batch 116 = true := by decide +kernel
private theorem b117 : batch 117 = true := by decide +kernel
private theorem b118 : batch 118 = true := by decide +kernel
private theorem b119 : batch 119 = true := by decide +kernel
private theorem c119 : ∀ i, i < 120 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c111) b112) b113) b114) b115) b116) b117) b118) b119

private theorem b120 : batch 120 = true := by decide +kernel
private theorem b121 : batch 121 = true := by decide +kernel
private theorem b122 : batch 122 = true := by decide +kernel
private theorem b123 : batch 123 = true := by decide +kernel
private theorem b124 : batch 124 = true := by decide +kernel
private theorem b125 : batch 125 = true := by decide +kernel
private theorem b126 : batch 126 = true := by decide +kernel
private theorem b127 : batch 127 = true := by decide +kernel
private theorem c127 : ∀ i, i < 128 → batch i = true :=
  extend (extend (extend (extend (extend (extend (extend (extend (c119) b120) b121) b122) b123) b124) b125) b126) b127


theorem checked (s : Mask) : test s.val = true := by
  have h := c127 (s.val/32) (by omega)
  unfold batch at h
  have k := every_iff.mp h (s.val%32) (by omega)
  rw [show 32*(s.val/32)+s.val%32 = s.val by omega] at k
  exact k

#print axioms checked
end LV
