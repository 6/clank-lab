import SR.Run0
import SR.Run1
import SR.Run2
import SR.Run3
import SR.Run4
import SR.Run5
import SR.Run6
import SR.Run7
import SR.Main
namespace SR

theorem pick {lo n t : Nat} (h : checkFrom tab M lo n = true) (h1 : lo ≤ t) (h2 : t < lo + n) :
    checkNode tab.get M (tab.get t) = true := by
  have := allLt_iff h (t - lo) (by omega)
  rwa [show lo + (t - lo) = t by omega] at this

theorem all_checked (t : Nat) (h : t < 8055) : checkNode tab.get M (tab.get t) = true := by
  by_cases h63 : t < 4032
  · by_cases h31 : t < 1984
    · by_cases h15 : t < 960
      · by_cases h7 : t < 448
        · by_cases h3 : t < 192
          · by_cases h1 : t < 64
            · exact pick c0 (by omega) (by omega)
            · by_cases h2 : t < 128
              · exact pick c1 (by omega) (by omega)
              · exact pick c2 (by omega) (by omega)
          · by_cases h5 : t < 320
            · by_cases h4 : t < 256
              · exact pick c3 (by omega) (by omega)
              · exact pick c4 (by omega) (by omega)
            · by_cases h6 : t < 384
              · exact pick c5 (by omega) (by omega)
              · exact pick c6 (by omega) (by omega)
        · by_cases h11 : t < 704
          · by_cases h9 : t < 576
            · by_cases h8 : t < 512
              · exact pick c7 (by omega) (by omega)
              · exact pick c8 (by omega) (by omega)
            · by_cases h10 : t < 640
              · exact pick c9 (by omega) (by omega)
              · exact pick c10 (by omega) (by omega)
          · by_cases h13 : t < 832
            · by_cases h12 : t < 768
              · exact pick c11 (by omega) (by omega)
              · exact pick c12 (by omega) (by omega)
            · by_cases h14 : t < 896
              · exact pick c13 (by omega) (by omega)
              · exact pick c14 (by omega) (by omega)
      · by_cases h23 : t < 1472
        · by_cases h19 : t < 1216
          · by_cases h17 : t < 1088
            · by_cases h16 : t < 1024
              · exact pick c15 (by omega) (by omega)
              · exact pick c16 (by omega) (by omega)
            · by_cases h18 : t < 1152
              · exact pick c17 (by omega) (by omega)
              · exact pick c18 (by omega) (by omega)
          · by_cases h21 : t < 1344
            · by_cases h20 : t < 1280
              · exact pick c19 (by omega) (by omega)
              · exact pick c20 (by omega) (by omega)
            · by_cases h22 : t < 1408
              · exact pick c21 (by omega) (by omega)
              · exact pick c22 (by omega) (by omega)
        · by_cases h27 : t < 1728
          · by_cases h25 : t < 1600
            · by_cases h24 : t < 1536
              · exact pick c23 (by omega) (by omega)
              · exact pick c24 (by omega) (by omega)
            · by_cases h26 : t < 1664
              · exact pick c25 (by omega) (by omega)
              · exact pick c26 (by omega) (by omega)
          · by_cases h29 : t < 1856
            · by_cases h28 : t < 1792
              · exact pick c27 (by omega) (by omega)
              · exact pick c28 (by omega) (by omega)
            · by_cases h30 : t < 1920
              · exact pick c29 (by omega) (by omega)
              · exact pick c30 (by omega) (by omega)
    · by_cases h47 : t < 3008
      · by_cases h39 : t < 2496
        · by_cases h35 : t < 2240
          · by_cases h33 : t < 2112
            · by_cases h32 : t < 2048
              · exact pick c31 (by omega) (by omega)
              · exact pick c32 (by omega) (by omega)
            · by_cases h34 : t < 2176
              · exact pick c33 (by omega) (by omega)
              · exact pick c34 (by omega) (by omega)
          · by_cases h37 : t < 2368
            · by_cases h36 : t < 2304
              · exact pick c35 (by omega) (by omega)
              · exact pick c36 (by omega) (by omega)
            · by_cases h38 : t < 2432
              · exact pick c37 (by omega) (by omega)
              · exact pick c38 (by omega) (by omega)
        · by_cases h43 : t < 2752
          · by_cases h41 : t < 2624
            · by_cases h40 : t < 2560
              · exact pick c39 (by omega) (by omega)
              · exact pick c40 (by omega) (by omega)
            · by_cases h42 : t < 2688
              · exact pick c41 (by omega) (by omega)
              · exact pick c42 (by omega) (by omega)
          · by_cases h45 : t < 2880
            · by_cases h44 : t < 2816
              · exact pick c43 (by omega) (by omega)
              · exact pick c44 (by omega) (by omega)
            · by_cases h46 : t < 2944
              · exact pick c45 (by omega) (by omega)
              · exact pick c46 (by omega) (by omega)
      · by_cases h55 : t < 3520
        · by_cases h51 : t < 3264
          · by_cases h49 : t < 3136
            · by_cases h48 : t < 3072
              · exact pick c47 (by omega) (by omega)
              · exact pick c48 (by omega) (by omega)
            · by_cases h50 : t < 3200
              · exact pick c49 (by omega) (by omega)
              · exact pick c50 (by omega) (by omega)
          · by_cases h53 : t < 3392
            · by_cases h52 : t < 3328
              · exact pick c51 (by omega) (by omega)
              · exact pick c52 (by omega) (by omega)
            · by_cases h54 : t < 3456
              · exact pick c53 (by omega) (by omega)
              · exact pick c54 (by omega) (by omega)
        · by_cases h59 : t < 3776
          · by_cases h57 : t < 3648
            · by_cases h56 : t < 3584
              · exact pick c55 (by omega) (by omega)
              · exact pick c56 (by omega) (by omega)
            · by_cases h58 : t < 3712
              · exact pick c57 (by omega) (by omega)
              · exact pick c58 (by omega) (by omega)
          · by_cases h61 : t < 3904
            · by_cases h60 : t < 3840
              · exact pick c59 (by omega) (by omega)
              · exact pick c60 (by omega) (by omega)
            · by_cases h62 : t < 3968
              · exact pick c61 (by omega) (by omega)
              · exact pick c62 (by omega) (by omega)
  · by_cases h94 : t < 6016
    · by_cases h78 : t < 4992
      · by_cases h70 : t < 4480
        · by_cases h66 : t < 4224
          · by_cases h64 : t < 4096
            · exact pick c63 (by omega) (by omega)
            · by_cases h65 : t < 4160
              · exact pick c64 (by omega) (by omega)
              · exact pick c65 (by omega) (by omega)
          · by_cases h68 : t < 4352
            · by_cases h67 : t < 4288
              · exact pick c66 (by omega) (by omega)
              · exact pick c67 (by omega) (by omega)
            · by_cases h69 : t < 4416
              · exact pick c68 (by omega) (by omega)
              · exact pick c69 (by omega) (by omega)
        · by_cases h74 : t < 4736
          · by_cases h72 : t < 4608
            · by_cases h71 : t < 4544
              · exact pick c70 (by omega) (by omega)
              · exact pick c71 (by omega) (by omega)
            · by_cases h73 : t < 4672
              · exact pick c72 (by omega) (by omega)
              · exact pick c73 (by omega) (by omega)
          · by_cases h76 : t < 4864
            · by_cases h75 : t < 4800
              · exact pick c74 (by omega) (by omega)
              · exact pick c75 (by omega) (by omega)
            · by_cases h77 : t < 4928
              · exact pick c76 (by omega) (by omega)
              · exact pick c77 (by omega) (by omega)
      · by_cases h86 : t < 5504
        · by_cases h82 : t < 5248
          · by_cases h80 : t < 5120
            · by_cases h79 : t < 5056
              · exact pick c78 (by omega) (by omega)
              · exact pick c79 (by omega) (by omega)
            · by_cases h81 : t < 5184
              · exact pick c80 (by omega) (by omega)
              · exact pick c81 (by omega) (by omega)
          · by_cases h84 : t < 5376
            · by_cases h83 : t < 5312
              · exact pick c82 (by omega) (by omega)
              · exact pick c83 (by omega) (by omega)
            · by_cases h85 : t < 5440
              · exact pick c84 (by omega) (by omega)
              · exact pick c85 (by omega) (by omega)
        · by_cases h90 : t < 5760
          · by_cases h88 : t < 5632
            · by_cases h87 : t < 5568
              · exact pick c86 (by omega) (by omega)
              · exact pick c87 (by omega) (by omega)
            · by_cases h89 : t < 5696
              · exact pick c88 (by omega) (by omega)
              · exact pick c89 (by omega) (by omega)
          · by_cases h92 : t < 5888
            · by_cases h91 : t < 5824
              · exact pick c90 (by omega) (by omega)
              · exact pick c91 (by omega) (by omega)
            · by_cases h93 : t < 5952
              · exact pick c92 (by omega) (by omega)
              · exact pick c93 (by omega) (by omega)
    · by_cases h110 : t < 7040
      · by_cases h102 : t < 6528
        · by_cases h98 : t < 6272
          · by_cases h96 : t < 6144
            · by_cases h95 : t < 6080
              · exact pick c94 (by omega) (by omega)
              · exact pick c95 (by omega) (by omega)
            · by_cases h97 : t < 6208
              · exact pick c96 (by omega) (by omega)
              · exact pick c97 (by omega) (by omega)
          · by_cases h100 : t < 6400
            · by_cases h99 : t < 6336
              · exact pick c98 (by omega) (by omega)
              · exact pick c99 (by omega) (by omega)
            · by_cases h101 : t < 6464
              · exact pick c100 (by omega) (by omega)
              · exact pick c101 (by omega) (by omega)
        · by_cases h106 : t < 6784
          · by_cases h104 : t < 6656
            · by_cases h103 : t < 6592
              · exact pick c102 (by omega) (by omega)
              · exact pick c103 (by omega) (by omega)
            · by_cases h105 : t < 6720
              · exact pick c104 (by omega) (by omega)
              · exact pick c105 (by omega) (by omega)
          · by_cases h108 : t < 6912
            · by_cases h107 : t < 6848
              · exact pick c106 (by omega) (by omega)
              · exact pick c107 (by omega) (by omega)
            · by_cases h109 : t < 6976
              · exact pick c108 (by omega) (by omega)
              · exact pick c109 (by omega) (by omega)
      · by_cases h118 : t < 7552
        · by_cases h114 : t < 7296
          · by_cases h112 : t < 7168
            · by_cases h111 : t < 7104
              · exact pick c110 (by omega) (by omega)
              · exact pick c111 (by omega) (by omega)
            · by_cases h113 : t < 7232
              · exact pick c112 (by omega) (by omega)
              · exact pick c113 (by omega) (by omega)
          · by_cases h116 : t < 7424
            · by_cases h115 : t < 7360
              · exact pick c114 (by omega) (by omega)
              · exact pick c115 (by omega) (by omega)
            · by_cases h117 : t < 7488
              · exact pick c116 (by omega) (by omega)
              · exact pick c117 (by omega) (by omega)
        · by_cases h122 : t < 7808
          · by_cases h120 : t < 7680
            · by_cases h119 : t < 7616
              · exact pick c118 (by omega) (by omega)
              · exact pick c119 (by omega) (by omega)
            · by_cases h121 : t < 7744
              · exact pick c120 (by omega) (by omega)
              · exact pick c121 (by omega) (by omega)
          · by_cases h124 : t < 7936
            · by_cases h123 : t < 7872
              · exact pick c122 (by omega) (by omega)
              · exact pick c123 (by omega) (by omega)
            · by_cases h125 : t < 8000
              · exact pick c124 (by omega) (by omega)
              · exact pick c125 (by omega) (by omega)

theorem table : Table tab.get M := ⟨all_checked, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Main theorem, finite boards.** On the complete graph with `n > 4N` vertices Player 1 can't force
`K₆ − K₄` within `N` moves. So the number of moves she needs is unbounded. -/
theorem winning_time_unbounded (N n : Nat) (h : 4*N < n) : ¬ P1Wins (· < n) N start :=
  finite_board table N n h

/-- **Main theorem, infinite board.** Player 2 has a drawing strategy. -/
theorem infinite_draw : ∃ σ, Draws σ := ⟨_, infinite_board table⟩

end SR

#print axioms SR.winning_time_unbounded
#print axioms SR.infinite_draw
