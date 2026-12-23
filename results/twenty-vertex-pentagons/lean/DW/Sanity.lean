import DW.Defs
/-! Small values, compared with (6.2) of the source. -/
namespace DW
example : tilingDet 1 0 = 1 := by decide +kernel
example : tilingDet 2 0 = 3 := by decide +kernel
example : tilingDet 2 1 = 4 := by decide +kernel
example : tilingDet 3 0 = 29 := by decide +kernel
example : tilingDet 3 1 = 56 := by decide +kernel
example : tilingDet 3 2 = 60 := by decide +kernel
example : iceCount 1 0 = 1 := by decide +kernel
example : iceCount 1 1 = 1 := by decide +kernel
end DW
