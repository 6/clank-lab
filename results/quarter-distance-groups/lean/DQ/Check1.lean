import DQ.Check

namespace DQ

theorem main1 : (allB 6 fun k => mainCk k 1) = true := by decide +kernel

end DQ
