import Star.Scan.Part00
import Star.Scan.Part01
import Star.Scan.Part02
import Star.Scan.Part03
import Star.Scan.Part04
import Star.Scan.Part05
import Star.Scan.Part06
import Star.Scan.Part07
import Star.Scan.Part08
import Star.Scan.Part09
import Star.Scan.Part10
import Star.Scan.Part11
import Star.Scan.Part12
import Star.Scan.Part13
import Star.Scan.Part14
import Star.Scan.Part15

namespace Spider
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/- The search with four arms. -/
scan_part 4 94 0 1
scan_join 4 94

/- The joins of the search with five arms, whose subtrees are in the sixteen parts. -/
scan_join 5 259

end Spider
