import Defant1243.Reduction

namespace Defant1243

open Unique231 Unique231.Defant

#guard west [1,2,0] == [1,0,2]
#guard !(avoids231 [1,2,0])
#guard avoids231 [1,0,2]
#guard stackHeight [] == some 0
#guard stackHeight [1,0,2] == some 1
#guard stackHeight [0,1,2] == none

example : Inputs → Recurrences Defant1243.A Defant1243.B :=
  Inputs.physical_recurrences

end Defant1243
