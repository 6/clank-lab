import RankPhysical
import RankFuture
import RankFlow

namespace Traffic

theorem eternal : InfiniteClaim :=
  Forever.main_of_inputs ⟨Forever.initialRanks, Forever.future, Forever.join, Forever.realize⟩

end Traffic

#print axioms Traffic.eternal
