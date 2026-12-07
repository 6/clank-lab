import Even
import Rotation
import Spectrum

namespace Suleimanova

/-- The constructive form with centered eigenvectors. -/
theorem sharp_stochastic_trace_margins : Claim :=
  main_of_geometric_inputs prescribed_last_diagonal even_centered_induction

/-- All orders and both inclusive sufficient thresholds, together with the
obstructing odd-order lists, in ordinary characteristic-polynomial language. -/
theorem sharp_stochastic_spectrum : SpectralClaim :=
  claim_iff_spectralClaim.mp sharp_stochastic_trace_margins

#print axioms sharp_stochastic_trace_margins
#print axioms sharp_stochastic_spectrum

end Suleimanova
