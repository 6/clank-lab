import TauExt.ExposureC
import TauExt.QuadrantC
import TauExt.TriangularC
import TauExt.ProductsC
import TauExt.CosetsC

namespace TauNewton

/-- A sum of `k` products with factors on lattice lines in two independent
directions has at most `4 * k` Newton vertices. -/
theorem claimC {K : Type*} [Field K] : ClaimC (K := K) :=
  InputsC.main_of_inputs {
    exposure := exposureC
    quadrant := quadrantC
    triangular := triangularC
    products := productsC
    cosets := cosetsC
  }

end TauNewton
