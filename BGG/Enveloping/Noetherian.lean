import BGG.Enveloping.PBW.LeadingMultiplication
import BGG.Enveloping.LeadingNoetherian
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Finite-dimensional universal enveloping algebras are left Noetherian. -/
noncomputable section
namespace BGG
open Module
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- PBW leading terms imply Noetherianity for an explicitly given finite basis. -/
theorem enveloping_isNoetherianRing_of_basis {n : ℕ} (b : Basis (Fin n) K L) :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) :=
  Enveloping.LeadingNoetherian.isNoetherianRing_of_leading_shifts
    MonomialOrder.degLex (PBW.polynomialCoordinates b) (PBW.monomialLift b)
    (PBW.monomialLift_mul_degree b)
    (fun a x _ => PBW.monomialLift_mul_leadingCoeff b a x)

/-- The enveloping algebra of any finite-dimensional Lie algebra is left Noetherian.
No semisimplicity, characteristic-zero, or additional ring-theoretic hypothesis is needed. -/
theorem enveloping_isNoetherianRing [FiniteDimensional K L] :
    IsNoetherianRing (UniversalEnvelopingAlgebra K L) :=
  enveloping_isNoetherianRing_of_basis (Module.finBasis K L)

end BGG

