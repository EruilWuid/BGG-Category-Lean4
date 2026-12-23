import BGG.Enveloping.PBW.LeadingMultiplication
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! The domain consequence of PBW leading-term multiplication. -/
noncomputable section
namespace BGG
open Module
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Over a domain, a finite free Lie algebra has an enveloping algebra with no zero divisors. -/
theorem enveloping_noZeroDivisors_of_basis [NoZeroDivisors R] {n : ℕ}
    (b : Basis (Fin n) R L) : NoZeroDivisors (UniversalEnvelopingAlgebra R L) := by
  refine ⟨fun {x y} h => ?_⟩
  by_contra hn
  have hx : x ≠ 0 := fun hx => hn (Or.inl hx)
  have hy : y ≠ 0 := fun hy => hn (Or.inr hy)
  have hpx : PBW.polynomialCoordinates b x ≠ 0 := by simpa using hx
  have hpy : PBW.polynomialCoordinates b y ≠ 0 := by simpa using hy
  have hc := PBW.polynomialCoordinates_mul_leadingCoeff b x y
  rw [h, map_zero, MonomialOrder.leadingCoeff_zero] at hc
  exact mul_ne_zero (MonomialOrder.degLex.leadingCoeff_ne_zero_iff.mpr hpx)
    (MonomialOrder.degLex.leadingCoeff_ne_zero_iff.mpr hpy) hc.symm

/-- The enveloping algebra of a finite-dimensional Lie algebra has no zero divisors. -/
theorem enveloping_noZeroDivisors {K : Type*} [Field K] [LieAlgebra K L]
    [FiniteDimensional K L] : NoZeroDivisors (UniversalEnvelopingAlgebra K L) :=
  enveloping_noZeroDivisors_of_basis (Module.finBasis K L)

/-- The full domain statement for a finite free Lie algebra over a domain. -/
theorem enveloping_isDomain_of_basis [IsDomain R] {n : ℕ}
    (b : Basis (Fin n) R L) : IsDomain (UniversalEnvelopingAlgebra R L) := by
  let : NoZeroDivisors (UniversalEnvelopingAlgebra R L) :=
    enveloping_noZeroDivisors_of_basis b
  let : Nontrivial (UniversalEnvelopingAlgebra R L) :=
    (PBW.polynomialCoordinates b).symm.injective.nontrivial
  exact NoZeroDivisors.to_isDomain _

/-- Every finite-dimensional Lie algebra over a field has a domain as its enveloping algebra. -/
theorem enveloping_isDomain {K : Type*} [Field K] [LieAlgebra K L]
    [FiniteDimensional K L] : IsDomain (UniversalEnvelopingAlgebra K L) :=
  enveloping_isDomain_of_basis (Module.finBasis K L)
end BGG


