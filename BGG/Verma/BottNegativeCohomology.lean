import BGG.Verma.BottNegativeExt
import BGG.Enveloping.TensorCohomology

/-! Bott's dimensions for ordinary negative-nilradical cohomology with dual coefficients. -/

noncomputable section

namespace BGG.Verma.BottNegativeCohomology

open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] CEAugmentation.freeTrivialModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (lam : H →ₗ[K] K) (hlam : DominantIntegral H Δ lam)

local notation "E" => (Functor.obj (BottNegativeResolution.restrictNegative H Δ)
  (ModuleCat.of (UniversalEnvelopingAlgebra K L) (SimpleQuotient H Δ lam)) :
  ModuleCat (UniversalEnvelopingAlgebra K (nNeg H Δ)))

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates on the actual cohomology quotient are indexed by the Weyl layer. -/
def coordinates (n : ℕ) : EnvelopingTensorCohomology.DualCohomology (K := K) (L := nNeg H Δ) E n ≃ₗ[K]
    (WeakBGGCanonicalBiproduct.Layer H Δ n → K) := by
  let b := Module.finBasis K (nNeg H Δ)
  exact (EnvelopingTensorCohomology.extAsCohomology E b n).symm.trans
    (BottNegativeExt.extCoordinates H Δ lam hlam n)

include hlam in
/-- The dimension is the number of Weyl group elements of the prescribed length. -/
theorem finrank_eq_card_layer (n : ℕ) :
    finrank K (EnvelopingTensorCohomology.DualCohomology (K := K) (L := nNeg H Δ) E n) =
      Nat.card (WeakBGGCanonicalBiproduct.Layer H Δ n) := by
  letI := Fintype.ofFinite (WeakBGGCanonicalBiproduct.Layer H Δ n)
  rw [(coordinates H Δ lam hlam n).finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end BGG.Verma.BottNegativeCohomology
