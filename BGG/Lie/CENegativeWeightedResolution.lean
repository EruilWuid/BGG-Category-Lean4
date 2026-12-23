import BGG.Lie.CENegativeCartan
import BGG.Enveloping.WeightedComplex

/-! Compatible weight data for the actual free negative Chevalley–Eilenberg chain complex. -/

noncomputable section

namespace BGG.CENegativeCartan

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular CEAugmentation
open scoped ModuleCat.Algebra TensorProduct

attribute [local instance] CENegativeCartan.envelopingLieRing CENegativeCartan.envelopingLieModule
  CENegativeCartan.nilradicalLieRing CENegativeCartan.nilradicalLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "C" => freeChainComplex (K := K) (L := nNeg H Δ)
local notation "U" => UniversalEnvelopingAlgebra K (nNeg H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The ordinary weights give the specified generator-shift data in every free CE term. -/
def freeTermWeights (n : ℕ) : EnvelopingWeightedComplex.Term (negativeRootBasis H Δ)
    (negativeRootWeight H Δ) (HomologicalComplex.X C n) where
  lieRing := by
    change LieRingModule H (U ⊗[K] (⋀[K]^n (nNeg H Δ)))
    infer_instance
  lie := by
    change LieModule K H (U ⊗[K] (⋀[K]^n (nNeg H Δ)))
    infer_instance
  semisimple := by
    change WeightSemisimple K H (U ⊗[K] (⋀[K]^n (nNeg H Δ)))
    exact chain_weightSemisimple H Δ n
  shifts := by
    intro i
    change WeightHomogeneous.Shifts (negativeRootWeight H Δ i)
      (EnvelopingHomogeneous.generator (U ⊗[K] (⋀[K]^n (nNeg H Δ))) (negativeRootBasis H Δ i))
    exact generator_shifts H Δ n i

/-- The free negative CE complex has weight-semisimple terms and weight-preserving differentials. -/
def freeWeights : EnvelopingWeightedComplex.Weights (negativeRootBasis H Δ)
    (negativeRootWeight H Δ) C where
  term := freeTermWeights H Δ
  differential i j := by
    apply EnvelopingWeightedComplex.preserves_of_lie
    intro h z
    by_cases hij : i = j+1
    · subst i
      rw [freeChainComplex_d]
      change freeBoundaryU j ⁅h, z⁆ = ⁅h, freeBoundaryU j z⁆
      simpa only [← freeBoundaryU_restrictScalars, LinearMap.restrictScalars_apply] using
        boundary_lie H Δ j h z
    · have hz : (C).d i j = 0 := (C).shape i j (by simpa only [ComplexShape.down_Rel, eq_comm] using hij)
      rw [hz]
      simp

end BGG.CENegativeCartan
