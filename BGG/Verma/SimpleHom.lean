import BGG.Verma.SimpleCharacter

/-! Maps from a Verma module to a simple highest-weight module. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- A nonzero map to a simple highest-weight module forces equality of highest weights. -/
theorem eq_of_hom_simple_ne_zero (μ ν : H →ₗ[K] K)
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] SimpleQuotient H Δ ν)
    (hf : f ≠ 0) : μ = ν := by
  letI := simpleQuotient_isSimple H Δ ν
  have hs := LinearMap.surjective_of_ne_zero hf
  have hνμ := weight_le_highest_of_surjective H Δ μ f hs
    (simpleGenerator_weight H Δ ν) (simpleGenerator_ne_zero H Δ ν)
  have hgen : f (generator H Δ μ) ≠ 0 := by
    intro hz
    exact hf (HighestWeightQuotient.hom_ext H (nPos H Δ) μ hz)
  have hw (h : H) : UniversalEnvelopingAlgebra.ι K (h : L) • f (generator H Δ μ) =
      μ h • f (generator H Δ μ) := by
    rw [← map_smul, HighestWeightQuotient.cartan_generator]
    exact (f.restrictScalars K).map_smul _ _
  have hμν := weight_le_highest_of_surjective H Δ ν (maximalSubmodule H Δ ν).mkQ
    (maximalSubmodule H Δ ν).mkQ_surjective hw hgen
  exact weightLE_antisymm Δ.linearIndepOn_root hμν hνμ

/-- Verma-to-simple Hom vanishes for distinct highest weights. -/
theorem hom_simple_eq_zero_of_ne (μ ν : H →ₗ[K] K) (hne : μ ≠ ν)
    (f : Space H Δ μ →ₗ[UniversalEnvelopingAlgebra K L] SimpleQuotient H Δ ν) : f = 0 := by
  by_contra hf
  exact hne (eq_of_hom_simple_ne_zero H Δ μ ν f hf)

end BGG.Verma
