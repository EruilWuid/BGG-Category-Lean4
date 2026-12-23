import BGG.Weight.RationalAffineFixedWords
import BGG.Weight.AffineIntegralProjection

/-! The genuine root-lattice coset stabilizer equals the actual integral reflection group. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BGG.Weight
open Module LieAlgebra.IsKilling
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L]

/-- Every genuine root-coset stabilizer element is a product of actual integral root reflections. -/
theorem rootCosetStabilizer_le_integralReflectionGroup (ξ : H →ₗ[K] K) :
    rootCosetStabilizer H ξ ≤ integralReflectionGroup H ξ := by
  classical
  intro g hg
  obtain ⟨f,hf,hfix,hform⟩ := rootCosetStabilizer_affine_fixed_lift H ξ g hg
  have hf' : f ∈ BGG.RootAffine.group (rootSystem H) := by
    rw [← affineWeylGroup_eq_rootAffineGroup H]
    exact hf
  letI : Module ℚ (H →ₗ[K] K) := Module.compHom (H →ₗ[K] K) (algebraMap ℚ K)
  letI : Module ℚ H := Module.compHom H (algebraMap ℚ K)
  letI : Module.Finite ℚ ((rootSystem H).rootSpan ℚ) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (rootSystem H).root)
  letI : Module.Free ℚ ((rootSystem H).rootSpan ℚ) :=
    Module.Free.of_divisionRing ℚ ((rootSystem H).rootSpan ℚ)
  let b := Module.finBasis ℚ ((rootSystem H).rootSpan ℚ)
  obtain ⟨u,hu,huf⟩ := BGG.Weight.RationalRootBasis.exists_fixed_reflectionWord_of_fixed
    (rootSystem H) b ξ f hf' hfix
  apply integralReflectionGroup_mem_of_affineWord_lift H ξ g u hu
  intro x
  rw [huf]
  exact hform x

/-- The actual unshifted root-coset stabilizer is precisely its actual integral reflection group. -/
theorem integralReflectionGroup_eq_rootCosetStabilizer (ξ : H →ₗ[K] K) :
    integralReflectionGroup H ξ = rootCosetStabilizer H ξ :=
  le_antisymm (integralReflectionGroup_le_rootCosetStabilizer H ξ)
    (rootCosetStabilizer_le_integralReflectionGroup H ξ)

end BGG.Weight
