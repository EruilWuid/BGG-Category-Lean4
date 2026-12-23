import BGG.CategoryO.VermaEulerCharacter

/-! Delorme's finite character expansion in terms of native Ext. -/
noncomputable section
namespace BGG.VermaEulerExpansion
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open StandardFiltrationCriterion GrothendieckGroup
open scoped BigOperators ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
attribute [local instance] VermaHigherExtBounds.linkage_noetherian
  VermaHigherExtBounds.linkage_enoughProjectives VermaHigherExtBounds.linkage_hasExt

/-- The full Ext Euler coefficient uses the proved Verma projective-dimension bound. -/
def eulerCoefficient (μ : H →ₗ[K] K) (M : CharacterObject H Δ) : ℤ :=
  ExtEuler.eulerPrefix K (NativeVermaExtensions.vermaObj H Δ μ) (criterionObj H Δ M.isInO)
    ((VermaFiniteProjectiveDimension.upperFiber H Δ μ).ncard + 1)

/-- The Euler coefficient is the coordinate of the formal character in the Verma basis. -/
theorem eulerCoefficient_eq_repr (μ : H →ₗ[K] K) (M : CharacterObject H Δ) :
    eulerCoefficient H Δ μ M = (vermaCharacterBasis H Δ).repr M.character μ := by
  have h := (VermaEulerCharacter.verma_coordinate_eq_euler H Δ μ M).symm
  change eulerCoefficient H Δ μ M =
    (vermaCharacterBasis H Δ).repr ((characterEquiv H Δ) (classOf M)) μ at h
  simpa only [characterEquiv_classOf] using h

/-- Only finitely many highest weights have a nonzero Euler coefficient. -/
theorem finite_euler_support (M : CharacterObject H Δ) :
    {μ : H →ₗ[K] K | eulerCoefficient H Δ μ M ≠ 0}.Finite := by
  classical
  exact ((vermaCharacterBasis H Δ).repr M.character).support.finite_toSet.subset
    (fun μ hμ => Finsupp.mem_support_iff.mpr (by
      change eulerCoefficient H Δ μ M ≠ 0 at hμ
      rwa [eulerCoefficient_eq_repr H Δ] at hμ))

/-- Humphreys 6.14, as an actual finite equality in the formal character lattice. -/
theorem character_eq_euler_expansion (M : CharacterObject H Δ) :
    M.character = ∑ μ ∈ ((vermaCharacterBasis H Δ).repr M.character).support,
      eulerCoefficient H Δ μ M • vermaCharacterBasis H Δ μ := by
  classical
  have hs := ((vermaCharacterBasis H Δ).linearCombination_repr M.character).symm
  simpa only [eulerCoefficient_eq_repr, Finsupp.linearCombination_apply, Finsupp.sum] using hs

end BGG.VermaEulerExpansion
