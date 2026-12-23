import BGG.CategoryO.ProjectiveEnough
import BGG.CategoryO.Duality
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Enough injectives transported through the already constructed Chevalley duality. -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory Opposite BGG.Lie.RootTriangular LieAlgebra.IsKilling
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- Enough injectives in O, obtained from the actual projective construction
and the existing exact Chevalley restricted-dual equivalence. -/
theorem enoughInjectives : EnoughInjectives (BGG.CategoryO.{u,u,u} K L H (nPos H Δ)) := by
  letI := enoughProjectives H Δ
  exact (CategoryTheory.Equivalence.enoughInjectives_iff
    (CategoryODuality.chevalleyEquivalence H Δ)).mp inferInstance
end BGG.CategoryO
