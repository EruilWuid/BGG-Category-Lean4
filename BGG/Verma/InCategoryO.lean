import BGG.Verma.Weights
import BGG.Verma.LocalFinite
import BGG.CategoryO.Basic

/-! The general Verma module satisfies all three defining conditions of category O. -/
noncomputable section
namespace BGG.Verma
open BGG.Lie.RootTriangular LieAlgebra.IsKilling
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) (μ : H →ₗ[K] K)

theorem isInCategoryO : IsInCategoryO K L H (nPos H Δ) (Space H Δ μ) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact weightSemisimple H Δ μ
  · exact HighestWeightQuotient.locallyFinite H (nPos H Δ) μ

end BGG.Verma
