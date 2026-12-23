import BGG.CategoryO.HomFinite
import BGG.CategoryO.Abelian
import Mathlib.CategoryTheory.Linear.Basic

/-! Finite-dimensional Hom spaces for the actual bundled category O. -/
noncomputable section
namespace BGG
open CategoryTheory Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The ambient module category has finite Hom on objects satisfying O. -/
theorem categoryOProperty_hom_finite
    (M N : ModuleCat (UniversalEnvelopingAlgebra K L))
    (hM : categoryOProperty K L H (nPos H Δ) M)
    (hN : categoryOProperty K L H (nPos H Δ) N) :
    Module.Finite K (M ⟶ N) := by
  letI := IsInCategoryO.hom_finite H Δ hM hN
  exact Module.Finite.of_injective
    (ModuleCat.homLinearEquiv (S:=K) (M:=M) (N:=N)).toLinearMap
    (ModuleCat.homLinearEquiv (S:=K) (M:=M) (N:=N)).injective

/-- Finiteness is stated on the Hom type of the actual full subcategory. -/
theorem categoryO_hom_finite (M N : CategoryO K L H (nPos H Δ)) :
    Module.Finite K (M ⟶ N) := by
  letI := categoryOProperty_hom_finite H Δ M.obj N.obj M.property N.property
  exact Module.Finite.of_injective
    (InducedCategory.homLinearEquiv (R:=K) (X:=M) (Y:=N)).toLinearMap
    (InducedCategory.homLinearEquiv (R:=K) (X:=M) (Y:=N)).injective
end BGG
