import BGG.CategoryO.CentralHomEssential

/-! The central-character category is equivalent to finite-dimensional right modules. -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base) [IsAlgClosed K]

/-- Finite-dimensional modules with scalars restricted along the canonical algebra map. -/
def centralFiniteModuleProperty (μ : H →ₗ[K] K) :
    ObjectProperty (ModuleCat.{u} (End (centralGenerator H Δ μ))ᵐᵒᵖ) := fun M =>
  letI : Module K M := Module.compHom M (algebraMap K (End (centralGenerator H Δ μ))ᵐᵒᵖ)
  Module.Finite K M

abbrev CentralFiniteModules (μ : H →ₗ[K] K) :=
  (centralFiniteModuleProperty H Δ μ).FullSubcategory

/-- The actual Hom functor, with its target restricted to finite-dimensional modules. -/
def centralFiniteHomFunctor (μ : H →ₗ[K] K) :
    CentralCategory H Δ (Center.centralCharacter H Δ μ) ⥤ CentralFiniteModules H Δ μ :=
  (centralFiniteModuleProperty H Δ μ).lift
    (centralHomFunctor H Δ (Center.centralCharacter H Δ μ) (centralGenerator H Δ μ))
    (centralHomFunctor_obj_finite H Δ (Center.centralCharacter H Δ μ) (centralGenerator H Δ μ))

instance centralFiniteHom_full (μ : H →ₗ[K] K) : (centralFiniteHomFunctor H Δ μ).Full := by
  letI := centralGeneratorHom_full H Δ μ
  exact Functor.Full.of_comp_faithful_iso ((centralFiniteModuleProperty H Δ μ).liftCompιIso _ _)

instance centralFiniteHom_faithful (μ : H →ₗ[K] K) :
    (centralFiniteHomFunctor H Δ μ).Faithful := by
  letI := centralGeneratorHom_faithful H Δ μ
  exact Functor.Faithful.of_comp_iso ((centralFiniteModuleProperty H Δ μ).liftCompιIso _ _)

instance centralFiniteHom_essSurj (μ : H →ₗ[K] K) :
    (centralFiniteHomFunctor H Δ μ).EssSurj where
  mem_essImage M := by
    obtain ⟨X, ⟨e⟩⟩ := centralGeneratorHom_essSurj_finite H Δ μ M.obj M.property
    exact ⟨X, ⟨(centralFiniteModuleProperty H Δ μ).isoMk e⟩⟩

instance centralFiniteHom_isEquivalence (μ : H →ₗ[K] K) :
    (centralFiniteHomFunctor H Δ μ).IsEquivalence where

/-- Humphreys §3.13: the central-character category is a finite algebra module category. -/
def centralCategoryEquivalence (μ : H →ₗ[K] K) :
    CentralCategory H Δ (Center.centralCharacter H Δ μ) ≌ CentralFiniteModules H Δ μ :=
  (centralFiniteHomFunctor H Δ μ).asEquivalence

end BGG.CategoryO

