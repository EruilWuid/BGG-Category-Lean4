import BGG.Lie.CartanRelativeCohomology

/-! Functoriality of actual Chevalley--Eilenberg cochains in their coefficients. -/

noncomputable section

namespace BGG.CEFreeCochains

open CEAugmentation CEFreeCohomology
open scoped TensorProduct

universe v

variable {K L M N : Type v} [Field K] [LieRing L] [LieAlgebra K L] [NeZero (2 : K)]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N] [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

local notation "U" => UniversalEnvelopingAlgebra K L

/-- Extending an ordinary cochain to the free term commutes with a coefficient map. -/
theorem extend_postcomp (n : ℕ) (f : M →ₗ[U] N) (g : (⋀[K]^n L) →ₗ[K] M) :
    extend ((f.restrictScalars K).comp g) = f.comp (extend g) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro u w
  simp only [extend_tmul,LinearMap.comp_apply,LinearMap.restrictScalars_apply,map_smul]

/-- Actual ordinary coboundary commutes with postcomposition on coefficients. -/
theorem coboundary_postcomp (n : ℕ) (f : M →ₗ[U] N) (g : (⋀[K]^n L) →ₗ[K] M) :
    coboundary n ((f.restrictScalars K).comp g) =
      (f.restrictScalars K).comp (coboundary n g) := by
  apply LinearMap.ext
  intro v
  change extend ((f.restrictScalars K).comp g) (freeBoundaryU n ((1:U) ⊗ₜ[K] v)) =
    f (extend g (freeBoundaryU n ((1:U) ⊗ₜ[K] v)))
  rw [extend_postcomp,LinearMap.comp_apply]

end BGG.CEFreeCochains

namespace BGG.Lie.CartanQuotient

open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RelativeWeightModules.envelopingLieRing RelativeWeightModules.envelopingLieModule

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

/-- An enveloping-linear coefficient map acts on actual relative cochains by postcomposition. -/
def relativeMap {M N : ModuleCat.{u} U} (f : M ⟶ N) (n : ℕ) :
    RelativeCochains (M := M) H n →ₗ[K] RelativeCochains (M := N) H n where
  toFun g := ((envelopingLinearMapToLie f.hom).restrictLie H).comp g
  map_add' g h := by apply LieModuleHom.ext; intro v; exact f.hom.map_add _ _
  map_smul' a g := by apply LieModuleHom.ext; intro v; exact (f.hom.restrictScalars K).map_smul _ _

theorem relativeMap_apply {M N : ModuleCat.{u} U} (f : M ⟶ N) (n : ℕ)
    (g : RelativeCochains (M := M) H n) (w : ⋀[K]^n (Space H)) :
    relativeMap H f n g w = f.hom (g w) := rfl

/-- The actual relative differential commutes with postcomposition. -/
theorem relativeDifferential_natural {M N : ModuleCat.{u} U} (f : M ⟶ N) (n : ℕ)
    (g : RelativeCochains (M := M) H n) :
    relativeDifferential H Δ n (relativeMap H f n g) =
      relativeMap H f (n+1) (relativeDifferential H Δ n g) := by
  apply LieModuleHom.ext
  intro w
  rw [relativeMap_apply]
  change differentialMap H Δ n (relativeMap H f n g) w = f.hom (differentialMap H Δ n g w)
  rw [differentialMap_apply,differentialMap_apply]
  change CEFreeCohomology.coboundary n ((f.hom.restrictScalars K).comp (pullback H n g))
    (exteriorPower.map (n+1) (rootSection H Δ) w) = _
  rw [CEFreeCochains.coboundary_postcomp,LinearMap.comp_apply]
  rfl

end BGG.Lie.CartanQuotient

