import BGG.Enveloping.BundledCoefficientRestriction
import BGG.Enveloping.CoefficientEnvelopingMaps
import BGG.Enveloping.TensorExact

/-! Tensoring a bundled coefficient representation with an ordinary representation is exact. -/

noncomputable section

namespace BGG.CoefficientEnveloping

open Module
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
attribute [local instance] coefficientTensorModule
attribute [local instance] bundledOrdinaryAction bundledOrdinaryTower bundledOrdinaryGroundCommutes
attribute [local instance] bundledOrdinaryCoeffCommutes bundledCoeffTower bundledGroundCoeffCommutes

universe u

variable {K L A E : Type u} [Field K] [LieRing L] [LieAlgebra K L]
  [CommRing A] [Algebra K A]
  [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => A ⊗[K] U

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 35000
set_option maxRecDepth 384

variable {M N P : ModuleCat.{u} (A ⊗[K] UniversalEnvelopingAlgebra K L)}

local instance bundledTensorModule (M : ModuleCat.{u} (A ⊗[K] UniversalEnvelopingAlgebra K L)) :
    Module T (M ⊗[K] E) :=
  tensorCoefficientEnvelopingModule (K := K) (L := L) (A := A) (M := M) (N := E)

/-- The actual diagonal tensor of an extended-equivariant map with the identity. -/
def bundledTensorMap (f : M →ₗ[T] N) : M ⊗[K] E →ₗ[T] N ⊗[K] E := by
  letI (D : ModuleCat.{u} T) : Module U (D ⊗[K] E) := tensorEnvelopingModule (K := K) (L := L)
  letI (D : ModuleCat.{u} T) : IsScalarTower K U (D ⊗[K] E) := tensorEnvelopingModule_isScalarTower
  letI (D : ModuleCat.{u} T) : IsScalarTower K A (D ⊗[K] E) := tensorCoefficientTower
  letI (D : ModuleCat.{u} T) : SMulCommClass U A (D ⊗[K] E) := tensorCoefficientCommutes
  let fA : M →ₗ[A] N := f.restrictScalars A
  let p := TensorProduct.AlgebraTensorModule.map fA (LinearMap.id : E →ₗ[K] E)
  let q := tensorEnvelopingMap (bundledOrdinaryMap f) (LinearMap.id : E →ₗ[U] E)
  have hp (x : M ⊗[K] E) : p x = q x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x e => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  exact CoefficientEnveloping.linearMap p (fun u x => by
    rw [hp,q.map_smul,← hp])

theorem bundledTensorMap_tmul (f : M →ₗ[T] N) (x : M) (e : E) :
    bundledTensorMap (E := E) f (x ⊗ₜ[K] e) = f x ⊗ₜ[K] e := rfl

theorem bundledTensorMap_injective (f : M →ₗ[T] N) (hf : Function.Injective f) :
    Function.Injective (bundledTensorMap (E := E) f) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := E) (f.restrictScalars K) hf

theorem bundledTensorMap_surjective (f : M →ₗ[T] N) (hf : Function.Surjective f) :
    Function.Surjective (bundledTensorMap (E := E) f) := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | tmul y e =>
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨x ⊗ₜ[K] e,bundledTensorMap_tmul f x e⟩
  | add x y hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add _ _ _⟩

theorem bundledTensorMap_exact (f : M →ₗ[T] N) (g : N →ₗ[T] P) (h : Function.Exact f g) :
    Function.Exact (bundledTensorMap (E := E) f) (bundledTensorMap (E := E) g) := by
  change Function.Exact ((f.restrictScalars K).rTensor E) ((g.restrictScalars K).rTensor E)
  exact Module.Flat.rTensor_exact E h

/-- Actual diagonal tensoring commutes with an extended-equivariant isomorphism. -/
def bundledTensorEquiv (f : M ≃ₗ[T] N) : M ⊗[K] E ≃ₗ[T] N ⊗[K] E :=
  LinearEquiv.ofBijective (bundledTensorMap f.toLinearMap)
    ⟨bundledTensorMap_injective (E := E) f.toLinearMap f.injective,
      bundledTensorMap_surjective (E := E) f.toLinearMap f.surjective⟩

attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

end BGG.CoefficientEnveloping
