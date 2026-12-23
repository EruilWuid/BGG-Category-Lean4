import BGG.Enveloping.CoefficientTensorAction
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-! The two commuting actions on a bundled scalar-extended enveloping module. -/

noncomputable section

namespace BGG.CoefficientEnveloping

open Module
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K L A : Type u} [Field K] [LieRing L] [LieAlgebra K L]
  [CommRing A] [Algebra K A]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => A ⊗[K] U

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable (M : ModuleCat.{u} (A ⊗[K] UniversalEnvelopingAlgebra K L))

/-- Restrict the bundled coefficient representation to the ordinary enveloping algebra. -/
local instance bundledOrdinaryAction : Module U M :=
  Module.compHom M (Algebra.TensorProduct.includeRight : U →ₐ[K] T).toRingHom

theorem bundledOrdinaryAction_smul (u : U) (m : M) :
    u • m = ((1:A) ⊗ₜ[K] u) • m := rfl

local instance bundledOrdinaryTower : IsScalarTower K U M := by
  apply IsScalarTower.of_algebraMap_smul
  intro k m
  change (Algebra.TensorProduct.includeRight : U →ₐ[K] T) (algebraMap K U k) • m = k • m
  rw [AlgHom.commutes,algebraMap_smul T]

local instance bundledOrdinaryGroundCommutes : SMulCommClass U K M := by
  constructor
  intro u k m
  rw [← algebraMap_smul U k m,← algebraMap_smul U k (u • m),smul_smul,smul_smul,
    Algebra.commutes k u]

local instance bundledOrdinaryCoeffCommutes : SMulCommClass U A M := by
  constructor
  intro u a m
  change ((1:A) ⊗ₜ[K] u) • (algebraMap A T a • m) =
    algebraMap A T a • (((1:A) ⊗ₜ[K] u) • m)
  rw [smul_smul,smul_smul,Algebra.commutes a ((1:A) ⊗ₜ[K] u)]

local instance bundledCoeffTower : IsScalarTower K A M := by
  apply IsScalarTower.of_algebraMap_smul
  intro k m
  change algebraMap A T (algebraMap K A k) • m = k • m
  rw [← IsScalarTower.algebraMap_apply K A T,algebraMap_smul T]

local instance bundledGroundCoeffCommutes : SMulCommClass K A M := by
  constructor
  intro k a m
  rw [← algebraMap_smul A k (a • m),← algebraMap_smul A k m,smul_smul,smul_smul,mul_comm]

/-- The two restricted actions recover the original action on pure tensors. -/
theorem bundled_tmul_smul (a : A) (u : U) (m : M) :
    (a ⊗ₜ[K] u) • m = a • (u • m) := by
  change (a ⊗ₜ[K] u) • m = algebraMap A T a • (((1:A) ⊗ₜ[K] u) • m)
  rw [smul_smul,Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

/-- A genuine extended-equivariant map restricts to an ordinary equivariant map. -/
def bundledOrdinaryMap {M N : ModuleCat.{u} (A ⊗[K] UniversalEnvelopingAlgebra K L)} (f : M →ₗ[T] N) :
    M →ₗ[U] N where
  toFun := f
  map_add' := f.map_add
  map_smul' u m := f.map_smul ((1:A) ⊗ₜ[K] u) m

end BGG.CoefficientEnveloping
