import BGG.Enveloping.EquivariantPair

/-! Contraction of the first two factors with an equivariant bilinear
map. The intermediate input may be any submodule or any module with
a given map to the second tensor product. -/
set_option Elab.async false
noncomputable section
namespace BGG.EquivariantPair
open Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι" => UniversalEnvelopingAlgebra.ι K
variable
  {F : Type*} [AddCommGroup F] [Module K F] [Module (UniversalEnvelopingAlgebra K L) F]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) F] [SMulCommClass (UniversalEnvelopingAlgebra K L) K F]
  {E : Type*} [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  {D : Type*} [AddCommGroup D] [Module K D] [Module (UniversalEnvelopingAlgebra K L) D]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) D] [SMulCommClass (UniversalEnvelopingAlgebra K L) K D]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
attribute [local instance] tensorEnvelopingModule tensorEnvelopingModule_isScalarTower tensorEnvelopingModule_smulCommClass
variable
  {X : Type*} [AddCommGroup X] [Module K X] [Module (UniversalEnvelopingAlgebra K L) X]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) X] [SMulCommClass (UniversalEnvelopingAlgebra K L) K X]
  {Y : Type*} [AddCommGroup Y] [Module K Y] [Module (UniversalEnvelopingAlgebra K L) Y]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) Y] [SMulCommClass (UniversalEnvelopingAlgebra K L) K Y]
  (a : Pair K L F E D)

def linear (i : Y →ₗ[U] E ⊗[K] X) : F ⊗[K] Y →ₗ[K] D ⊗[K] X :=
  ((TensorProduct.lift a.apply).rTensor X).comp
    ((TensorProduct.assoc K F E X).symm.toLinearMap.comp ((i.restrictScalars K).lTensor F))

omit [SMulCommClass U K Y] in
theorem linear_tmul (i : Y →ₗ[U] E ⊗[K] X) (z : F) (y : Y) :
    linear a i (z ⊗ₜ[K] y) = (a.apply z).rTensor X (i y) := by
  suffices ∀ u : E ⊗[K] X,
      (TensorProduct.lift a.apply).rTensor X ((TensorProduct.assoc K F E X).symm (z ⊗ₜ[K] u)) =
        (a.apply z).rTensor X u from this _
  intro u
  induction u using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hu hv => rw [TensorProduct.tmul_add,map_add,map_add,map_add,hu,hv]

theorem right_covariance (z : F) (r : L) (u : E ⊗[K] X) :
    ι r • (a.apply z).rTensor X u =
      (a.apply (ι r • z)).rTensor X u + (a.apply z).rTensor X (ι r • u) := by
  induction u using TensorProduct.inductionOn with
  | tmul v x =>
    rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,tensorEnvelopingModule_iota_tmul,
      tensorEnvelopingModule_iota_tmul,map_add,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
      a.lie,TensorProduct.add_tmul,add_assoc]
  | add _ _ hu hv =>
    simp only [map_add,smul_add,hu,hv]
    abel

def contract (i : Y →ₗ[U] E ⊗[K] X) : F ⊗[K] Y →ₗ[U] D ⊗[K] X := by
  apply Induction.linearOfIota (linear a i)
  intro r u
  induction u using TensorProduct.inductionOn with
  | tmul z y =>
    rw [tensorEnvelopingModule_iota_tmul,map_add,linear_tmul,linear_tmul,linear_tmul,
      map_smul i,right_covariance]
  | add _ _ hu hv => rw [smul_add,map_add,map_add,smul_add,hu,hv]

theorem contract_apply (i : Y →ₗ[U] E ⊗[K] X) (z : F) (y : Y) :
    contract a i (z ⊗ₜ[K] y) = (a.apply z).rTensor X (i y) :=
  linear_tmul a i z y

theorem contract_pure (i : Y →ₗ[U] E ⊗[K] X) (z : F) (y : Y) (v : E) (x : X)
    (he : i y = v ⊗ₜ[K] x) : contract a i (z ⊗ₜ[K] y) = a.apply z v ⊗ₜ[K] x := by
  rw [contract_apply,he,LinearMap.rTensor_tmul]

variable
  {X' : Type*} [AddCommGroup X'] [Module K X'] [Module (UniversalEnvelopingAlgebra K L) X']
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) X'] [SMulCommClass (UniversalEnvelopingAlgebra K L) K X']
  {Y' : Type*} [AddCommGroup Y'] [Module K Y'] [Module (UniversalEnvelopingAlgebra K L) Y']
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) Y'] [SMulCommClass (UniversalEnvelopingAlgebra K L) K Y']

theorem contract_natural (i : Y →ₗ[U] E ⊗[K] X) (i' : Y' →ₗ[U] E ⊗[K] X')
    (f : X →ₗ[U] X') (g : Y →ₗ[U] Y')
    (h : ∀ y, i' (g y) = tensorEnvelopingMap (LinearMap.id (M:=E)) f (i y))
    (t : F ⊗[K] Y) :
    tensorEnvelopingMap (LinearMap.id (M:=D)) f (contract a i t) =
      contract a i' (tensorEnvelopingMap (LinearMap.id (M:=F)) g t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ht hu => rw [map_add,map_add,map_add,map_add,ht,hu]
  | tmul z y =>
    rw [contract_apply,tensorEnvelopingMap_tmul,contract_apply,LinearMap.id_apply,h]
    generalize i y = u
    induction u using TensorProduct.inductionOn with
    | add _ _ ht hu => rw [map_add,map_add,map_add,map_add,ht,hu]
    | tmul v x => rfl

end BGG.EquivariantPair
