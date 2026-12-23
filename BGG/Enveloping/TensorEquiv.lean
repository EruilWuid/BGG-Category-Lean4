import BGG.Verma.TensorIdentityUniversal

/-! Actual diagonal enveloping-linear transport of tensor products. -/
noncomputable section
namespace BGG
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L M N P Q : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
  [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) P]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K P]
  [AddCommGroup Q] [Module K Q] [Module (UniversalEnvelopingAlgebra K L) Q]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) Q]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K Q]
local notation "UL" => UniversalEnvelopingAlgebra K L

/-- The ordinary tensor map respects the actual diagonal enveloping actions. -/
def tensorEnvelopingMap (f : M →ₗ[UL] P) (g : N →ₗ[UL] Q) :
    letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
    letI := tensorEnvelopingModule (K := K) (L := L) (M := P) (N := Q)
    M ⊗[K] N →ₗ[UL] P ⊗[K] Q := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule (K := K) (L := L) (M := P) (N := Q)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := P) (N := Q)
  apply Induction.linearOfIota (TensorProduct.map (f.restrictScalars K) (g.restrictScalars K))
  intro x t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  | tmul m n =>
    rw [tensorEnvelopingModule_iota_tmul]
    simp only [map_add, TensorProduct.map_tmul, LinearMap.restrictScalars_apply, map_smul]
    rw [tensorEnvelopingModule_iota_tmul]

@[simp] theorem tensorEnvelopingMap_tmul (f : M →ₗ[UL] P) (g : N →ₗ[UL] Q)
    (m : M) (n : N) :
    letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
    letI := tensorEnvelopingModule (K := K) (L := L) (M := P) (N := Q)
    tensorEnvelopingMap f g (m ⊗ₜ[K] n) = f m ⊗ₜ[K] g n := rfl

/-- Tensoring actual module equivalences gives an equivalence for diagonal U(g)-actions. -/
def tensorEnvelopingEquiv (f : M ≃ₗ[UL] P) (g : N ≃ₗ[UL] Q) :
    letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
    letI := tensorEnvelopingModule (K := K) (L := L) (M := P) (N := Q)
    M ⊗[K] N ≃ₗ[UL] P ⊗[K] Q := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule (K := K) (L := L) (M := P) (N := Q)
  apply LinearEquiv.ofLinearMap (tensorEnvelopingMap f.toLinearMap g.toLinearMap)
    (tensorEnvelopingMap f.symm.toLinearMap g.symm.toLinearMap)
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simpa only [LinearMap.comp_apply, map_add, LinearMap.id_apply] using congrArg₂ (· + ·) ha hb
    | tmul p q => simp
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simpa only [LinearMap.comp_apply, map_add, LinearMap.id_apply] using congrArg₂ (· + ·) ha hb
    | tmul m n => simp
end BGG
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
