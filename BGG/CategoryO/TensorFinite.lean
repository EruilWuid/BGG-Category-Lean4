import BGG.Enveloping.TensorFinite
import BGG.Weight.Tensor
import BGG.CategoryO.Basic

noncomputable section
namespace BGG
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction in
 theorem IsInCategoryO.tensor_finite_weight (H P : LieSubalgebra K L)
    [Module.Finite K M]
    (hM : letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
      letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
      WeightSemisimple K H M)
    (hN : IsInCategoryO K L H P N) :
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
    letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=M) (N:=N)
    letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=M) (N:=N)
    IsInCategoryO K L H P (M ⊗[K] N) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=N)
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=M) (N:=N)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=M) (N:=N)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=M) (N:=N)
  haveI := hN.1
  have hfg := tensorEnvelopingModule_finite (K:=K) (L:=L) (M:=M) (N:=N)
  unfold IsInCategoryO
  refine ⟨hfg, ?_, ?_⟩
  · convert hM.tensor hN.2.1 using 1
    congr 1
    exact envelopingModule_toEnd_restrict
  · convert LocallyFinite.tensor (fun m : M => (inferInstance : Module.Finite K (LieSubmodule.lieSpan K P ({m} : Set M)))) hN.2.2 using 1
    congr 1
    exact envelopingModule_toEnd_restrict
end BGG



