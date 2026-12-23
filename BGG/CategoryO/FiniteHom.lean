import BGG.Weight.ContragredientWeights
import BGG.CategoryO.ProjectiveTensor

/-! Finite internal Hom representations remain in category O. -/
noncomputable section
namespace BGG
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable {K L E M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]

/-- Evaluation is an actual U(g)-linear equivalence for diagonal dual-tensor
and commutator Hom actions. -/
def contragredientTensorHomEquiv [Module.Finite K E] :
    letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=E)
    letI := Contragredient.tower (K:=K) (L:=L) (M:=E)
    letI := Contragredient.comm (K:=K) (L:=L) (M:=E)
    letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=Module.Dual K E) (N:=M)
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
    Module.Dual K E ⊗[K] M ≃ₗ[UniversalEnvelopingAlgebra K L] (E →ₗ[K] M) := by
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=E)
  letI := Contragredient.tower (K:=K) (L:=L) (M:=E)
  letI := Contragredient.comm (K:=K) (L:=L) (M:=E)
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=Module.Dual K E) (N:=M)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=Module.Dual K E) (N:=M)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=Module.Dual K E) (N:=M)
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
  letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E) (M:=M)
  letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E) (M:=M)
  let f := envelopingMapOfIota (K:=K) (L:=L)
    (M:=Module.Dual K E ⊗[K] M) (N:=E →ₗ[K] M)
    (dualTensorHomEquiv K E M).toLinearMap (by
    intro x t
    apply LinearMap.ext
    intro e
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t s ht hs => simp only [smul_add, map_add, LinearMap.add_apply, ht, hs]
    | tmul φ m =>
      rw [tensorEnvelopingModule_iota_tmul]
      change (dualTensorHomEquiv K E M
        ((UniversalEnvelopingAlgebra.ι K x • φ) ⊗ₜ[K] m +
         φ ⊗ₜ[K] (UniversalEnvelopingAlgebra.ι K x • m))) e = _
      simp only [map_add, LinearMap.add_apply, dualTensorHomEquiv_tmul,
        Contragredient.iota_apply, internalHom_iota_apply,
        neg_smul]
      change -(φ (UniversalEnvelopingAlgebra.ι K x • e) • m) +
        φ e • (UniversalEnvelopingAlgebra.ι K x • m) =
        UniversalEnvelopingAlgebra.ι K x • (φ e • m) -
        φ (UniversalEnvelopingAlgebra.ι K x • e) • m
      rw [smul_comm (UniversalEnvelopingAlgebra.ι K x) (φ e)]
      abel)
  exact LinearEquiv.ofBijective f (dualTensorHomEquiv K E M).bijective

/-- A finite ordinary-weight tensor factor has its actual internal Hom in O. -/
theorem IsInCategoryO.internalHom_finite_weight (H P : LieSubalgebra K L)
    [LieRing.IsNilpotent H] [Module.Finite K E]
    (hE : letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=E)
      letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=E)
      WeightSemisimple K H E)
    (hM : IsInCategoryO K L H P M) :
    letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
    letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E) (M:=M)
    letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E) (M:=M)
    IsInCategoryO K L H P (E →ₗ[K] M) := by
  letI := Contragredient.envelopingModule (K:=K) (L:=L) (M:=E)
  letI := Contragredient.tower (K:=K) (L:=L) (M:=E)
  letI := Contragredient.comm (K:=K) (L:=L) (M:=E)
  have hd := Contragredient.weightSemisimple H hE
  have ht := hM.tensor_finite_weight (M:=Module.Dual K E) H P hd
  letI := tensorEnvelopingModule (K:=K) (L:=L) (M:=Module.Dual K E) (N:=M)
  letI := tensorEnvelopingModule_isScalarTower (K:=K) (L:=L) (M:=Module.Dual K E) (N:=M)
  letI := tensorEnvelopingModule_smulCommClass (K:=K) (L:=L) (M:=Module.Dual K E) (N:=M)
  letI := internalHomEnvelopingModule (K:=K) (L:=L) (E:=E) (M:=M)
  letI := internalHomEnvelopingModule_tower (K:=K) (L:=L) (E:=E) (M:=M)
  letI := internalHomEnvelopingModule_comm (K:=K) (L:=L) (E:=E) (M:=M)
  exact ht.of_surjective (contragredientTensorHomEquiv (K:=K) (L:=L) (E:=E) (M:=M)).toLinearMap
    (contragredientTensorHomEquiv (K:=K) (L:=L) (E:=E) (M:=M)).surjective
end BGG
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction



