import BGG.Enveloping.TensorAction
import BGG.Weight.FiniteBasis
import BGG.Weight.Contragredient
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Algebra.Lie.TensorProduct

/-! Ordinary finite weight decompositions and tensor-Hom equivariance for the
usual contragredient dual. -/
noncomputable section
namespace BGG
open scoped TensorProduct
variable {K H M N : Type*} [Field K] [LieRing H] [LieAlgebra K H]
  [AddCommGroup M] [Module K M] [LieRingModule H M] [LieModule K H M]
  [AddCommGroup N] [Module K N] [LieRingModule H N] [LieModule K H N]

/-- The ordinary contragredient negates the weights of a finite weight module. -/
theorem WeightSemisimple.dual [LieRing.IsNilpotent H] [Module.Finite K M]
    (hM : WeightSemisimple K H M) : WeightSemisimple K H (Module.Dual K M) := by
  classical
  obtain ⟨b, χ, hb⟩ := hM.exists_fin_weightBasis
  apply weightSemisimple_of_basis b.dualBasis (fun i => -χ i)
  intro i h
  apply LinearMap.ext
  intro m
  simp only [Module.Dual.lie_apply, Module.Basis.dualBasis_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
  rw [basis_repr_lie b χ hb]
  ring

/-- Evaluation identifies the dual tensor product with the actual commutator
Hom representation, equivariantly for the Lie action. -/
def dualTensorHomLieEquiv [Module.Finite K M] :
    Module.Dual K M ⊗[K] N ≃ₗ⁅K,H⁆ (M →ₗ[K] N) :=
  { dualTensorHomEquiv K M N with
    map_lie' := by
      intro h t
      change dualTensorHomEquiv K M N ⁅h,t⁆ = ⁅h,dualTensorHomEquiv K M N t⁆
      apply LinearMap.ext
      intro m
      induction t using TensorProduct.induction_on with
      | zero => rw [lie_zero (M:=Module.Dual K M ⊗[K] N)]; simp
      | add t s ht hs =>
          rw [lie_add (M:=Module.Dual K M ⊗[K] N)]
          simp only [map_add, LinearMap.add_apply, lie_add, ht, hs]
      | tmul φ n =>
        simp only [TensorProduct.LieModule.lie_tmul_right, map_add,
          LinearMap.add_apply, dualTensorHomEquiv_tmul,
          Module.Dual.lie_apply, LieHom.lie_apply, lie_smul, neg_smul]
        abel }

end BGG





namespace BGG.Contragredient
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

theorem weightSemisimple (H : LieSubalgebra K L) [LieRing.IsNilpotent H]
    [Module.Finite K M]
    (hM : letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
      letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
      WeightSemisimple K H M) :
    letI := envelopingModule (K:=K) (L:=L) (M:=M)
    letI := tower (K:=K) (L:=L) (M:=M)
    letI := comm (K:=K) (L:=L) (M:=M)
    letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=Module.Dual K M)
    letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=Module.Dual K M)
    WeightSemisimple K H (Module.Dual K M) := by
  letI := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := envelopingModule (K:=K) (L:=L) (M:=M)
  letI := tower (K:=K) (L:=L) (M:=M)
  letI := comm (K:=K) (L:=L) (M:=M)
  convert hM.dual using 1
  congr 1
  exact BGG.envelopingModule_toEnd_restrict
end BGG.Contragredient
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction

