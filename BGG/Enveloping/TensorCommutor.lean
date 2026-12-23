import BGG.Enveloping.TensorAction
import BGG.Verma.TensorIdentityUniversal

/-! The ordinary tensor flip for the actual diagonal enveloping actions. -/

noncomputable section

namespace BGG

open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

variable {K L M N : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

/-- The tensor flip preserves the diagonal enveloping action. -/
def tensorEnvelopingCommutor :
    letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
    letI := tensorEnvelopingModule (K := K) (L := L) (M := N) (N := M)
    M ⊗[K] N ≃ₗ[UniversalEnvelopingAlgebra K L] N ⊗[K] M := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule (K := K) (L := L) (M := N) (N := M)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := N) (N := M)
  let e := TensorProduct.comm K M N
  refine LinearEquiv.ofBijective (Induction.linearOfIota e.toLinearMap (fun h x => ?_)) e.bijective
  change e (UniversalEnvelopingAlgebra.ι K h • x) = UniversalEnvelopingAlgebra.ι K h • e x
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero,map_zero]
  | tmul m n =>
    rw [tensorEnvelopingModule_iota_tmul,map_add]
    simp only [e,TensorProduct.comm_tmul,tensorEnvelopingModule_iota_tmul]
    exact add_comm _ _
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]

theorem tensorEnvelopingCommutor_tmul :
    letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
    letI := tensorEnvelopingModule (K := K) (L := L) (M := N) (N := M)
    ∀ (m : M) (n : N), tensorEnvelopingCommutor (L := L) (m ⊗ₜ[K] n) = n ⊗ₜ[K] m :=
  fun _ _ => rfl

end BGG

attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
