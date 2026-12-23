import BGG.Enveloping.TensorAction
import BGG.Enveloping.CoefficientEnvelopingAction
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The diagonal tensor of a coefficient representation and an ordinary enveloping representation. -/

noncomputable section

namespace BGG.CoefficientEnveloping

open Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

variable {K L A M N : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K A M] [SMulCommClass K A M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) A M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) N] [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "V" => M ⊗[K] N

local instance coefficientTensorModule : Module A V := TensorProduct.leftModule

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- The diagonal action on the tensor commutes with the coefficient action on the first factor. -/
theorem tensorCoefficientCommutes :
    letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
    SMulCommClass U A V := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := M) (N := N)
  constructor
  intro u a z
  apply enveloping_induction (C := fun u => ∀ x : V, u • (a • x) = a • (u • x)) ?_ ?_ ?_ ?_ u z
  · intro r x
    rw [algebraMap_smul U,algebraMap_smul U]
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero]
    | tmul m n => simp only [TensorProduct.smul_tmul',smul_comm r a m]
    | add x y hx hy => simp only [smul_add,hx,hy]
  · intro h x
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero]
    | tmul m n =>
      rw [TensorProduct.smul_tmul',tensorEnvelopingModule_iota_tmul,tensorEnvelopingModule_iota_tmul,
        smul_add,TensorProduct.smul_tmul',TensorProduct.smul_tmul',smul_comm (UniversalEnvelopingAlgebra.ι K h) a m]
    | add x y hx hy => simp only [smul_add,hx,hy]
  · intro x y hx hy v
    rw [mul_smul,mul_smul,hy,hx]
  · intro x y hx hy v
    simp only [add_smul,hx,hy,smul_add]

/-- The coefficient tensor action agrees with its ground-field scalar action. -/
theorem tensorCoefficientTower : IsScalarTower K A V :=
  IsScalarTower.of_algebraMap_smul (fun r x => by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero]
    | tmul m n => simp only [TensorProduct.smul_tmul',algebraMap_smul A]
    | add x y hx hy => simp only [smul_add,hx,hy])

/-- Form the actual coefficient-extended enveloping action on the diagonal tensor. -/
def tensorCoefficientEnvelopingModule : Module (A ⊗[K] U) V := by
  letI := tensorEnvelopingModule (K := K) (L := L) (M := M) (N := N)
  letI := tensorEnvelopingModule_isScalarTower (K := K) (L := L) (M := M) (N := N)
  letI := tensorCoefficientCommutes (K := K) (L := L) (A := A) (M := M) (N := N)
  letI := tensorCoefficientTower (K := K) (A := A) (M := M) (N := N)
  exact module

end BGG.CoefficientEnveloping

attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
