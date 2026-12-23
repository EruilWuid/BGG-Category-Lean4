import BGG.Enveloping.Action
import Mathlib.RingTheory.TensorProduct.Maps

/-! Modules over the coefficient-extended enveloping algebra from commuting actions. -/

noncomputable section

namespace BGG.CoefficientEnveloping

open Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L A M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K A M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) A M]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => A ⊗[K] U

/-- Use the two commuting actions to make the same type an actual coefficient enveloping module. -/
def module : Module T M := by
  letI : SMulCommClass A U M := ⟨fun a u m => (smul_comm u a m).symm⟩
  exact TensorProduct.Algebra.module

theorem tmul_smul (a : A) (u : U) (x : M) :
    letI := module (K := K) (L := L) (A := A) (M := M)
    (a ⊗ₜ[K] u) • x = a • (u • x) := rfl

/-- The extended enveloping algebra action still commutes with the coefficient ring. -/
theorem coefficient_smul_comm (a : A) (t : T) (x : M) :
    letI := module (K := K) (L := L) (A := A) (M := M)
    t • (a • x) = a • (t • x) := by
  letI := module (K := K) (L := L) (A := A) (M := M)
  induction t using TensorProduct.induction_on with
  | zero => simp only [zero_smul,smul_zero]
  | tmul b u => rw [tmul_smul,tmul_smul,smul_comm u,smul_smul,smul_smul,mul_comm]
  | add t s ht hs => simp only [add_smul,ht,hs,smul_add]

end BGG.CoefficientEnveloping
