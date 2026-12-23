import BGG.Enveloping.CoefficientEnvelopingAction

/-! Intertwiners for the actual scalar-extended enveloping algebra. -/

noncomputable section

namespace BGG.CoefficientEnveloping

open Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L A M N : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K A M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) A M]
  [AddCommGroup N] [Module K N] [Module A N] [Module (UniversalEnvelopingAlgebra K L) N]
  [IsScalarTower K A N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
  [SMulCommClass (UniversalEnvelopingAlgebra K L) A N]

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "T" => A ⊗[K] U

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

/-- A map linear for the two original actions is linear for the extended enveloping action. -/
def linearMap (f : M →ₗ[A] N) (hf : ∀ u : U, ∀ x : M, f (u • x) = u • f x) :
    letI := module (K := K) (L := L) (A := A) (M := M)
    letI := module (K := K) (L := L) (A := A) (M := N)
    M →ₗ[T] N := by
  letI := module (K := K) (L := L) (A := A) (M := M)
  letI := module (K := K) (L := L) (A := A) (M := N)
  refine { f.toAddHom with map_smul' := ?_ }
  intro t x
  induction t using TensorProduct.induction_on with
  | zero =>
    change f ((0:T) • x) = (0:T) • f x
    rw [zero_smul,zero_smul,map_zero]
  | tmul a u =>
    change f ((a ⊗ₜ[K] u) • x) = (a ⊗ₜ[K] u) • f x
    rw [tmul_smul,tmul_smul,map_smul,hf]
  | add t u ht hu =>
    change f ((t+u) • x) = (t+u) • f x
    rw [add_smul,add_smul,map_add]
    exact congrArg₂ (·+·) ht hu

theorem linearMap_apply (f : M →ₗ[A] N) (hf : ∀ u : U, ∀ x : M, f (u • x) = u • f x) (x : M) :
    linearMap f hf x = f x := rfl

end BGG.CoefficientEnveloping
