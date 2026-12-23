import BGG.Enveloping.TensorEquiv
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Left tensoring with a diagonal enveloping action preserves exactness over a field. -/
noncomputable section
namespace BGG
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule
  TensorProduct.leftDistribMulAction
variable {K L E M N P : Type*} [Field K] [LieRing L] [LieAlgebra K L]
-- All factors carry the specified actions over the enveloping algebra.
variable [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E] [IsScalarTower K (UniversalEnvelopingAlgebra K L) E] [SMulCommClass (UniversalEnvelopingAlgebra K L) K E]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M] [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] [SMulCommClass (UniversalEnvelopingAlgebra K L) K M]
  [AddCommGroup N] [Module K N] [Module (UniversalEnvelopingAlgebra K L) N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N] [SMulCommClass (UniversalEnvelopingAlgebra K L) K N]
  [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P] [IsScalarTower K (UniversalEnvelopingAlgebra K L) P] [SMulCommClass (UniversalEnvelopingAlgebra K L) K P]

/-- The actual maps between diagonal tensor modules preserve an exact pair. -/
theorem tensorEnvelopingMap_exact_left (f : M →ₗ[(UniversalEnvelopingAlgebra K L)] N) (g : N →ₗ[(UniversalEnvelopingAlgebra K L)] P)
    (h : Function.Exact f g) :
    Function.Exact (tensorEnvelopingMap (LinearMap.id (M := E)) f)
      (tensorEnvelopingMap (LinearMap.id (M := E)) g) := by
  change Function.Exact ((f.restrictScalars K).lTensor E) ((g.restrictScalars K).lTensor E)
  exact Module.Flat.lTensor_exact E h

/-- Left tensoring with the actual diagonal action preserves surjections. -/
theorem tensorEnvelopingMap_surjective_left (f : M →ₗ[(UniversalEnvelopingAlgebra K L)] N) (hf : Function.Surjective f) :
    Function.Surjective (tensorEnvelopingMap (LinearMap.id (M := E)) f) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y =>
    obtain ⟨m, hm⟩ := hf y
    exact ⟨x ⊗ₜ[K] m, by rw [tensorEnvelopingMap_tmul, LinearMap.id_apply, hm]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, by rw [map_add, ha, hb]⟩
end BGG
