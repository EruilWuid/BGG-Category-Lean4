import BGG.Enveloping.Submodules
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The ordinary contragredient dual with its actual enveloping action.
This is distinct from the Cartan-fixing restricted dual used for category O. -/
noncomputable section
namespace BGG.Contragredient
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

@[reducible] def envelopingModule :
    Module (UniversalEnvelopingAlgebra K L) (Module.Dual K M) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  exact BGG.envelopingModule (LieModule.toEnd K L (Module.Dual K M))

theorem tower :
    letI := envelopingModule (K:=K) (L:=L) (M:=M)
    IsScalarTower K (UniversalEnvelopingAlgebra K L) (Module.Dual K M) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  exact envelopingModule_isScalarTower (LieModule.toEnd K L (Module.Dual K M))

theorem comm :
    letI := envelopingModule (K:=K) (L:=L) (M:=M)
    SMulCommClass (UniversalEnvelopingAlgebra K L) K (Module.Dual K M) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := envelopingModule (K:=K) (L:=L) (M:=M)
  exact (envelopingModule_smulCommClass (LieModule.toEnd K L (Module.Dual K M))).symm

theorem iota_apply (x : L) (φ : Module.Dual K M) (m : M) :
    letI := envelopingModule (K:=K) (L:=L) (M:=M)
    (UniversalEnvelopingAlgebra.ι K x • φ) m =
      -φ (UniversalEnvelopingAlgebra.ι K x • m) := by
  let := lieRingModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  let := lieModuleOfEnveloping (k:=K) (g:=L) (M:=M)
  letI := envelopingModule (K:=K) (L:=L) (M:=M)
  change (BGG.envelopingModule (LieModule.toEnd K L (Module.Dual K M))).smul
    (UniversalEnvelopingAlgebra.ι K x) φ m = _
  rw [envelopingModule_ι_smul]
  simpa only [LieModule.toEnd_apply_apply, lie_of_enveloping] using
    (Module.Dual.lie_apply (R:=K) (L:=L) (M:=M) (x:=x) (m:=m) φ)

end BGG.Contragredient
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction
