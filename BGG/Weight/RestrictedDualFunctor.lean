import BGG.Weight.RestrictedDualIdentification

noncomputable section
namespace BGG
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]

/-- A Lie-module map intertwines the induced enveloping actions. -/
def lieHomEnvelopingMap (f : M →ₗ⁅K,L⁆ N) :
    letI := envelopingModule (LieModule.toEnd K L M)
    letI := envelopingModule (LieModule.toEnd K L N)
    M →ₗ[UniversalEnvelopingAlgebra K L] N := by
  letI := envelopingModule (LieModule.toEnd K L M)
  letI := envelopingModule (LieModule.toEnd K L N)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L M)
  letI := envelopingModule_isScalarTower (LieModule.toEnd K L N)
  refine { f.toLinearMap.toAddHom with map_smul' := ?_ }
  intro a m
  apply enveloping_induction (C := fun a => ∀ m, f (a • m) = a • f m) ?_ ?_ ?_ ?_ a m
  · intro r m; simp only [algebraMap_smul, map_smul]
  · intro x m
    change f ((envelopingModule _).smul _ _) = (envelopingModule _).smul _ _
    rw [envelopingModule_ι_smul, envelopingModule_ι_smul]
    exact f.map_lie x m
  · intro a b ha hb m; simp only [mul_smul, ha, hb]
  · intro a b ha hb m; simp only [add_smul, map_add, ha, hb]

namespace LieAntiInvolution
variable (τ : LieAntiInvolution K L)

/-- Pullback for the full transpose dual is a Lie-module homomorphism. -/
def transposeMap (f : M →ₗ⁅K,L⁆ N) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.dualLieRingModule (M := N)
    letI := τ.dualLieModule (M := N)
    Module.Dual K N →ₗ⁅K,L⁆ Module.Dual K M := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  letI := τ.dualLieRingModule (M := N)
  letI := τ.dualLieModule (M := N)
  refine { f.toLinearMap.dualMap with map_lie' := ?_ }
  intro x φ
  ext m
  change ⁅x,φ⁆ (f m) = ⁅x,f.toLinearMap.dualMap φ⁆ m
  simp only [dual_lie_apply, LinearMap.dualMap_apply]
  exact congrArg φ (f.map_lie (τ.toLinearMap x) m).symm

/-- Pullback preserves the actual stable ordinary-weight part. -/
def weightDualMap (H : LieSubalgebra K L) (hL : WeightSemisimple K H L)
    (f : M →ₗ⁅K,L⁆ N) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.dualLieRingModule (M := N)
    letI := τ.dualLieModule (M := N)
    τ.weightDualSubmodule (M := N) H hL →ₗ⁅K,L⁆ τ.weightDualSubmodule (M := M) H hL := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  letI := τ.dualLieRingModule (M := N)
  letI := τ.dualLieModule (M := N)
  apply LieModuleHom.codRestrict _ ((τ.transposeMap f).comp (τ.weightDualSubmodule (M := N) H hL).incl)
  intro φ
  have hw : ordinaryWeightPart (V := Module.Dual K N) H ≤
      (ordinaryWeightPart (V := Module.Dual K M) H).comap (τ.transposeMap f).toLinearMap := by
    apply iSup_le
    intro χ ψ hψ
    apply (le_iSup (fun χ : H →ₗ[K] K => (LieModule.weightSpace (Module.Dual K M) χ).toSubmodule) χ)
    change ψ ∈ LieModule.weightSpace (Module.Dual K N) χ at hψ
    change τ.transposeMap f ψ ∈ LieModule.weightSpace (Module.Dual K M) χ
    rw [LieModule.mem_weightSpace] at hψ ⊢
    intro h
    change ⁅(h : L),τ.transposeMap f ψ⁆ = χ h • τ.transposeMap f ψ
    rw [← (τ.transposeMap f).map_lie]
    change τ.transposeMap f ⁅h,ψ⁆ = _
    rw [hψ h, map_smul]
  exact hw φ.property

/-- The restricted transpose map is genuinely linear over the enveloping algebra. -/
def weightDualEnvelopingMap (H : LieSubalgebra K L) (hL : WeightSemisimple K H L)
    (f : M →ₗ⁅K,L⁆ N) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.dualLieRingModule (M := N)
    letI := τ.dualLieModule (M := N)
    letI := τ.weightDualEnvelopingModule (M := M) H hL
    letI := τ.weightDualEnvelopingModule (M := N) H hL
    τ.weightDualSubmodule (M := N) H hL →ₗ[UniversalEnvelopingAlgebra K L]
      τ.weightDualSubmodule (M := M) H hL := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  letI := τ.dualLieRingModule (M := N)
  letI := τ.dualLieModule (M := N)
  exact lieHomEnvelopingMap (τ.weightDualMap H hL f)





@[simp] theorem weightDualMap_id (H : LieSubalgebra K L) (hL : WeightSemisimple K H L) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    τ.weightDualMap H hL (LieModuleHom.id : M →ₗ⁅K,L⁆ M) = LieModuleHom.id := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  rfl

variable {P : Type*} [AddCommGroup P] [Module K P] [LieRingModule L P] [LieModule K L P]
@[simp] theorem weightDualMap_comp (H : LieSubalgebra K L) (hL : WeightSemisimple K H L)
    (f : M →ₗ⁅K,L⁆ N) (g : N →ₗ⁅K,L⁆ P) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    letI := τ.dualLieRingModule (M := N)
    letI := τ.dualLieModule (M := N)
    letI := τ.dualLieRingModule (M := P)
    letI := τ.dualLieModule (M := P)
    τ.weightDualMap H hL (g.comp f) = (τ.weightDualMap H hL f).comp (τ.weightDualMap H hL g) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  letI := τ.dualLieRingModule (M := N)
  letI := τ.dualLieModule (M := N)
  letI := τ.dualLieRingModule (M := P)
  letI := τ.dualLieModule (M := P)
  rfl
end LieAntiInvolution
end BGG
