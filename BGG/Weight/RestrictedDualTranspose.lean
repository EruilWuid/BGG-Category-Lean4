import BGG.Weight.RestrictedDualAction
import BGG.Weight.RestrictedDualStable

/-! The stable ordinary-weight part of the full transpose dual. The identification with the direct-sum realization is proved in
`RestrictedDualIdentification`. -/
noncomputable section
namespace BGG
namespace LieAntiInvolution
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- Actual stable Lie submodule inside the full transpose dual. -/
def weightDualSubmodule (τ : LieAntiInvolution K L) (H : LieSubalgebra K L)
    (hL : WeightSemisimple K H L) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    LieSubmodule K L (Module.Dual K M) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  exact ordinaryWeightLieSubmodule H hL

/-- Compatible enveloping action on the stable weight part. -/
@[instance_reducible] def weightDualEnvelopingModule (τ : LieAntiInvolution K L)
    (H : LieSubalgebra K L) (hL : WeightSemisimple K H L) :
    Module (UniversalEnvelopingAlgebra K L) (τ.weightDualSubmodule (M := M) H hL) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  exact envelopingModule (LieModule.toEnd K L (τ.weightDualSubmodule (M := M) H hL))

/-- Fixing H is precisely what preserves, rather than negates, dual weights:
a χ-weight functional vanishes on every different ordinary weight space. -/
theorem dual_weight_vanishes (τ : LieAntiInvolution K L) (H : LieSubalgebra K L)
    (hτ : ∀ h : H, τ.toLinearMap h = h) (χ ψ : H →ₗ[K] K) (hne : χ ≠ ψ)
    (φ : Module.Dual K M) (m : M)
    (hm : m ∈ LieModule.weightSpace M ψ) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    φ ∈ LieModule.weightSpace (Module.Dual K M) χ → φ m = 0 := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  intro hφ
  by_contra hn
  apply hne
  ext h
  have he := congrArg (fun f : Module.Dual K M => f m)
    ((LieModule.mem_weightSpace χ φ).mp hφ h)
  change ⁅(h : L),φ⁆ m = χ h * φ m at he
  rw [dual_lie_apply, hτ h] at he
  have hm' : ⁅(h : L),m⁆ = ψ h • m := (LieModule.mem_weightSpace ψ m).mp hm h
  rw [hm', map_smul] at he
  exact (mul_right_cancel₀ hn he).symm

end LieAntiInvolution
end BGG

