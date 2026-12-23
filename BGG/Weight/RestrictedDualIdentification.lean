import BGG.Weight.RestrictedDualRealization
import BGG.Weight.RestrictedDualTranspose

/-! Identification of finite weight support with the stable transpose weight part. -/
noncomputable section
namespace BGG
namespace LieAntiInvolution
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable (τ : LieAntiInvolution K L) (H : LieSubalgebra K L) [LieRing.IsNilpotent H]
  (hτ : ∀ h : H, τ.toLinearMap h = h) (hM : WeightSemisimple K H M)

include hτ

/-- Extending a weight-space functional by zero produces a full-dual vector of the same weight. -/
theorem weightDualExtension_mem (χ : H →ₗ[K] K)
    (φ : Module.Dual K (LieModule.weightSpace M χ)) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    weightDualExtension hM χ φ ∈ LieModule.weightSpace (Module.Dual K M) χ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  rw [LieModule.mem_weightSpace]
  intro h
  apply linearMap_ext_weight hM
  intro ψ x
  change ⁅(h : L), weightDualExtension hM χ φ⁆ (x : M) =
    χ h * weightDualExtension hM χ φ (x : M)
  rw [dual_lie_apply, hτ h]
  have hx : ⁅(h : L),(x : M)⁆ = ψ h • (x : M) :=
    (LieModule.mem_weightSpace ψ x.val).mp x.property h
  rw [hx, map_smul]
  by_cases he : ψ = χ
  · subst ψ; rfl
  · simp [weightDualExtension, LinearMap.dualMap_apply, weightProjection_ne hM χ ψ he]

/-- Every full-dual ordinary weight vector is extension by zero of its restriction. -/
theorem weightDualExtension_restriction (χ : H →ₗ[K] K) (φ : Module.Dual K M) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    φ ∈ LieModule.weightSpace (Module.Dual K M) χ →
    weightDualExtension hM χ ((LieModule.weightSpace M χ).toSubmodule.subtype.dualMap φ) = φ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  intro hφ
  apply linearMap_ext_weight hM
  intro ψ x
  by_cases he : ψ = χ
  · subst ψ
    simp [weightDualExtension, LinearMap.dualMap_apply]
    rfl
  · have hz := τ.dual_weight_vanishes H hτ χ ψ (Ne.symm he) φ x x.property hφ
    simp [weightDualExtension, LinearMap.dualMap_apply, weightProjection_ne hM χ ψ he, hz]

/-- The canonical embedding has exactly the ordinary weight part as its range. -/
theorem restrictedDualToDual_range :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    LinearMap.range (restrictedDualToDual hM) = ordinaryWeightPart (V := Module.Dual K M) H := by
  classical
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have hw : (⊤ : Submodule K (RestrictedDual K H M)) ≤
        (ordinaryWeightPart (V := Module.Dual K M) H).comap (restrictedDualToDual hM) := by
      rw [← DFinsupp.iSup_range_lsingle]
      apply iSup_le
      intro χ
      rintro _ ⟨φ,rfl⟩
      change restrictedDualToDual hM (DFinsupp.single χ φ) ∈ ordinaryWeightPart (V := Module.Dual K M) H
      rw [restrictedDualToDual_single]
      exact (le_iSup (fun ψ : H →ₗ[K] K =>
        (LieModule.weightSpace (Module.Dual K M) ψ).toSubmodule) χ)
        (τ.weightDualExtension_mem H hτ hM χ φ)
    exact hw (by trivial)
  · apply iSup_le
    intro χ φ hφ
    refine ⟨DFinsupp.single χ ((LieModule.weightSpace M χ).toSubmodule.subtype.dualMap φ), ?_⟩
    rw [restrictedDualToDual_single]
    exact τ.weightDualExtension_restriction H hτ hM χ φ hφ

/-- Identification of the direct-sum restricted dual with the stable Lie-submodule realization. -/
def restrictedDualEquivWeightPart (hL : WeightSemisimple K H L) :
    RestrictedDual K H M ≃ₗ[K] τ.weightDualSubmodule (M := M) H hL := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  exact (LinearEquiv.ofInjective (restrictedDualToDual hM) (restrictedDualToDual_injective hM)).trans
    (LinearEquiv.ofEq _ _ (τ.restrictedDualToDual_range H hτ hM))

end LieAntiInvolution
end BGG



