import BGG.Weight.HomogeneousMaps
import BGG.CategoryO.RestrictedDualWeights

/-! Selected weight projections from the full transpose dual to its restricted part. -/

noncomputable section

namespace BGG.LieAntiInvolution

open BGG.WeightHomogeneous

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  (τ : LieAntiInvolution K L) (H : LieSubalgebra K L) [LieRing.IsNilpotent H]
  (hτ : ∀ h : H, τ.toLinearMap h = h) (hM : WeightSemisimple K H M)
  (hL : WeightSemisimple K H L)

local notation "D" => Module.Dual K M
local notation "Dᵒ" => LieAntiInvolution.weightDualSubmodule (M := M) τ H hL

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Restrict a full-dual functional to one original weight and extend it by zero. -/
def restrictedProjection (μ : H →ₗ[K] K) : D →ₗ[K] Dᵒ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let Q := (projection hM μ).dualMap
  refine
    { toFun := fun f => ⟨Q f,?_⟩
      map_add' := fun f g => Subtype.ext (Q.map_add f g)
      map_smul' := fun r f => Subtype.ext (Q.map_smul r f) }
  exact (le_iSup (fun χ : H →ₗ[K] K => (LieModule.weightSpace D χ).toSubmodule) μ)
    (τ.weightDualExtension_mem H hτ hM μ ((LieModule.weightSpace M μ).toSubmodule.subtype.dualMap f))

/-- Evaluation is precomposition with the original weight projection. -/
@[simp] theorem restrictedProjection_apply (μ : H →ₗ[K] K) (f : D) (v : M) :
    (τ.restrictedProjection H hτ hM hL μ f).val v = f (projection hM μ v) := rfl

/-- The chosen projection really is homogeneous in the full transpose dual. -/
theorem restrictedProjection_weight (μ : H →ₗ[K] K) (f : D) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    (τ.restrictedProjection H hτ hM hL μ f).val ∈ LieModule.weightSpace D μ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  exact τ.weightDualExtension_mem H hτ hM μ ((LieModule.weightSpace M μ).toSubmodule.subtype.dualMap f)

/-- A full-dual vector already of the selected weight is fixed by the projection. -/
theorem restrictedProjection_of_weight (μ : H →ₗ[K] K) (f : D) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    f ∈ LieModule.weightSpace D μ → (τ.restrictedProjection H hτ hM hL μ f).val = f := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  intro hf
  exact τ.weightDualExtension_restriction H hτ hM μ f hf

/-- If the original transposed operator shifts by the negative root, the selected
projections shift by the root under the full and restricted dual actions. -/
theorem restrictedProjection_lie (α μ : H →ₗ[K] K) (x : L) (f : D)
    (hs : Shifts (-α) (LieModule.toEnd K L M (τ.toLinearMap x))) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    τ.restrictedProjection H hτ hM hL (α+μ) ⁅x,f⁆ =
      ⁅x,τ.restrictedProjection H hτ hM hL μ f⁆ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change ⁅x,f⁆ (projection hM (α+μ) v) =
    ⁅x,(τ.restrictedProjection H hτ hM hL μ f).val⁆ v
  rw [τ.dual_lie_apply,τ.dual_lie_apply,restrictedProjection_apply]
  have he := projection_comp_shift hM hM (-α) (α+μ) (LieModule.toEnd K L M (τ.toLinearMap x)) hs
  have hv := LinearMap.congr_fun he v
  simp only [LinearMap.comp_apply,neg_add_cancel_left] at hv
  exact congrArg f hv.symm

end BGG.LieAntiInvolution