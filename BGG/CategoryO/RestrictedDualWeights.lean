import BGG.Weight.RestrictedDualIdentification
import BGG.CategoryO.FiniteWeights

noncomputable section
namespace BGG.LieAntiInvolution
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable (τ : LieAntiInvolution K L) (H : LieSubalgebra K L) [LieRing.IsNilpotent H]
  (hτ : ∀ h : H, τ.toLinearMap h = h) (hM : WeightSemisimple K H M)
  (hL : WeightSemisimple K H L)

/-- The actual weight space of the stable transpose dual is the dual of the original weight space. -/
def weightDualWeightEquiv (χ : H →ₗ[K] K) :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    LieModule.weightSpace (τ.weightDualSubmodule (M := M) H hL) χ ≃ₗ[K]
      Module.Dual K (LieModule.weightSpace M χ) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  let ext (φ : Module.Dual K (LieModule.weightSpace M χ)) : W :=
    ⟨weightDualExtension hM χ φ, (le_iSup (fun ψ : H →ₗ[K] K =>
      (LieModule.weightSpace (Module.Dual K M) ψ).toSubmodule) χ)
      (τ.weightDualExtension_mem H hτ hM χ φ)⟩
  refine {
    toFun := fun φ => (LieModule.weightSpace M χ).toSubmodule.subtype.dualMap φ.val.val
    invFun := fun φ => ⟨ext φ, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  · rw [LieModule.mem_weightSpace]
    intro h
    apply Subtype.ext
    exact (LieModule.mem_weightSpace χ _).mp (τ.weightDualExtension_mem H hτ hM χ φ) h
  · intro φ
    apply Subtype.ext
    apply Subtype.ext
    apply τ.weightDualExtension_restriction H hτ hM χ
    rw [LieModule.mem_weightSpace]
    intro h
    exact congrArg Subtype.val ((LieModule.mem_weightSpace χ _).mp φ.property h)
  · intro φ
    ext x
    exact congrArg φ (weightProjection_same hM χ x)

include hτ hM in
/-- Finite-dimensional weight spaces are preserved by the actual transpose action. -/
theorem weightDualWeight_finite (χ : H →ₗ[K] K)
    [Module.Finite K (LieModule.weightSpace M χ)] :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    Module.Finite K (LieModule.weightSpace (τ.weightDualSubmodule (M := M) H hL) χ) := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  exact Module.Finite.equiv (τ.weightDualWeightEquiv H hτ hM hL χ).symm

include hτ hM in
/-- Equality of actual ordinary weight characters, with finite original weight spaces. -/
theorem weightDualWeight_character (χ : H →ₗ[K] K)
    [Module.Finite K (LieModule.weightSpace M χ)] :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    weightCharacter (M := τ.weightDualSubmodule (M := M) H hL) χ =
      weightCharacter (M := M) χ := by
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  exact (τ.weightDualWeightEquiv H hτ hM hL χ).finrank_eq.trans Subspace.dual_finrank_eq
/-- The stable ordinary weight part is itself an ordinary weight module. -/
theorem weightDual_weightSemisimple :
    letI := τ.dualLieRingModule (M := M)
    letI := τ.dualLieModule (M := M)
    WeightSemisimple K H (τ.weightDualSubmodule (M := M) H hL) := by
  classical
  letI := τ.dualLieRingModule (M := M)
  letI := τ.dualLieModule (M := M)
  let W := τ.weightDualSubmodule (M := M) H hL
  apply top_unique
  intro m _
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp m.property
  let v : (H →ₗ[K] K) → W := fun χ => ⟨f χ,
    (le_iSup (fun ψ : H →ₗ[K] K => (LieModule.weightSpace (Module.Dual K M) ψ).toSubmodule) χ) (hf χ)⟩
  have hv : ∀ χ : H →ₗ[K] K, v χ ∈ LieModule.weightSpace W χ := by
    intro χ
    rw [LieModule.mem_weightSpace]
    intro x
    apply Subtype.ext
    exact (LieModule.mem_weightSpace χ (f χ)).mp (hf χ) x
  have heq : ∑ χ ∈ f.support, v χ = m := by
    apply Subtype.ext
    change W.incl (∑ χ ∈ f.support, v χ) = m.val
    rw [map_sum]
    exact hsum
  rw [← heq]
  exact (⨆ χ : H →ₗ[K] K, LieModule.weightSpace W χ).sum_mem
    (fun χ _ => (le_iSup (fun ψ : H →ₗ[K] K => LieModule.weightSpace W ψ) χ) (hv χ))
end BGG.LieAntiInvolution

