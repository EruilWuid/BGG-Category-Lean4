import BGG.CategoryO.DualityCharacter
import BGG.CategoryO.ProjectiveMultiplicity
import BGG.CategoryO.StandardFiltrationHomMultiplicity
import BGG.CategoryO.ProjectiveCoverFlags
import BGG.Lie.ChevalleyExistence

/-! BGG reciprocity for actual projective covers and actual Verma filtrations. -/
noncomputable section
namespace BGG.Reciprocity
open CategoryTheory LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

/-- The Hom-dimension proof with any actual Cartan-fixing anti-involution. -/
theorem projective_flag_multiplicity (τ : LieAntiInvolution K L)
    (hτ : ∀ h : H, τ.toLinearMap h = h) (ν μ : H →ₗ[K] K)
    (F : VermaFiltration (M:=(ProjectiveClassification.P H Δ ν).obj) H Δ) :
    (F.multiplicity μ : ℤ) =
      characterMultiplicity H Δ (NativeVermaExtensions.vermaObj H Δ μ).property ν := by
  let M := NativeVermaExtensions.vermaObj H Δ μ
  let D := HighestWeightDuality.dualVermaObj H Δ τ hτ μ
  have hf := StandardFiltration.finrank_hom_dualVerma_eq_multiplicity
    H Δ τ hτ (ProjectiveClassification.P H Δ ν) F μ
  have hp := ProjectiveMultiplicity.finrank_P_hom_eq_characterMultiplicity H Δ ν D
  have hc := CategoryODuality.characterMultiplicity_obj H Δ τ hτ M
  exact (congrArg (fun n : ℕ => (n:ℤ)) hf).symm.trans
    (hp.trans (congrArg (fun c => c ν) hc))

/-- BGG reciprocity, using the proved Chevalley anti-involution rather than
an extra mathematical hypothesis: [P(ν):M(μ)] = [M(μ):L(ν)]. -/
theorem bgg_reciprocity (ν μ : H →ₗ[K] K)
    (F : VermaFiltration (M:=(ProjectiveClassification.P H Δ ν).obj) H Δ) :
    (F.multiplicity μ : ℤ) =
      characterMultiplicity H Δ (NativeVermaExtensions.vermaObj H Δ μ).property ν :=
  projective_flag_multiplicity H Δ (Chevalley.rootAntiInvolution H Δ)
    (Chevalley.rootAntiInvolution_cartan H Δ) ν μ F

/-- The same equality with natural-number composition multiplicities. -/
theorem bgg_reciprocity_nat (ν μ : H →ₗ[K] K)
    (F : VermaFiltration (M:=(ProjectiveClassification.P H Δ ν).obj) H Δ) :
    F.multiplicity μ =
      (characterMultiplicity H Δ (NativeVermaExtensions.vermaObj H Δ μ).property ν).toNat := by
  exact_mod_cast congrArg Int.toNat (bgg_reciprocity H Δ ν μ F)

/-- Actual projective-cover flags exist and all their multiplicities satisfy BGG reciprocity. -/
theorem exists_reciprocal_projective_flag (ν : H →ₗ[K] K) :
    ∃ F : VermaFiltration (M:=(ProjectiveClassification.P H Δ ν).obj) H Δ,
      ∀ μ, (F.multiplicity μ : ℤ) =
        characterMultiplicity H Δ (NativeVermaExtensions.vermaObj H Δ μ).property ν := by
  obtain ⟨F⟩ := ProjectiveClassification.P_has_vermaFiltration H Δ ν
  exact ⟨F,fun μ => bgg_reciprocity H Δ ν μ F⟩
end BGG.Reciprocity
