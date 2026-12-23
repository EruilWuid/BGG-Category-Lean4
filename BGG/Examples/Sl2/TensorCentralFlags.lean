import BGG.Examples.Sl2.FiniteCharacter
import BGG.Verma.DirectTensorFlag
import BGG.CategoryO.TranslationVermaFiltration
import BGG.CategoryO.TranslationHomological

/-! The actual projected flags of L(m) tensor M(0), as in the last question of §3.6. -/
set_option Elab.async false
noncomputable section
namespace BGG.Sl2
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "H" => diagonalSubalgebra
set_option maxHeartbeats 1150000
open LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped Classical
local notation "R" => rootSystem H
local notation "Δ" => standardBase
local notation "U" => Verma.U
local notation "w" => diagonalWeight
open BGG.Weight
local notation "dot" => Center.dotAction H Δ
local notation "s₁" => weylSimple H Δ simpleIndex
local notation "cc" => Center.centralCharacter H Δ
open CategoryTheory BGG.ProjectiveClassification
open scoped ModuleCat.Algebra
local notation "VM" => CategoryO.vermaObject H Δ
local notation "S" => NativeVermaExtensions.simpleObj H Δ
local notation "Pr" => ProjectiveClassification.P H Δ
local notation "DV" => HighestWeightDuality.dualVermaObj H Δ
  (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ)
variable (m : ℕ)
local notation "hiWt" => w (m : ℂ)
local notation "loWt" => w (-(m : ℂ)-2)
set_option backward.isDefEq.respectTransparency false
local notation "Lₘ" => BGG.Verma.SimpleQuotient H Δ (hiWt)
local notation "Eₘ" => Verma.FiniteSpace m
open BGG.TranslationFunctors BGG.CategoryO
open scoped TensorProduct
local notation "CharZ" => Subalgebra.center ℂ U →ₐ[ℂ] ℂ
local notation "m₀" => VM 0

local instance finiteFactor : Module.Finite ℂ (Lₘ) :=
  BGG.Verma.simpleQuotient_finite_of_dominantIntegral H Δ (hiWt) (dominant_nat m)

abbrev tensorZero : CategoryO.{0,0,0} ℂ Algebra H (nPos H Δ) :=
  (tensorFunctor H Δ (Lₘ)).obj (m₀)

/-- Return the central projection to the ambient category. -/
abbrev tensorComponent (ψ : CharZ) : CategoryO.{0,0,0} ℂ Algebra H (nPos H Δ) :=
  (centralCategoryToO H Δ ψ).obj ((projection H Δ ψ).obj (tensorZero m))

theorem tensorZero_projective : Projective (tensorZero m) := by
  have h0 : w ((0 : ℕ) : ℂ) = 0 := weight_ext (by simp)
  have hp := verma_projective_nat 0
  rw [h0] at hp
  exact AntidominantTensorInjective.tensor_projective H Δ (Lₘ) (m₀) hp

theorem tensorComponent_projective (ψ : CharZ) : Projective (tensorComponent m ψ) := by
  let : (projection H Δ ψ).IsLeftAdjoint := (CentralProjectionHom.projectionLeft H Δ ψ).isLeftAdjoint
  let : (centralCategoryToO H Δ ψ).IsLeftAdjoint := (CentralProjectionHom.projectionRight H Δ ψ).isLeftAdjoint
  exact (CentralProjectionHom.projectionRight H Δ ψ).map_projective _
    ((CentralProjectionHom.projectionLeft H Δ ψ).map_projective _ (tensorZero_projective m))

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

theorem tensorZero_flag :
    ∃ F : VermaFiltration (M := (tensorZero m).obj) H Δ,
      ∀ η, F.multiplicity η = if ∃ j, stringWeight m j = η then 1 else 0 := by
  let := tensorEnvelopingModule (K := ℂ) (L := Algebra) (M := Lₘ) (N := BGG.Verma.Space H Δ 0)
  obtain ⟨F,_,hf⟩ := DirectVermaFlag.tensor_verma_flag (E := Lₘ) H Δ 0
  let a : (Lₘ) ⊗[ℂ] BGG.Verma.Space H Δ 0 ≃ₗ[U] (tensorZero m).obj :=
    tensorEnvelopingEquiv (K := ℂ) (L := Algebra) (N := BGG.Verma.Space H Δ 0) (Q := (m₀).obj)
      (LinearEquiv.refl _ (Lₘ)) (show BGG.Verma.Space H Δ 0 ≃ₗ[U] (m₀).obj from LinearEquiv.refl _ _)
  refine ⟨F.transport a,?_⟩
  intro η
  have hh := hf η
  rw [sub_zero,simple_character] at hh
  rw [F.transport_multiplicity]
  split_ifs at hh ⊢ <;> omega

theorem tensorComponent_flag (ψ : CharZ) :
    ∃ F : VermaFiltration (M := (tensorComponent m ψ).obj) H Δ,
      ∀ η, F.multiplicity η = if cc η = ψ ∧ ∃ j, stringWeight m j = η then 1 else 0 := by
  obtain ⟨G,hG⟩ := tensorZero_flag m
  obtain ⟨F,hF⟩ := CentralProjectionFullFlag.exists_projectedFlag H Δ ψ (tensorZero m).property G
  refine ⟨F,?_⟩
  intro η
  rw [hF,hG]
  by_cases he : cc η = ψ
  · simp [he]
  · have hne : (ψ : _ → ℂ) ≠ (cc η : _ → ℂ) :=
      fun heq => he (AlgHom.ext (congrFun heq.symm))
    simp [he,hne]

theorem tensorComponent_character (ψ : CharZ) (η : H →ₗ[ℂ] ℂ) :
    vermaMultiplicity H Δ (tensorComponent m ψ).property η =
      if cc η = ψ ∧ ∃ j, stringWeight m j = η then 1 else 0 := by
  obtain ⟨F,hF⟩ := tensorComponent_flag m ψ
  rw [F.vermaMultiplicity_eq_vector H Δ _,F.multiplicityVector_apply,hF]
  split_ifs <;> rfl

end BGG.Sl2
