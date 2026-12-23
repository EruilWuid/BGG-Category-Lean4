import BGG.CategoryO.ProjectiveSummandCount
import BGG.CategoryO.ProjectiveVermaCriterion
import BGG.CategoryO.FiniteTensorInjective
import BGG.Verma.DirectTensorFlag

/-! The tensor Hom formula in the remark at the end of §3.9. -/
set_option Elab.async false
noncomputable section
namespace BGG.ProjectiveClassification
open CategoryTheory CategoryTheory.Abelian Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open scoped ModuleCat.Algebra Classical
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Wt" => H →ₗ[K] K
local notation "τ" => Chevalley.rootAntiInvolution H Δ
local notation "hτ" => Chevalley.rootAntiInvolution_cartan H Δ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
local notation "P₀" => P H Δ
local notation "S₀" => NativeVermaExtensions.simpleObj H Δ

open BGG.CategoryO
open scoped TensorProduct
local notation "V" => vermaObject H Δ
local notation "D" => CategoryODuality.obj H Δ (τ) (hτ)

theorem projective_hom_pieces (X Y : CategoryO.{u,u,u} K L H (nPos H Δ))
    {I : Type*} [Fintype I] (a : I → Wt)
    (e : X.obj ≃ₗ[U] ((i : I) → (P₀ (a i)).obj)) :
    (finrank K (X ⟶ Y) : ℤ) = ∑ i, characterMultiplicity H Δ Y.property (a i) := by
  let (i : I) : Module.Finite K (P₀ (a i) ⟶ Y) := categoryO_hom_finite H Δ _ _
  rw [(homFromProduct H Δ X (fun i => P₀ (a i)) e Y).finrank_eq,
    Module.finrank_pi_fintype,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ =>
    ProjectiveMultiplicity.finrank_P_hom_eq_characterMultiplicity H Δ (a i) Y

/-- Dualizing the target of Hom out of a projective preserves the dimension. -/
theorem projective_hom_dual (X Y : CategoryO.{u,u,u} K L H (nPos H Δ)) [Projective X] :
    finrank K (X ⟶ Y) = finrank K (X ⟶ D Y) := by
  obtain ⟨I,t,a,⟨e⟩⟩ := finite_cover_sum H Δ X
  apply Nat.cast_injective (R := ℤ)
  rw [projective_hom_pieces H Δ X Y a e,projective_hom_pieces H Δ X (D Y) a e,
    CategoryODuality.characterMultiplicity_obj]

theorem projective_hom_verma (X : CategoryO.{u,u,u} K L H (nPos H Δ)) [Projective X]
    (F : VermaFiltration (M := X.obj) H Δ) (μ : Wt) :
    finrank K (X ⟶ V μ) = F.multiplicity μ := by
  rw [projective_hom_dual H Δ X (V μ)]
  exact StandardFiltration.finrank_hom_dualVerma_eq_multiplicity H Δ (τ) (hτ) X F μ

attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
variable (E : Type u) [AddCommGroup E] [Module K E] [Module (UniversalEnvelopingAlgebra K L) E]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) E]
    [SMulCommClass (UniversalEnvelopingAlgebra K L) K E] [Module.Finite K E]

theorem dominant_tensor_hom (lam μ : Wt) (hl : Verma.ShiftedDominant H Δ lam) :
    (finrank K (FiniteTensorInjective.rightTensor H Δ E (V lam) ⟶ V μ) : ℤ) =
      formalCharacter H E (μ-lam) := by
  let W := FiniteTensorInjective.rightTensor H Δ E (V lam)
  let : Projective W := FiniteTensorInjective.rightTensor_projective H Δ E _
    ((verma_projective_iff_shiftedDominant H Δ lam).mpr hl)
  let := tensorEnvelopingModule (K := K) (L := L) (M := E) (N := Verma.Space H Δ lam)
  let a : E ⊗[K] Verma.Space H Δ lam ≃ₗ[U] (TranslationFunctors.tensorObj H Δ E (V lam)).obj :=
    tensorEnvelopingEquiv (K := K) (L := L) (N := Verma.Space H Δ lam) (Q := (V lam).obj)
      (LinearEquiv.refl _ E) (show Verma.Space H Δ lam ≃ₗ[U] (V lam).obj from LinearEquiv.refl _ _)
  let d : E ⊗[K] Verma.Space H Δ lam ≃ₗ[U] W.obj :=
    a.trans (((categoryOInclusion K L H (nPos H Δ)).mapIso
      (FiniteTensorInjective.flipIso H Δ E (V lam))).toLinearEquiv)
  obtain ⟨F,_,hF⟩ := DirectVermaFlag.tensor_verma_flag (E := E) H Δ lam
  rw [projective_hom_verma H Δ W (F.transport d),F.transport_multiplicity]
  exact hF μ

end BGG.ProjectiveClassification
