import BGG.CategoryO.TensorCategoryAdjunction
import BGG.CategoryO.StandardFiltrationCriterionExt
import BGG.CategoryO.ProjectiveVerma
import BGG.Verma.OrbitSimplicity
import BGG.Verma.AntidominantMultiplicity
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Injectivity of the starting Verma and of the finite dual tensor in the antidominant construction. -/
noncomputable section
namespace BGG.AntidominantTensorInjective
open CategoryTheory BGG.CategoryO LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.Verma
open scoped ModuleCat.Algebra TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
set_option maxHeartbeats 2400000

/-- The actual Verma object at minus rho is injective as well as projective. -/
theorem negRho_injective : Injective (vermaObject H Δ (-Center.rho H Δ)) := by
  let lam := -Center.rho H Δ
  let V := vermaObject H Δ lam
  let S := NativeVermaExtensions.simpleObj H Δ lam
  let q := (Verma.maximalSubmodule H Δ lam).mkQ
  letI : IsSimpleModule U (Verma.Space H Δ lam) := Verma.neg_rho_isSimple H Δ
  have hq : q ≠ 0 := by
    intro hz
    exact Verma.simpleGenerator_ne_zero H Δ lam (DFunLike.congr_fun hz (Verma.generator H Δ lam))
  let e : V ≅ S := ObjectProperty.isoMk _ (LinearEquiv.ofBijective q
    ⟨LinearMap.injective_of_ne_zero hq,(Verma.maximalSubmodule H Δ lam).mkQ_surjective⟩).toModuleIso
  have hp : Projective V := verma_projective_in_categoryO H Δ lam
    (fun g _ => Verma.dotAction_neg_rho H Δ g.val)
  have hS : Projective S := Projective.of_iso e hp
  let D := CategoryODuality.chevalleyEquivalence H Δ
  letI : Projective S := hS
  have hD : Injective (D.functor.obj (Opposite.op S)) :=
    (D.map_injective_iff _).mpr inferInstance
  let d : D.functor.obj (Opposite.op S) ≅ S := StandardFiltrationCriterion.simpleDualIso H Δ
    (Chevalley.rootAntiInvolution H Δ) (Chevalley.rootAntiInvolution_cartan H Δ) lam
  exact Injective.of_iso (d ≪≫ e.symm) hD

attribute [local instance] TensorCategoryAdjunction.dualModule TensorCategoryAdjunction.dualTower
  TensorCategoryAdjunction.dualComm

/-- Tensoring with the ordinary dual of a finite module preserves injective objects of O. -/
theorem dualTensor_injective (E : Type u) [AddCommGroup E] [Module K E] [Module U E]
    [IsScalarTower K U E] [SMulCommClass U K E] [Module.Finite K E]
    (I : CategoryO.{u,u,u} K L H (nPos H Δ)) (hI : Injective I) :
    Injective ((TranslationFunctors.tensorFunctor H Δ (Module.Dual K E)).obj I) := by
  let F := TranslationFunctors.tensorFunctor H Δ E
  letI : F.PreservesMonomorphisms := ⟨fun f hf => by
    apply (categoryO_mono_iff_injective H (nPos H Δ) (F.map f)).mpr
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := E) (f.hom.hom.restrictScalars K)
      ((categoryO_mono_iff_injective H (nPos H Δ) f).mp hf)⟩
  have h := (TensorCategoryAdjunction.adjunction H Δ E).map_injective I hI
  exact Injective.of_iso ((TensorCategoryAdjunction.dualTensorIso H Δ E).app I).symm h

/-- Tensor-Hom adjunction preserves projectivity for the actual finite tensor functor. -/
theorem tensor_projective (E : Type u) [AddCommGroup E] [Module K E] [Module U E]
    [IsScalarTower K U E] [SMulCommClass U K E] [Module.Finite K E]
    (P : CategoryO.{u,u,u} K L H (nPos H Δ)) (hP : Projective P) :
    Projective ((TranslationFunctors.tensorFunctor H Δ E).obj P) := by
  let G := TensorCategoryAdjunction.homFunctor H Δ E
  letI : G.PreservesEpimorphisms := ⟨fun f hf => by
    apply (categoryO_epi_iff_surjective H (nPos H Δ) (G.map f)).mpr
    exact internalHomPostcompose_surjective (E := E) f.hom.hom
      ((categoryO_epi_iff_surjective H (nPos H Δ) f).mp hf)⟩
  exact (TensorCategoryAdjunction.adjunction H Δ E).map_projective P hP

section Cover
attribute [-instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [-instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction

/-- The cover of the integral antidominant simple at minus rho minus a dominant integral weight is injective. -/
theorem cover_injective (ν : H →ₗ[K] K) (hν : DominantIntegral H Δ ν) :
    Injective (ProjectiveClassification.P H Δ (-Center.rho H Δ - ν)) := by
  let F := Verma.SimpleQuotient H Δ ν
  letI : Module.Finite K F := Verma.simpleQuotient_finite_of_dominantIntegral H Δ ν hν
  let V := vermaObject H Δ (-Center.rho H Δ)
  let T := (TranslationFunctors.tensorFunctor H Δ (Module.Dual K F)).obj V
  let P := ProjectiveClassification.P H Δ (-Center.rho H Δ - ν)
  have hV : Projective V := verma_projective_in_categoryO H Δ (-Center.rho H Δ)
    (fun g _ => Verma.dotAction_neg_rho H Δ g.val)
  letI : Projective T := tensor_projective H Δ (Module.Dual K F) V hV
  letI : Injective T := dualTensor_injective H Δ F V (negRho_injective H Δ)
  letI := TensorIdentity.restrictedModule (E:=Module.Dual K F) (bPos H Δ).incl
  letI := TensorIdentity.restrictedTower (E:=Module.Dual K F) (bPos H Δ).incl
  letI := TensorIdentity.restrictedComm (E:=Module.Dual K F) (bPos H Δ).incl
  let v := Verma.simpleGenerator H Δ ν
  have hv : HighestWeightQuotient.IsHighestWeight H (nPos H Δ) ν v := by
    refine ⟨?_,Verma.simpleGenerator_weight H Δ ν⟩
    intro x
    change UniversalEnvelopingAlgebra.ι K (x:L) •
      (Verma.maximalSubmodule H Δ ν).mkQ (Verma.generator H Δ ν) = 0
    rw [← map_smul,HighestWeightQuotient.positive_generator,map_zero]
  have hs := TensorVermaSurjection.exists_surjection_of_character H Δ (-Center.rho H Δ) (-ν)
    (highestWeightDualCharacterQuotient H Δ ν v hv)
    (highestWeightDualCharacterQuotient_surjective H Δ ν v hv (Verma.simpleGenerator_ne_zero H Δ ν))
  rw [← sub_eq_add_neg] at hs
  obtain ⟨q,hq⟩ := hs
  letI := T.obj.isModule
  letI := tensorEnvelopingModule (K := K) (L := L) (M := Module.Dual K F) (N := Verma.Space H Δ (-Center.rho H Δ))
  let e : T.obj ≃ₗ[U] (Module.Dual K F ⊗[K] Verma.Space H Δ (-Center.rho H Δ)) :=
    @tensorEnvelopingEquiv K L (Module.Dual K F) V.obj (Module.Dual K F)
      (Verma.Space H Δ (-Center.rho H Δ)) _ _ _ _ _ _ _ _
      _ (Module.compHom V.obj (algebraMap K U)) _
      (ModuleCat.Algebra.instIsScalarTowerCarrier (M:=V.obj))
      (ModuleCat.Algebra.instSMulCommClassCarrier (M:=V.obj))
      _ _ _ _ _ _ _ _ _ _ (LinearEquiv.refl U _) (LinearEquiv.refl U _)
  let S := NativeVermaExtensions.simpleObj H Δ (-Center.rho H Δ - ν)
  let T' := ModuleCat.of U (Module.Dual K F ⊗[K] Verma.Space H Δ (-Center.rho H Δ))
  let ei : T.obj ≅ T' := e.toModuleIso
  let b : T' ⟶ S.obj := ModuleCat.ofHom ((Verma.maximalSubmodule H Δ (-Center.rho H Δ - ν)).mkQ.comp q)
  let p : T ⟶ S := ObjectProperty.homMk (ei.hom ≫ b)
  have hp : Function.Surjective p.hom :=
    (show Function.Surjective b from (Verma.maximalSubmodule H Δ _).mkQ_surjective.comp hq).comp
      ((ModuleCat.epi_iff_surjective ei.hom).mp inferInstance)
  obtain ⟨f,hf⟩ := Reciprocity.projective_surjects_cover H Δ T (-Center.rho H Δ - ν) p hp
  letI : Epi f := (categoryO_epi_iff_surjective H (nPos H Δ) f).mpr hf
  letI : Projective P := ProjectiveClassification.P_projective H Δ (-Center.rho H Δ - ν)
  obtain ⟨i,hi⟩ := Projective.factors (𝟙 P) f
  exact (show Retract P T from ⟨i,f,hi⟩).injective

end Cover
attribute [instance] LinearMap.instSMul LinearMap.instDistribMulAction
attribute [instance] TensorProduct.leftHasSMul TensorProduct.leftModule TensorProduct.leftDistribMulAction
end BGG.AntidominantTensorInjective
