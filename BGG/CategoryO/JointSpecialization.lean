import BGG.CategoryO.JointTranslation
import BGG.CategoryO.JointWeightExpansion
import BGG.CategoryO.TranslationRootCosetSurvival

/-! Specialization of both bases of the joint Grothendieck group.
The simple basis is partially annihilated and the Verma basis is
identified along fibers of the map of distinct weights. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationBlockClasses
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetBlock JointFamilies
open TranslationVermaFiltration
open Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ρ" => Center.rho H Δ
local notation "Wt" => H →ₗ[K] K
local notation "O" => CategoryO K L H (nPos H Δ)
local notation "χ" => Center.centralCharacter H Δ
local notation "B₀" => RationalRootBaseTransport.base (rootSystem H) Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "dot" => Center.dotAction H Δ
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation "B" => TranslationRootCosetBlock.Block H Δ
local notation "propB" => TranslationRootCosetBlock.property H Δ
local notation "J" => centralCategoryToO H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ

attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
variable (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
local notation "F" => translation H Δ lam mu h
local notation "Dλ" => representative H Δ lam mu h
local notation "q" => rootCosetOf H

open TranslationRootCosetSurvival
local notation "Iλ" => Labels H Δ lam
local notation "Iμ" => Labels H Δ mu
local notation "π" => weightMap H Δ lam mu h
local notation "T" => push H Δ lam mu h
local notation "w₀" => representativeAt H Δ lam
variable (C : (system H (lam+Center.rho H Δ)).Base) (hf : InFace H Δ lam mu C)


include hf in
theorem weightMap_surjective : Function.Surjective (π) := by
  intro y
  let w := representativeAt H Δ mu y
  have hw := representativeAt_mem H Δ mu y
  have hr := TranslationAdjunction.reverseCompatible H Δ lam mu h
  have hv := compatible_label H Δ mu lam hr w hw
  let x : Iλ := ⟨_,label_mem H Δ lam w hv⟩
  refine ⟨x,Subtype.ext ?_⟩
  exact (weightMap_apply H Δ lam mu h C hf x w rfl).trans (representativeAt_eq H Δ mu y)

theorem cls_zero (X : B lam) (hz : IsZero X.obj) : classOf H Δ lam X = 0 := by
  apply classInclusion_injective H Δ lam
  rw [classInclusion_apply,map_zero]
  have hid := congrArg (fun f => f.hom.hom) ((IsZero.iff_id_eq_zero _).mp hz)
  let : Subsingleton (forget H Δ lam X).carrier :=
    subsingleton_of_forall_eq 0 (fun x => DFunLike.congr_fun hid x)
  exact GrothendieckGroup.classOf_eq_zero_of_subsingleton H Δ _

include hf in
theorem push_verma (x : Iλ) :
    T (vermaBasis H Δ lam x) = vermaBasis H Δ mu (π x) := by
  let w := w₀ x
  have hw := representativeAt_mem H Δ lam x
  have hv := compatible_label H Δ lam mu h w hw
  have hs : x = ⟨_,label_mem H Δ lam w hw⟩ := Subtype.ext (representativeAt_eq H Δ lam x).symm
  have ht : π x = ⟨_,label_mem H Δ mu w hv⟩ := rfl
  rw [ht,hs,vermaBasis_apply H Δ lam w hw,vermaBasis_apply H Δ mu w hv,push_class]
  obtain ⟨e⟩ := TranslationRootCosetVerma.translated_verma H Δ (B₀) lam mu h C hf w
  exact FullSubcategoryKZero.cls_iso _ _ _ e

include hf in
theorem push_simple (x : Iλ) :
    T (simpleBasis H Δ lam x) =
      if MaximalInFiber H Δ lam mu (w₀ x) then simpleBasis H Δ mu (π x) else 0 := by
  let w := w₀ x
  have hw := representativeAt_mem H Δ lam x
  have hv := compatible_label H Δ lam mu h w hw
  have hs : x = ⟨_,label_mem H Δ lam w hw⟩ := Subtype.ext (representativeAt_eq H Δ lam x).symm
  have ht : π x = ⟨_,label_mem H Δ mu w hv⟩ := rfl
  by_cases hv' : MaximalInFiber H Δ lam mu (w₀ x)
  · rw [ite_eq_left hv',ht,hs,simpleBasis_apply H Δ lam w hw,simpleBasis_apply H Δ mu w hv,push_class]
    obtain ⟨e⟩ := survives H Δ (B₀) lam mu h C hf w hv'
    exact FullSubcategoryKZero.cls_iso _ _ _ e
  · rw [ite_eq_right hv',hs,simpleBasis_apply H Δ lam w hw,push_class]
    apply cls_zero
    exact not_not.mp (fun hn => hv' ((nonzero_iff H Δ (B₀) lam mu h C hf w).mp hn))

end BGG.TranslationBlockClasses
