import BGG.CategoryO.TranslationBlockClasses
import BGG.CategoryO.TranslationHomological

/-! The actual Grothendieck group isomorphism of §7.8, with the joint
root-coset and central-character conditions on both sets of generators. -/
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
  (r : Center.IntegralWeight H Δ (lam-mu))
  (C : (system H (lam+Center.rho H Δ)).Base)
  (D : (system H (mu+Center.rho H Δ)).Base)
  (hf : InFace H Δ lam mu C) (hr : InFace H Δ mu lam D)
local notation "F" => translation H Δ lam mu h
local notation "G" => translation H Δ mu lam r


include r hf hr in
theorem translates_into_block (X : CentralCategory H Δ (χ lam)) (hX : propB lam X) :
    propB mu ((F).obj X) :=
  TranslationRootCosetBlock.map_pure H Δ lam mu h
    (TranslationRootCosetEquivalence.simple_iso H Δ (B₀) lam mu h r C D hf hr) X hX

def action (hf : InFace H Δ lam mu C) (hr : InFace H Δ mu lam D) :
    KZero H Δ lam ≃ₗ[ℤ] KZero H Δ mu := by
  let e := TranslationRootCosetEquivalence.equivalence H Δ (B₀) lam mu h r C D hf hr
  exact FullSubcategoryKZero.inducedEquiv (propB lam) (propB mu) (F) (G)
    (translates_into_block H Δ lam mu h r C D hf hr)
    (translates_into_block H Δ mu lam r h D C hr hf) e.unitIso e.counitIso

theorem action_class (X : B lam) :
    action H Δ lam mu h r C D hf hr (classOf H Δ lam X) =
      classOf H Δ mu ⟨(F).obj X.obj,translates_into_block H Δ lam mu h r C D hf hr X.obj X.property⟩ :=
  FullSubcategoryKZero.induced_cls _ _ _ _ _

theorem action_verma (w : W) (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) :
    action H Δ lam mu h r C D hf hr (classOf H Δ lam (verma H Δ lam w hw)) =
      classOf H Δ mu (verma H Δ mu w (compatible_label H Δ lam mu h w hw)) := by
  rw [action_class]
  obtain ⟨e⟩ := TranslationRootCosetVerma.translated_verma H Δ (B₀) lam mu h C hf w
  exact FullSubcategoryKZero.cls_iso _ _ _ e

theorem action_simple (w : W) (hw : w.val ∈ rootCosetStabilizer H (lam+ρ)) :
    action H Δ lam mu h r C D hf hr (classOf H Δ lam (simple H Δ lam w hw)) =
      classOf H Δ mu (simple H Δ mu w (compatible_label H Δ lam mu h w hw)) := by
  rw [action_class]
  obtain ⟨e⟩ := TranslationRootCosetEquivalence.simple_iso H Δ (B₀) lam mu h r C D hf hr w
  exact FullSubcategoryKZero.cls_iso _ _ _ e

end BGG.TranslationBlockClasses
