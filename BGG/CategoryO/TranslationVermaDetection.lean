import BGG.CategoryO.TranslationTransitivity
import BGG.CategoryO.TranslationHomological
import BGG.CategoryO.JointBasisTranslation

/-! An isomorphism test for natural transformations of exact functors
between generalized central blocks. Verma modules suffice for the test. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationComposition
open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open CategoryO Weight Weight.RationalIntegralSubsystem TranslationFunctors TranslationIntegralEquivalence
open TranslationRootCosetFacet TranslationRootCosetUpperClosure TranslationRootCosetProjective
open TranslationReverseVerma TranslationVermaFiltration TranslationCharacters
open TranslationWallRoundTrip Verma.FiniteSimpleRationalNorm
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

open TranslationExercises
attribute [local instance] TranslationHomological.translation_left TranslationHomological.translation_right
local notation "C" => fun t => CentralCategory H Δ (Center.centralCharacter H Δ t)
local notation "incl" => fun t => centralCategoryToO H Δ (Center.centralCharacter H Δ t)
local notation "ch" => objCharacter H Δ
local notation "V" => TranslationVermaFiltration.orbitVerma H Δ
local notation "S" => TranslationIntegralEquivalence.orbitSimple H Δ
local notation "T" => TranslationFunctors.translation H Δ
local notation "compat" => Center.IntegralWeight H Δ
local notation "rev" => TranslationAdjunction.reverseCompatible H Δ
local notation "q" => rootCosetOf H


omit [IsAlgClosed K] in
theorem iso_of_epi_character (ν : Wt) {X Y : (C) ν} (f : X ⟶ Y) [Epi f]
    (hc : ch (((incl) ν).obj X) = ch (((incl) ν).obj Y)) : IsIso f := by
  let : IsNoetherianRing U := enveloping_isNoetherianRing
  let a := f.hom.hom
  have ha : Function.Surjective a := (centralCategory_epi_iff_surjective H Δ _ f).mp inferInstance
  have he : formalCharacter H X.obj = formalCharacter H Y.obj := congrArg Subtype.val hc
  have hs := X.property.1.formalCharacter_submodule_add_quotient H Δ a.ker
  rw [formalCharacter_eq_of_equiv (H:=H) (a.quotKerEquivOfSurjective ha),he] at hs
  let h₀ := ((X.property.1.submodule a.ker).formalCharacter_eq_zero_iff H Δ).mp (add_eq_right.mp hs.symm)
  have him : Function.Injective a :=
    LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp h₀)
  let : Mono f := (centralCategory_mono_iff_injective H Δ _ f).mpr him
  exact isIso_of_mono_of_epi f

variable (lam ν : H →ₗ[K] K)
  {F G : CentralCategory H Δ (Center.centralCharacter H Δ lam) ⥤
    CentralCategory H Δ (Center.centralCharacter H Δ ν)}
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (a : F ⟶ G) (hv : ∀ w : RootPairing.weylGroup (rootSystem H),
    IsIso (a.app (TranslationVermaFiltration.orbitVerma H Δ lam w)))

include hv in
theorem characters_of_verma_test (X : (C) lam) :
    ch (((incl) ν).obj (F.obj X)) = ch (((incl) ν).obj (G.obj X)) := by
  obtain ⟨u,hu⟩ := exists_block_characterMap H Δ _ _ F
  obtain ⟨v,hv'⟩ := exists_block_characterMap H Δ _ _ G
  have h (w : W) : (u-v) (vermaCharacterBasis H Δ (dot w.val lam)) = 0 := by
    have hch : ch (((incl) lam).obj (V lam w)) = vermaCharacterBasis H Δ (dot w.val lam) :=
      objCharacter_blockVerma H Δ _ _ _
    rw [← hch,LinearMap.sub_apply,hu,hv',sub_eq_zero]
    let := hv w
    exact objCharacter_eq_of_iso H Δ (((incl) ν).mapIso (asIso (a.app (V lam w))))
  have he := central_character_test H Δ lam (u-v) h X
  rw [LinearMap.sub_apply,hu,hv',sub_eq_zero] at he
  exact he

include hv in
theorem iso_of_verma_test : IsIso a := by
  apply (NatTrans.isIso_iff_isIso_app a).mpr
  intro X
  refine BlockFiniteLengthInduction.isIso_app H Δ _ a ?_ X
  intro Y hY
  obtain ⟨w,⟨e⟩⟩ := simple_is_orbit H Δ lam Y hY
  let b : V lam w ⟶ S lam w :=
    ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ (dot w.val lam)).mkQ)
  let : Epi b := (centralCategory_epi_iff_surjective H Δ _ b).mpr
    (Verma.maximalSubmodule H Δ (dot w.val lam)).mkQ_surjective
  let p := b ≫ e.inv
  let := hv w
  let : Epi (F.map p ≫ a.app Y) := by
    rw [a.naturality]
    infer_instance
  let : Epi (a.app Y) := epi_of_epi (F.map p) _
  exact iso_of_epi_character H Δ ν _ (characters_of_verma_test H Δ lam ν a hv Y)

end BGG.TranslationComposition
