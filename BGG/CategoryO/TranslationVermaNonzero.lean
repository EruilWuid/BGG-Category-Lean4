import BGG.CategoryO.TranslationVermaDetection
import BGG.Verma.VermaSubmoduleFiniteness
import BGG.Verma.SimplicityCriterion
import BGG.Weight.IntegralSimpleSigns

/-! Nonvanishing on the antidominant Verma tests a comparison between
two functors carrying corresponding Verma modules to isomorphic Vermas. -/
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

variable (lam ν : H →ₗ[K] K)
  {F G : CentralCategory H Δ (Center.centralCharacter H Δ lam) ⥤
    CentralCategory H Δ (Center.centralCharacter H Δ ν)}
local notation "Wq" => fun w : RootPairing.weylGroup (rootSystem H) =>
  rootCosetOf H (Center.dotAction H Δ (Subtype.val w) lam)


theorem iso_verma_endo (w : W) (f : V ν w ⟶ V ν w) (hf : f ≠ 0) : IsIso f := by
  let μ := dot w.val ν
  let a : Verma.Space H Δ μ →ₗ[U] Verma.Space H Δ μ := f.hom.hom
  have ha : a ≠ 0 := by
    intro he
    exact hf (ObjectProperty.hom_ext _ (ModuleCat.hom_ext he))
  have hid : (LinearMap.id : Verma.Space H Δ μ →ₗ[U] Verma.Space H Δ μ) ≠ 0 := by
    intro he
    exact Verma.generator_ne_zero H Δ μ (LinearMap.congr_fun he _)
  have hr := Verma.range_eq_of_verma_homs H Δ μ μ a _ ha hid
  let : Epi f := (centralCategory_epi_iff_surjective H Δ _ f).mpr
    (LinearMap.range_eq_top.mp (hr.trans LinearMap.range_id))
  let : Mono f := (centralCategory_mono_iff_injective H Δ _ f).mpr
    (Verma.hom_injective H Δ a ha)
  exact isIso_of_mono_of_epi f

theorem iso_between_vermas (w : W) {X Y : (C) ν} (e : X ≅ V ν w) (d : Y ≅ V ν w)
    (f : X ⟶ Y) (hf : f ≠ 0) : IsIso f := by
  let a := e.inv ≫ f ≫ d.hom
  have he : f = e.hom ≫ a ≫ d.inv := by simp [a,Category.assoc]
  have hn : a ≠ 0 := by
    intro hz
    apply hf
    rw [he,hz,zero_comp,comp_zero]
  let := iso_verma_endo H Δ ν w a hn
  rw [he]
  infer_instance

theorem verma_inclusion (v w : W) (hv : ShiftedAntidominant H Δ (dot v.val lam))
    (hw : (Wq) w = (Wq) v) : ∃ f : V lam v ⟶ V lam w, Mono f := by
  have hc : χ (dot w.val lam) = χ (dot v.val lam) :=
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)).trans
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ v lam)).symm
  obtain ⟨g,hg⟩ := Verma.embeds_of_simple_of_central_and_coset H Δ _ _
    ((Verma.simple_iff_no_positive_wall H Δ _).mpr hv) hc hw
  let f : V lam v ⟶ V lam w := ObjectProperty.homMk (ModuleCat.ofHom g)
  exact ⟨f,(centralCategory_mono_iff_injective H Δ _ f).mpr hg⟩

theorem from_bottom [PreservesFiniteLimits G] (a : F ⟶ G)
    (v : W) (hv : ShiftedAntidominant H Δ (dot v.val lam))
    (hn : a.app (V lam v) ≠ 0)
    (w : W) (hw : (Wq) w = (Wq) v)
    (e : F.obj (V lam w) ≅ V ν w) (d : G.obj (V lam w) ≅ V ν w) :
    IsIso (a.app (V lam w)) := by
  obtain ⟨f,hf⟩ := verma_inclusion H Δ lam v w hv hw
  refine iso_between_vermas H Δ ν w e d _ ?_
  intro he
  apply hn
  apply (cancel_mono (G.map f)).mp
  rw [← a.naturality,he,zero_comp,comp_zero]

end BGG.TranslationComposition
