import BGG.CategoryO.TranslationSameFacet
import BGG.CategoryO.BlockFiniteLengthInduction
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Schur

/-! The mutual translations give an equivalence for integral weights in the same facet. -/
noncomputable section
namespace BGG.TranslationIntegralEquivalence
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationFunctors
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
local notation "U" => UniversalEnvelopingAlgebra K L
set_option maxHeartbeats 2800000

def orbitSimple (lam : H →ₗ[K] K) (w : (rootSystem H).weylGroup) :=
  centralSimple H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))

theorem simple_is_orbit (lam : H →ₗ[K] K)
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (hX : IsSimpleModule U X.obj) :
    ∃ w : (rootSystem H).weylGroup, Nonempty (X ≅ orbitSimple H Δ lam w) := by
  letI := hX
  letI : Nontrivial X.obj := IsSimpleModule.nontrivial U _
  obtain ⟨μ,⟨e⟩⟩ := (show IsInCategoryO K L H (nPos H Δ) X.obj from X.property.1)
    |>.exists_simpleQuotient_equiv H Δ
  have he := scalar_character_eq_of_generalized (Center.centralCharacter H Δ lam)
    (Center.centralCharacter H Δ μ) X.property.2 (Center.central_smul_of_simpleQuotient_equiv H Δ μ e)
  obtain ⟨w,hw⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ μ lam).mp he
  subst μ
  exact ⟨w, ⟨ObjectProperty.isoMk _ e.toModuleIso⟩⟩

private theorem simple_of_module
    (χ : Subalgebra.center K U →ₐ[K] K) (X : CentralCategory H Δ χ)
    (hX : IsSimpleModule U X.obj) : Simple X := by
  let I := centralCategoryInclusion H Δ χ
  letI : Simple (I.obj X) := (simple_iff_isSimpleModule' _).2 hX
  exact I.simple_of_simple_obj X

/-- An exact translation that identifies the orbit simples sends any simple module to a simple. -/
theorem translation_simple_module_of_orbitIso (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam))
    (he : ∀ w, Nonempty ((translation H Δ lam mu h).obj (orbitSimple H Δ lam w) ≅
      orbitSimple H Δ mu w))
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (hX : IsSimpleModule U X.obj) :
    IsSimpleModule U ((translation H Δ lam mu h).obj X).obj := by
  obtain ⟨w,⟨e⟩⟩ := simple_is_orbit H Δ lam X hX
  obtain ⟨f⟩ := he w
  let T := translation H Δ lam mu h
  let e' : T.obj X ≅ orbitSimple H Δ mu w := T.mapIso e ≪≫ f
  let I := centralCategoryInclusion H Δ (Center.centralCharacter H Δ mu)
  letI : IsSimpleModule U (I.obj (orbitSimple H Δ mu w)) :=
    Verma.simpleQuotient_isSimple H Δ (Center.dotAction H Δ w.val mu)
  exact IsSimpleModule.congr ((I.mapIso e').toLinearEquiv)

theorem translation_simple_module
    (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B (TranslationIntegralFacet.shifted H Δ lam hl)
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hr : InFaceClosure (rationalPairing H) B (TranslationIntegralFacet.shifted H Δ mu hm)
      (TranslationIntegralFacet.shifted H Δ lam hl))
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (hX : IsSimpleModule U X.obj) :
    IsSimpleModule U ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)).obj X).obj :=
  translation_simple_module_of_orbitIso H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
    (TranslationSameFacet.simple_iso H Δ B lam mu hl hm hf hr) X hX

/-- Mutually adjoint translations sending simples to simples give an equivalence. -/
def equivalence_of_simple_module (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (h' : Center.IntegralWeight H Δ (lam-mu))
    (hTs : ∀ X : CentralCategory H Δ (Center.centralCharacter H Δ lam), IsSimpleModule U X.obj →
      IsSimpleModule U ((translation H Δ lam mu h).obj X).obj)
    (hSs : ∀ Y : CentralCategory H Δ (Center.centralCharacter H Δ mu), IsSimpleModule U Y.obj →
      IsSimpleModule U ((translation H Δ mu lam h').obj Y).obj) :
    CentralCategory H Δ (Center.centralCharacter H Δ lam) ≌
      CentralCategory H Δ (Center.centralCharacter H Δ mu) := by
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let T := translation H Δ lam mu h
  let S := translation H Δ mu lam h'
  let a : T ⊣ S := TranslationAdjunction.adjunction H Δ lam mu h h'
  let a' : S ⊣ T := TranslationAdjunction.adjunction H Δ mu lam h' h
  letI : T.IsLeftAdjoint := a.isLeftAdjoint
  letI : S.IsRightAdjoint := a.isRightAdjoint
  letI : S.IsLeftAdjoint := a'.isLeftAdjoint
  letI : T.IsRightAdjoint := a'.isRightAdjoint
  letI unitIso : ∀ X, IsIso (a.unit.app X) := fun X =>
    BlockFiniteLengthInduction.isIso_app H Δ χ a.unit (by
      intro Y hy
      letI : Simple ((𝟭 (CentralCategory H Δ χ)).obj Y) := simple_of_module H Δ χ Y hy
      letI : Simple (T.obj Y) := simple_of_module H Δ ψ _ (hTs Y hy)
      letI : Simple ((T ⋙ S).obj Y) := simple_of_module H Δ χ _ (hSs (T.obj Y) (hTs Y hy))
      have hn : a.unit.app Y ≠ 0 := by
        intro hz
        have ht := a.left_triangle_components Y
        rw [hz,Functor.map_zero,zero_comp] at ht
        exact id_nonzero _ ht.symm
      letI : Mono (a.unit.app Y) := mono_of_nonzero_from_simple hn
      exact isIso_of_mono_of_nonzero hn) X
  letI counitIso : ∀ Y, IsIso (a.counit.app Y) := fun X =>
    BlockFiniteLengthInduction.isIso_app H Δ ψ a.counit (by
      intro Y hy
      letI : Simple ((𝟭 (CentralCategory H Δ ψ)).obj Y) := simple_of_module H Δ ψ Y hy
      letI : Simple (S.obj Y) := simple_of_module H Δ χ _ (hSs Y hy)
      letI : Simple ((S ⋙ T).obj Y) := simple_of_module H Δ ψ _ (hTs (S.obj Y) (hSs Y hy))
      have hn : a.counit.app Y ≠ 0 := by
        intro hz
        have ht := a.right_triangle_components Y
        rw [hz,Functor.map_zero,comp_zero] at ht
        exact id_nonzero _ ht.symm
      letI : Mono (a.counit.app Y) := mono_of_nonzero_from_simple hn
      exact isIso_of_mono_of_nonzero hn) X
  exact a.toEquivalence

/-- Integral translations in the same facet give mutually inverse functors of the actual blocks. -/
def equivalence (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B (TranslationIntegralFacet.shifted H Δ lam hl)
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (hr : InFaceClosure (rationalPairing H) B (TranslationIntegralFacet.shifted H Δ mu hm)
      (TranslationIntegralFacet.shifted H Δ lam hl)) :
    CentralCategory H Δ (Center.centralCharacter H Δ lam) ≌
      CentralCategory H Δ (Center.centralCharacter H Δ mu) :=
  equivalence_of_simple_module H Δ lam mu (Center.integralWeight_sub H Δ hm hl)
    (Center.integralWeight_sub H Δ hl hm)
    (translation_simple_module H Δ B lam mu hl hm hf hr)
    (translation_simple_module H Δ B mu lam hm hl hr hf)

end BGG.TranslationIntegralEquivalence
