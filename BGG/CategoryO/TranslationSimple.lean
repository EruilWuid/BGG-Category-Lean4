import BGG.CategoryO.TranslationDuality
import BGG.CategoryO.TranslationIntegralFacet
import BGG.CategoryO.VermaDualImage
import BGG.CategoryO.CentralProjective

/-! Translation of a simple highest-weight module into the closure of an integral facet. -/
noncomputable section
namespace BGG.TranslationSimple
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular BGG.CategoryO
open TranslationFunctors TranslationVermaFiltration
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra
universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
set_option maxHeartbeats 2400000

private theorem inclusion_epi
    {χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K}
    {X Y : CentralCategory H Δ χ} (f : X ⟶ Y) [Epi f] :
    Epi ((centralCategoryToO H Δ χ).map f) := by
  apply (categoryOInclusion K L H (nPos H Δ)).epi_of_epi_map
  change Epi ((centralCategoryInclusion H Δ χ).map f)
  infer_instance

private theorem inclusion_mono
    {χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K}
    {X Y : CentralCategory H Δ χ} (f : X ⟶ Y) [Mono f] :
    Mono ((centralCategoryToO H Δ χ).map f) := by
  apply (categoryOInclusion K L H (nPos H Δ)).mono_of_mono_map
  change Mono ((centralCategoryInclusion H Δ χ).map f)
  infer_instance

/-- If translation sends the orbit Verma to the indicated target Verma, the simple
translates either to zero or to the indicated target simple. -/
theorem isZero_or_simple_of_verma_iso (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (w : (rootSystem H).weylGroup)
    (he : Nonempty ((translation H Δ lam mu h).obj
      (blockVerma H Δ (Center.centralCharacter H Δ lam) (Center.dotAction H Δ w.val lam)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))) ≅
      blockVerma H Δ (Center.centralCharacter H Δ mu) (Center.dotAction H Δ w.val mu)
        (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu)))) :
    let η := Center.dotAction H Δ w.val lam
    let ν := Center.dotAction H Δ w.val mu
    let S := centralSimple H Δ (Center.centralCharacter H Δ lam) η
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    let X := (centralCategoryToO H Δ (Center.centralCharacter H Δ mu)).obj
      ((translation H Δ lam mu h).obj S)
    IsZero X ∨ Nonempty (X ≅ NativeVermaExtensions.simpleObj H Δ ν) := by
  classical
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let η := Center.dotAction H Δ w.val lam
  let ν := Center.dotAction H Δ w.val mu
  let hc : Center.centralCharacter H Δ η = χ :=
    AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)
  let V := blockVerma H Δ χ η hc
  let S := centralSimple H Δ χ η hc
  let T := translation H Δ lam mu h
  let I := centralCategoryToO H Δ χ
  let J := centralCategoryToO H Δ ψ
  let τ := Chevalley.rootAntiInvolution H Δ
  let hτ := Chevalley.rootAntiInvolution_cartan H Δ
  let D := CategoryODuality.functor H Δ τ hτ
  let Dχ := CentralDuality.blockFunctor H Δ τ hτ χ
  letI : D.IsEquivalence := CategoryODuality.functor_isEquivalence H Δ τ hτ
  letI : Dχ.IsEquivalence := (CentralDuality.blockEquivalence H Δ τ hτ χ).isEquivalence_functor
  letI : T.IsLeftAdjoint :=
    (TranslationAdjunction.adjunction H Δ lam mu h (TranslationAdjunction.reverseCompatible H Δ lam mu h)).isLeftAdjoint
  letI : T.IsRightAdjoint :=
    (TranslationAdjunction.adjunction H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h) h).isRightAdjoint
  let q : V ⟶ S := ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ η).mkQ)
  letI : Epi q := by
    apply (centralCategoryInclusion H Δ χ).epi_of_epi_map
    apply (ModuleCat.epi_iff_surjective _).mpr
    exact (Verma.maximalSubmodule H Δ η).mkQ_surjective
  let s : Dχ.obj (Opposite.op S) ≅ S :=
    I.preimageIso (StandardFiltrationCriterion.simpleDualIso H Δ τ hτ η)
  let i : S ⟶ Dχ.obj (Opposite.op V) := s.inv ≫ Dχ.map q.op
  letI : Mono i := by dsimp only [i]; infer_instance
  obtain ⟨e⟩ := he
  let e' : J.obj (T.obj V) ≅ NativeVermaExtensions.vermaObj H Δ ν := J.mapIso e
  let j := TranslationDuality.translationDualIso H Δ τ hτ lam mu h
  let f : NativeVermaExtensions.vermaObj H Δ ν ⟶ J.obj (T.obj S) :=
    e'.inv ≫ J.map (T.map q)
  let comparison : J.obj (T.obj (Dχ.obj (Opposite.op V))) ≅
      HighestWeightDuality.dualVermaObj H Δ τ hτ ν :=
    J.mapIso (j.app (Opposite.op V)) ≪≫ D.mapIso e'.symm.op
  let g : J.obj (T.obj S) ⟶ HighestWeightDuality.dualVermaObj H Δ τ hτ ν :=
    J.map (T.map i) ≫ comparison.hom
  letI : Epi (J.map (T.map q)) := inclusion_epi H Δ _
  letI : Mono (J.map (T.map i)) := inclusion_mono H Δ _
  letI : Epi f := by dsimp only [f]; infer_instance
  letI : IsIso comparison.hom := comparison.isIso_hom
  letI : Mono comparison.hom := IsIso.mono_of_iso _
  letI : Mono g := mono_comp (J.map (T.map i)) comparison.hom
  exact VermaDualImage.isZero_or_simple H Δ τ hτ ν (J.obj (T.obj S)) f g

/-- The integral form of Humphreys §7.7. Translation into the facet closure sends an
actual simple either to zero or to the simple at the matching translated weight. -/
theorem isZero_or_simple (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hl : Center.IntegralWeight H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B (TranslationIntegralFacet.shifted H Δ lam hl)
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (w : (rootSystem H).weylGroup) :
    let η := Center.dotAction H Δ w.val lam
    let ν := Center.dotAction H Δ w.val mu
    let S := centralSimple H Δ (Center.centralCharacter H Δ lam) η
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    let X := (centralCategoryToO H Δ (Center.centralCharacter H Δ mu)).obj
      ((translation H Δ lam mu (Center.integralWeight_sub H Δ hm hl)).obj S)
    IsZero X ∨ Nonempty (X ≅ NativeVermaExtensions.simpleObj H Δ ν) :=
  isZero_or_simple_of_verma_iso H Δ lam mu (Center.integralWeight_sub H Δ hm hl) w
    (TranslationIntegralFacet.translated_verma H Δ B lam mu hl hm hf w)

end BGG.TranslationSimple
