import BGG.CategoryO.CentralBlockClosure
import BGG.CategoryO.Abelian

/-! The actual abelian generalized-central-character subcategory of category O. -/
noncomputable section
namespace BGG.CategoryO
open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)
  (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)
local instance : IsNoetherianRing (UniversalEnvelopingAlgebra K L) := enveloping_isNoetherianRing

/-- The central-block predicate, bundled as an object property. -/
abbrev centralCategoryProperty : ObjectProperty (ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) :=
  centralBlockProperty H Δ χ

instance centralBlockProperty_closedUnderQuotients :
    (centralCategoryProperty H Δ χ).IsClosedUnderQuotients where
  prop_of_epi f _ h := by
    have hf := (ModuleCat.epi_iff_surjective f).mp inferInstance
    exact ⟨categoryOProperty_of_surjective K L H (nPos H Δ) f hf h.1,
      HasGeneralizedCentralCharacter.of_surjective χ f.hom hf h.2⟩

instance centralBlockProperty_closedUnderSubobjects :
    (centralCategoryProperty H Δ χ).IsClosedUnderSubobjects where
  prop_of_mono f _ h := by
    have hf := (ModuleCat.mono_iff_injective f).mp inferInstance
    exact ⟨categoryOProperty_of_injective K L H (nPos H Δ) f hf h.1,
      HasGeneralizedCentralCharacter.of_injective χ f.hom hf h.2⟩

theorem centralBlockProperty_prod (X Y : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    (hX : centralBlockProperty H Δ χ X) (hY : centralBlockProperty H Δ χ Y) :
    centralBlockProperty H Δ χ (ModuleCat.of (UniversalEnvelopingAlgebra K L) (X × Y)) :=
  ⟨categoryOProperty_prod K L H (nPos H Δ) X Y hX.1 hY.1,
    HasGeneralizedCentralCharacter.prod χ hX.2 hY.2⟩

instance centralBlockProperty_containsZero : (centralCategoryProperty H Δ χ).ContainsZero where
  exists_zero := by
    refine ⟨ModuleCat.of (UniversalEnvelopingAlgebra K L) PUnit,
      ModuleCat.isZero_of_subsingleton _,?_,?_⟩
    · change IsInCategoryO K L H (nPos H Δ) PUnit
      dsimp [IsInCategoryO]
      exact ⟨inferInstance,Subsingleton.elim _ _,fun _ => inferInstance⟩
    · intro z m
      exact ⟨0,Subsingleton.elim _ _⟩

instance centralBlockProperty_closedUnderBinaryProducts :
    (centralCategoryProperty H Δ χ).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine (centralCategoryProperty H Δ χ).prop_of_iso ?_
      (centralBlockProperty_prod H Δ χ _ _
        (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact IsLimit.conePointUniqueUpToIso (ModuleCat.binaryProductLimitCone _ _).isLimit
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)

instance centralBlockProperty_closedUnderFiniteProducts :
    (centralCategoryProperty H Δ χ).IsClosedUnderFiniteProducts := .mk'

/-- The full subcategory of actual enveloping modules in O with generalized character χ. -/
abbrev CentralCategory := (centralCategoryProperty H Δ χ).FullSubcategory

/-- Its actual fully faithful module inclusion. -/
def centralCategoryInclusion : CentralCategory H Δ χ ⥤
    ModuleCat.{u} (UniversalEnvelopingAlgebra K L) := (centralCategoryProperty H Δ χ).ι

instance : (centralCategoryInclusion H Δ χ).Full :=
  inferInstanceAs ((centralCategoryProperty H Δ χ).ι.Full)
instance : (centralCategoryInclusion H Δ χ).Faithful :=
  inferInstanceAs ((centralCategoryProperty H Δ χ).ι.Faithful)

/-- The central-character category is abelian by the proved submodule and quotient closure. -/
instance centralCategoryAbelian : Abelian (CentralCategory H Δ χ) := inferInstance

/-- Kernels and all finite limits agree with those of enveloping modules. -/
instance centralCategoryInclusion_preservesFiniteLimits :
    PreservesFiniteLimits (centralCategoryInclusion H Δ χ) := by
  letI : ∀ {X Y : CentralCategory H Δ χ} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (centralCategoryInclusion H Δ χ) :=
    fun f => (centralCategoryProperty H Δ χ).preservesKernels_ι f
  exact Functor.preservesFiniteLimits_of_preservesKernels _

/-- Cokernels and all finite colimits agree with those of enveloping modules. -/
instance centralCategoryInclusion_preservesFiniteColimits :
    PreservesFiniteColimits (centralCategoryInclusion H Δ χ) := by
  letI : ∀ {X Y : CentralCategory H Δ χ} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (centralCategoryInclusion H Δ χ) :=
    fun f => (centralCategoryProperty H Δ χ).preservesCokernels_ι f
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- The full inclusion of the central-character category into the actual whole O. -/
def centralCategoryToO : CentralCategory H Δ χ ⥤ CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ObjectProperty.ιOfLE (fun _ h => h.1)

instance : (centralCategoryToO H Δ χ).Full :=
  inferInstanceAs ((ObjectProperty.ιOfLE (P:=centralCategoryProperty H Δ χ)
    (P':=categoryOProperty K L H (nPos H Δ)) (fun _ h => h.1)).Full)
instance : (centralCategoryToO H Δ χ).Faithful :=
  inferInstanceAs ((ObjectProperty.ιOfLE (P:=centralCategoryProperty H Δ χ)
    (P':=categoryOProperty K L H (nPos H Δ)) (fun _ h => h.1)).Faithful)

end BGG.CategoryO
