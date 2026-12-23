import BGG.CategoryO.JointClassProjection

/-! A retraction on the exact-sequence groups. Joint classes embed in
the ambient Grothendieck group, with image the corresponding direct summand. -/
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
open JointComponentMaps
local notation "lab" => TranslationRootCosetBlock.label H Δ
local notation "G" => GrothendieckGroup H Δ
local notation "E" => CharacterObject H Δ
variable (lam : H →ₗ[K] K)
local notation "K₀" => KZero H Δ lam
local notation "π" => JointComponentMaps.componentFunctor H Δ (lab lam)


def forget (X : B lam) : E := CharacterObject.of X.obj.property.1

def classInclusion : (K₀) →ₗ[ℤ] (G) := by
  let c := fun X : B lam => GrothendieckGroup.classOf (forget H Δ lam X)
  let f := Finsupp.linearCombination ℤ c
  have hf (X : B lam) : f (Finsupp.single X 1) = c X := by simp [f]
  refine (FullSubcategoryKZero.relations (propB lam)).liftQ f (Submodule.span_le.mpr ?_)
  intro z hz
  change f z = 0
  let I := centralCategoryInclusion H Δ (χ lam)
  let : I.Additive := { map_add := rfl }
  cases hz with
  | iso X Y e =>
    rw [map_sub,hf,hf,sub_eq_zero]
    exact GrothendieckGroup.classOf_eq_of_equiv (M := forget H Δ lam X)
      (N := forget H Δ lam Y) (I.mapIso e).toLinearEquiv
  | exact X Y Z i q hz hs =>
    rw [map_sub,map_sub,hf,hf,hf,sub_sub,sub_eq_zero]
    have h := hs.map_of_exact I
    exact GrothendieckGroup.classOf_add_of_exact
      (M := forget H Δ lam X) (N := forget H Δ lam Y) (P := forget H Δ lam Z)
      i.hom.hom q.hom.hom
      ((ModuleCat.mono_iff_injective _).mp h.mono_f)
      ((ModuleCat.epi_iff_surjective _).mp h.epi_g)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact)

omit [IsAlgClosed K] in
theorem classInclusion_apply (X : B lam) :
    classInclusion H Δ lam (classOf H Δ lam X) = GrothendieckGroup.classOf (forget H Δ lam X) := by
  simp [classInclusion,classOf,FullSubcategoryKZero.cls]

theorem pick_forget (X : B lam) :
    classOf H Δ lam (pick H Δ lam (forget H Δ lam X)) = classOf H Δ lam X := by
  let A := (J (χ lam)).obj X.obj
  have hA : Pure H Δ (lab lam) A := X.property
  let e := (categoryOInclusion K L H (nPos H Δ)).mapIso (componentPureIso H Δ (lab lam) A hA)
  exact FullSubcategoryKZero.cls_iso _ (pick H Δ lam (forget H Δ lam X)) X
    (ObjectProperty.isoMk _ e)

theorem retraction :
    (classProjection H Δ lam).comp (classInclusion H Δ lam) = LinearMap.id := by
  apply FullSubcategoryKZero.ext
  intro X
  change classProjection H Δ lam (classInclusion H Δ lam (classOf H Δ lam X)) = classOf H Δ lam X
  rw [classInclusion_apply,classProjection_apply,pick_forget]

theorem classInclusion_injective : Function.Injective (classInclusion H Δ lam) :=
  (show Function.LeftInverse (classProjection H Δ lam) (classInclusion H Δ lam) from
    fun x => LinearMap.congr_fun (retraction H Δ lam) x).injective

theorem classProjection_surjective : Function.Surjective (classProjection H Δ lam) :=
  fun x => ⟨classInclusion H Δ lam x, LinearMap.congr_fun (retraction H Δ lam) x⟩

end BGG.TranslationBlockClasses
