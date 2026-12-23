import BGG.CategoryO.TranslationBlockClasses
import BGG.CategoryO.Grothendieck

/-! Projection of the ambient Grothendieck group to the exact-sequence
group of one joint root-coset and central block. -/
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


def bundle (M : E) : CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ⟨ModuleCat.of U M,categoryOProperty_of_isInCategoryO H Δ M.isInO⟩

def ofPure (X : O) (hx : Pure H Δ (lab lam) X) : B lam := by
  have hc : Center.centralCharacterSpace (M:=X.obj) (χ lam) = ⊤ := by
    apply top_unique
    exact (show ⊤ ≤ Center.rootCentralComponent (M:=X.obj) H (lab lam) from hx.ge).trans inf_le_right
  have hz : HasGeneralizedCentralCharacter (χ lam) X.obj := by
    intro z x
    exact (mem_centralCharacterSpace_iff_smul X.obj (χ lam) x).mp (by rw [hc];trivial) z
  exact ⟨⟨X.obj,X.property,hz⟩,hx⟩

def pick (M : E) : B lam :=
  ofPure H Δ lam ((π).obj (bundle H Δ M)) (component_pure H Δ _ _)

theorem pick_iso (M N : E) (e : M ≃ₗ[U] N) :
    classOf H Δ lam (pick H Δ lam M) = classOf H Δ lam (pick H Δ lam N) := by
  let a : bundle H Δ M ≅ bundle H Δ N := ObjectProperty.isoMk _ e.toModuleIso
  let b := (categoryOInclusion K L H (nPos H Δ)).mapIso ((π).mapIso a)
  exact FullSubcategoryKZero.cls_iso (propB lam) (pick H Δ lam M) (pick H Δ lam N)
    (ObjectProperty.isoMk _ b)

theorem pick_exact (M N Q : E) (f : M →ₗ[U] N) (g : N →ₗ[U] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g) (he : Function.Exact f g) :
    classOf H Δ lam (pick H Δ lam N) =
      classOf H Δ lam (pick H Δ lam M) + classOf H Δ lam (pick H Δ lam Q) := by
  let f' : (bundle H Δ M).obj →ₗ[U] (bundle H Δ N).obj := f
  let g' : (bundle H Δ N).obj →ₗ[U] (bundle H Δ Q).obj := g
  obtain ⟨hi,hp,hex⟩ := shortExact_restrict H Δ (bundle H Δ M).property
    (bundle H Δ N).property (bundle H Δ Q).property f' g' hf hg he (lab lam)
  let i : (pick H Δ lam M).obj ⟶ (pick H Δ lam N).obj :=
    ObjectProperty.homMk (ModuleCat.ofHom (JointComponentMaps.restrict H f' (lab lam)))
  let p : (pick H Δ lam N).obj ⟶ (pick H Δ lam Q).obj :=
    ObjectProperty.homMk (ModuleCat.ofHom (JointComponentMaps.restrict H g' (lab lam)))
  have hz : i ≫ p = 0 := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    exact hex.linearMap_comp_eq_zero
  refine FullSubcategoryKZero.cls_exact (propB lam) _ _ _ i p hz ?_
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful (centralCategoryInclusion H Δ (χ lam))
  exact ModuleCat.shortComplex_shortExact _ hex hi hp

theorem projection_exists :
    ∃ f : (G) →ₗ[ℤ] (K₀), ∀ M : E, f (GrothendieckGroup.classOf M) =
      classOf H Δ lam (pick H Δ lam M) :=
  (GrothendieckGroup.existsUnique_lift H Δ (fun M => classOf H Δ lam (pick H Δ lam M))
    (pick_iso H Δ lam) (pick_exact H Δ lam)).exists

def classProjection : (G) →ₗ[ℤ] (K₀) := (projection_exists H Δ lam).choose

theorem classProjection_apply (M : E) :
    classProjection H Δ lam (GrothendieckGroup.classOf M) = classOf H Δ lam (pick H Δ lam M) :=
  (projection_exists H Δ lam).choose_spec M

end BGG.TranslationBlockClasses
