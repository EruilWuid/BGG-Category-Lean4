import BGG.CategoryO.TranslationTransitivity
import BGG.CategoryO.TranslationHomological
import BGG.CategoryO.JointBasisTranslation

/-! Split an individual central category into its actual root cosets.
Both natural maps are isomorphisms on the matching Verma modules. -/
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

open JointComponentMaps JointFamilies
variable (lam : H →ₗ[K] K) (r : RootCoset H)
local notation "D" => CentralCategory H Δ (Center.centralCharacter H Δ lam)
local notation "lab" => (r, Center.centralCharacter H Δ lam)


def part : (D) ⥤ (D) where
  obj X := by
    let P := Center.rootCentralComponent (M:=X.obj) H (lab)
    exact ⟨ModuleCat.of U P,centralBlockProperty_submodule H Δ _ X.obj X.property P⟩
  map f := ObjectProperty.homMk (ModuleCat.ofHom (JointComponentMaps.restrict H f.hom.hom (lab)))
  map_id _ := by
    apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
    intro x
    exact Subtype.ext rfl

local notation "P" => part H Δ lam r

def into : (P) ⟶ 𝟭 (D) where
  app X := ObjectProperty.homMk (ModuleCat.ofHom (Center.rootCentralComponent (M:=X.obj) H (lab)).subtype)
  naturality _ _ _ := by
    apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
    intro x;rfl

def onto : 𝟭 (D) ⟶ (P) where
  app X := ObjectProperty.homMk (ModuleCat.ofHom (JointComponentMaps.projection H Δ X.property.1 (lab)))
  naturality X Y f := by
    apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
    exact projection_natural H Δ X.property.1 Y.property.1 f.hom.hom (lab)

theorem into_onto : into H Δ lam r ≫ onto H Δ lam r = 𝟙 (P) := by
  apply NatTrans.ext
  funext X
  apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
  exact projection_same H Δ X.property.1 (lab)

instance partLimits : PreservesFiniteLimits (P) := by
  let : PreservesLimits (P) := JointComponentExact.split_preservesLimits (P) _ _ (into_onto H Δ lam r)
  infer_instance

instance partColimits : PreservesFiniteColimits (P) := by
  let : PreservesColimits (P) := JointComponentExact.split_preservesColimits (P) _ _ (into_onto H Δ lam r)
  infer_instance

theorem verma_pure (w : W) : Pure H Δ (q (dot w.val lam),χ lam) (((incl) lam).obj (V lam w)) := by
  have hc : χ (dot w.val lam) = χ lam := AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam)
  have hp := TranslationBlockClasses.verma_bundle_pure H Δ (dot w.val lam)
  unfold TranslationRootCosetBlock.label at hp
  rw [hc] at hp
  exact hp

theorem verma_part_iso (w : W) (hw : q (dot w.val lam) = r) :
    IsIso ((into H Δ lam r).app (V lam w)) ∧ IsIso ((onto H Δ lam r).app (V lam w)) := by
  let X := V lam w
  have he : Center.rootCentralComponent (M:=X.obj) H (lab) = ⊤ := by
    rw [← hw]
    exact verma_pure H Δ lam w
  let a := (into H Δ lam r).app X
  let b := (onto H Δ lam r).app X
  have hab : a ≫ b = 𝟙 _ := congrArg (fun t => t.app X) (into_onto H Δ lam r)
  have hba : b ≫ a = 𝟙 X := by
    apply ObjectProperty.hom_ext;apply ModuleCat.hom_ext;apply LinearMap.ext
    intro x
    let z : Center.rootCentralComponent (M:=X.obj) H (lab) := ⟨x,by rw [he];trivial⟩
    exact congrArg Subtype.val (projection_same H Δ X.property.1 (lab) z)
  exact ⟨⟨b,hab,hba⟩,⟨a,hba,hab⟩⟩

theorem verma_other_zero (w : W) (hw : q (dot w.val lam) ≠ r) :
    IsZero ((P).obj (V lam w)) := by
  have hn : (lab) ≠ (q (dot w.val lam),χ lam) := fun e => hw (congrArg Prod.fst e).symm
  have hz := componentPure_other_isZero H Δ hn _ (verma_pure H Δ lam w)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ObjectProperty.hom_ext
  exact congrArg (fun f => f.hom) ((IsZero.iff_id_eq_zero _).mp hz)

end BGG.TranslationComposition
