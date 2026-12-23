import BGG.CategoryO.JointClassInclusion

/-! On simple and Verma classes the joint projection either keeps the
corresponding ambient class or annihilates it, according to its label. -/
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


theorem projection_on_pure (M : E) (ν : Wt) (hm : Pure H Δ (lab ν) (bundle H Δ M)) :
    classInclusion H Δ lam (classProjection H Δ lam (GrothendieckGroup.classOf M)) =
      if lab ν = lab lam then GrothendieckGroup.classOf M else 0 := by
  rw [classProjection_apply,classInclusion_apply]
  let A := forget H Δ lam (pick H Δ lam M)
  by_cases he : lab ν = lab lam
  · rw [ite_eq_left he]
    rw [he] at hm
    let e := componentPureIso H Δ (lab lam) (bundle H Δ M) hm
    exact GrothendieckGroup.classOf_eq_of_equiv (M:=A) (N:=M)
      ((categoryOInclusion K L H (nPos H Δ)).mapIso e).toLinearEquiv
  · rw [ite_eq_right he]
    have hz := componentPure_other_isZero H Δ (Ne.symm he) (bundle H Δ M) hm
    have hid := congrArg (fun f => f.hom.hom) ((IsZero.iff_id_eq_zero _).mp hz)
    let : Subsingleton A.carrier := subsingleton_of_forall_eq 0 (fun x => DFunLike.congr_fun hid x)
    exact GrothendieckGroup.classOf_eq_zero_of_subsingleton H Δ A

theorem verma_bundle_pure (ν : Wt) :
    Pure H Δ (lab ν) (bundle H Δ (CharacterObject.verma ν)) := by
  let A := blockVerma H Δ (χ ν) ν rfl
  have hr := rootCosetSubmodule_eq_top_of_cyclic_weight H ν (Verma.generator H Δ ν)
    (HighestWeightQuotient.cartan_generator H (nPos H Δ) ν)
    (HighestWeightQuotient.cyclic H (nPos H Δ) ν)
  change rootCosetSubmodule (M:=A.obj) H (rootCosetOf H ν) = ⊤ at hr
  have hc : Center.centralCharacterSpace (M:=A.obj) (χ ν) = ⊤ :=
    Submodule.eq_top_iff'.mpr (CentralProjectionHom.mem_component H Δ _ A)
  change Center.rootCentralComponent (M:=A.obj) H (rootCosetOf H ν,χ ν) = ⊤
  rw [Center.rootCentralComponent,hr,hc,inf_top_eq]

theorem simple_bundle_pure (ν : Wt) :
    Pure H Δ (lab ν) (bundle H Δ (CharacterObject.simple ν)) := by
  let A := centralSimple H Δ (χ ν) ν rfl
  let : IsSimpleModule U (Verma.SimpleQuotient H Δ ν) := Verma.simpleQuotient_isSimple H Δ ν
  have hg : Submodule.span U ({Verma.simpleGenerator H Δ ν} :
      Set (Verma.SimpleQuotient H Δ ν)) = ⊤ :=
    IsSimpleModule.span_singleton_eq_top _ (Verma.simpleGenerator_ne_zero H Δ ν)
  have hr := rootCosetSubmodule_eq_top_of_cyclic_weight H ν (Verma.simpleGenerator H Δ ν)
    (Verma.simpleGenerator_weight H Δ ν) hg
  change rootCosetSubmodule (M:=A.obj) H (rootCosetOf H ν) = ⊤ at hr
  have hc : Center.centralCharacterSpace (M:=A.obj) (χ ν) = ⊤ :=
    Submodule.eq_top_iff'.mpr (CentralProjectionHom.mem_component H Δ _ A)
  change Center.rootCentralComponent (M:=A.obj) H (rootCosetOf H ν,χ ν) = ⊤
  rw [Center.rootCentralComponent,hr,hc,inf_top_eq]

theorem project_verma_class (ν : Wt) :
    classInclusion H Δ lam (classProjection H Δ lam (GrothendieckGroup.vermaBasis H Δ ν)) =
      if lab ν = lab lam then GrothendieckGroup.vermaBasis H Δ ν else 0 := by
  rw [GrothendieckGroup.vermaBasis_apply]
  exact projection_on_pure H Δ lam _ ν (verma_bundle_pure H Δ ν)

theorem project_simple_class (ν : Wt) :
    classInclusion H Δ lam (classProjection H Δ lam (GrothendieckGroup.simpleBasis H Δ ν)) =
      if lab ν = lab lam then GrothendieckGroup.simpleBasis H Δ ν else 0 := by
  rw [GrothendieckGroup.simpleBasis_apply]
  exact projection_on_pure H Δ lam _ ν (simple_bundle_pure H Δ ν)

end BGG.TranslationBlockClasses
