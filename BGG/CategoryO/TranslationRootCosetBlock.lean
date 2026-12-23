import BGG.CategoryO.TranslationRootCosetEquivalence
import BGG.CategoryO.JointComponentExact
import BGG.CategoryO.JointFamilies
import BGG.Center.RootCosetMorphisms

/-! Same-facet equivalence on the actual joint root-coset and central-character blocks. -/

noncomputable section

namespace BGG.TranslationRootCosetBlock

open CategoryTheory CategoryTheory.Limits LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO TranslationFunctors TranslationIntegralEquivalence
open Weight JointComponentMaps JointFamilies Weight.RationalIntegralSubsystem
open TranslationRootCosetFacet Verma.FiniteSimpleRationalNorm
attribute [local instance] Verma.FiniteSimpleRationalNorm.weightRat Verma.FiniteSimpleRationalNorm.cartanRat
open scoped ModuleCat.Algebra Classical

universe u

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (Δ : (rootSystem H).Base)

local notation "P" => rationalPairing H
local notation "ρ" => Center.rho H Δ
local notation "W" => RootPairing.weylGroup (rootSystem H)
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "Label" => RootCoset H × (Subalgebra.center K U →ₐ[K] K)
local notation "O" => CategoryO K L H (nPos H Δ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- The canonical label of the block containing the given highest weight. -/
def label (lam : H →ₗ[K] K) : Label := (rootCosetOf H lam,Center.centralCharacter H Δ lam)

/-- A joint block is the full subcategory of its central category consisting of pure components. -/
def property (lam : H →ₗ[K] K) :
    ObjectProperty (CentralCategory H Δ (Center.centralCharacter H Δ lam)) :=
  fun X => Pure H Δ (label H Δ lam) ((centralCategoryToO H Δ (Center.centralCharacter H Δ lam)).obj X)

abbrev Block (lam : H →ₗ[K] K) := (property H Δ lam).FullSubcategory

/-- Purity holds exactly when the inclusion of the designated component is an isomorphism. -/
theorem pure_iff_isIso (p : Label) (X : O) : Pure H Δ p X ↔ IsIso ((componentInclusion H Δ p).app X) := by
  constructor
  · intro h
    exact (componentPureIso H Δ p X h).isIso_hom
  · intro h
    letI := h
    have hsurj := (categoryO_epi_iff_surjective H (nPos H Δ) ((componentInclusion H Δ p).app X)).mp inferInstance
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := hsurj y
    exact x.property

/-- An isomorphism carries a pure joint component to a pure joint component of the same label. -/
theorem pure_of_iso (p : Label) {X Y : CategoryO.{u,u,u} K L H (nPos H Δ)} (e : X ≅ Y) (h : Pure H Δ p X) : Pure H Δ p Y := by
  have hf := (categoryO_epi_iff_surjective H (nPos H Δ) e.hom).mp inferInstance
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := hf y
  have hx : x ∈ Center.rootCentralComponent (M := X.obj) H p := by rw [h]; trivial
  exact preserves H e.hom.hom.hom p x hx

/-- A highest-weight simple is pure at its actual joint label. -/
theorem orbitSimple_pure (lam : H →ₗ[K] K) (w : W) :
    Pure H Δ (rootCosetOf H (Center.dotAction H Δ w.val lam),Center.centralCharacter H Δ lam)
      ((centralCategoryToO H Δ (Center.centralCharacter H Δ lam)).obj (orbitSimple H Δ lam w)) := by
  let ν := Center.dotAction H Δ w.val lam
  let X := orbitSimple H Δ lam w
  letI : IsSimpleModule U (Verma.SimpleQuotient H Δ ν) := Verma.simpleQuotient_isSimple H Δ ν
  have hgen : Submodule.span U ({Verma.simpleGenerator H Δ ν} : Set (Verma.SimpleQuotient H Δ ν)) = ⊤ :=
    IsSimpleModule.span_singleton_eq_top _ (Verma.simpleGenerator_ne_zero H Δ ν)
  have hr := rootCosetSubmodule_eq_top_of_cyclic_weight H ν (Verma.simpleGenerator H Δ ν)
    (Verma.simpleGenerator_weight H Δ ν) hgen
  change rootCosetSubmodule (M := X.obj) H (rootCosetOf H ν) = ⊤ at hr
  have hc : Center.centralCharacterSpace (M := X.obj) (Center.centralCharacter H Δ lam) = ⊤ :=
    Submodule.eq_top_iff'.mpr (CentralProjectionHom.mem_component H Δ _ X)
  change Center.rootCentralComponent (M := X.obj) H (rootCosetOf H ν,Center.centralCharacter H Δ lam) = ⊤
  unfold Center.rootCentralComponent
  rw [hr,hc,inf_top_eq]

/-- Matching cosets of dot translates are detected by the shifted stabilizer subgroup. -/
theorem dot_coset_iff (lam : H →ₗ[K] K) (w : W) :
    rootCosetOf H (Center.dotAction H Δ w.val lam) = rootCosetOf H lam ↔
      w.val ∈ rootCosetStabilizer H (lam+ρ) := by
  rw [rootCosetOf_eq_iff,mem_rootCosetStabilizer_iff]
  have he : Center.dotAction H Δ w.val lam-lam = w.val.weightEquiv (lam+ρ)-(lam+ρ) := by
    change w.val.weightEquiv (lam+ρ)-ρ-lam = _
    abel
  rw [he]
  exact ⟨fun h => ⟨w.property,h⟩,And.right⟩

/-- If matching orbit simples are preserved, the actual translation takes the whole joint
source block into the matching joint target block. -/
theorem map_pure (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
    (he : ∀ w, Nonempty ((translation H Δ lam mu h).obj (orbitSimple H Δ lam w) ≅ orbitSimple H Δ mu w))
    (X : CentralCategory H Δ (Center.centralCharacter H Δ lam)) (hX : property H Δ lam X) :
    property H Δ mu ((translation H Δ lam mu h).obj X) := by
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let p := label H Δ lam
  let q := label H Δ mu
  let J := centralCategoryToO H Δ χ
  let I := centralCategoryToO H Δ ψ
  let A := projection H Δ χ
  let T := translation H Δ lam mu h
  let d := CentralProjectionHom.projectionLeft H Δ χ
  let e := CentralProjectionHom.projectionRight H Δ χ
  let a := TranslationAdjunction.adjunction H Δ lam mu h (TranslationAdjunction.reverseCompatible H Δ lam mu h)
  let b := TranslationAdjunction.adjunction H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h) h
  letI : J.IsLeftAdjoint := e.isLeftAdjoint
  letI : J.IsRightAdjoint := d.isRightAdjoint
  letI : A.IsLeftAdjoint := d.isLeftAdjoint
  letI : A.IsRightAdjoint := e.isRightAdjoint
  letI : T.IsLeftAdjoint := a.isLeftAdjoint
  letI : T.IsRightAdjoint := b.isRightAdjoint
  letI : I.IsLeftAdjoint := (CentralProjectionHom.projectionRight H Δ ψ).isLeftAdjoint
  letI : I.IsRightAdjoint := (CentralProjectionHom.projectionLeft H Δ ψ).isRightAdjoint
  let F : CentralCategory H Δ χ ⥤ O := J ⋙ componentFunctor H Δ p ⋙ A ⋙ T ⋙ I
  let c : F ⋙ componentFunctor H Δ q ⟶ F := Functor.whiskerLeft F (componentInclusion H Δ q) ≫ F.rightUnitor.hom
  have eval (Y : CentralCategory H Δ χ) (hY : Pure H Δ p (J.obj Y)) :
      F.obj Y ≅ I.obj (T.obj Y) := by
    let t : A.obj (J.obj Y) ≅ Y := asIso (d.counit.app Y)
    exact (A ⋙ T ⋙ I).mapIso (componentPureIso H Δ p (J.obj Y) hY) ≪≫ (T ⋙ I).mapIso t
  have hf : IsIso (c.app X) := BlockFiniteLengthInduction.isIso_app H Δ χ c (by
    intro Y hY
    obtain ⟨w,⟨eY⟩⟩ := simple_is_orbit H Δ lam Y hY
    let S := orbitSimple H Δ lam w
    let p' : Label := (rootCosetOf H (Center.dotAction H Δ w.val lam),χ)
    have hp' : Pure H Δ p' (J.obj S) := orbitSimple_pure H Δ lam w
    change IsIso ((componentInclusion H Δ q).app (F.obj Y))
    by_cases hw : rootCosetOf H (Center.dotAction H Δ w.val lam) = rootCosetOf H lam
    · have hlabel : p' = p := by dsimp only [p',p,label]; rw [hw]
      have hu := (dot_coset_iff H Δ lam w).mp hw
      have hshift : (mu+ρ)-(lam+ρ) = mu-lam := by abel
      rw [rootCosetStabilizer_eq_of_compatible H Δ (lam+ρ) (mu+ρ) (by rwa [hshift])] at hu
      have hmu := (dot_coset_iff H Δ mu w).mpr hu
      have hq : Pure H Δ q (I.obj (orbitSimple H Δ mu w)) := by
        have htmp := orbitSimple_pure H Δ mu w
        rw [hmu] at htmp
        exact htmp
      obtain ⟨eS⟩ := he w
      let eF : F.obj Y ≅ I.obj (orbitSimple H Δ mu w) :=
        F.mapIso eY ≪≫ eval S (hlabel ▸ hp') ≪≫ I.mapIso eS
      exact (pure_iff_isIso H Δ q _).mp (pure_of_iso H Δ q eF.symm hq)
    · have hne : p ≠ p' := fun h' => hw (congrArg Prod.fst h').symm
      have hp0 := componentPure_other_isZero H Δ hne (J.obj S) hp'
      have hF0 : IsZero (F.obj S) := Functor.map_isZero (A ⋙ T ⋙ I) hp0
      have hY0 : IsZero (F.obj Y) := hF0.of_iso (F.mapIso eY)
      exact (Functor.map_isZero (componentFunctor H Δ q) hY0).isIso hY0 _) X
  exact pure_of_iso H Δ q (eval X hX) ((pure_iff_isIso H Δ q _).mpr hf)

/-- In the same relative face, restrict the central equivalence to the actual joint blocks. -/
def equivalence (B : (P).Base) (lam mu : H →ₗ[K] K)
    (h : Center.IntegralWeight H Δ (mu-lam)) (h' : Center.IntegralWeight H Δ (lam-mu))
    (C : (system H (lam+ρ)).Base) (D : (system H (mu+ρ)).Base)
    (hf : InFace H Δ lam mu C) (hr : InFace H Δ mu lam D) :
    Block H Δ lam ≌ Block H Δ mu := by
  let e := TranslationRootCosetEquivalence.equivalence H Δ B lam mu h h' C D hf hr
  let F := (property H Δ mu).lift ((property H Δ lam).ι ⋙ e.functor) fun X =>
    map_pure H Δ lam mu h (TranslationRootCosetEquivalence.simple_iso H Δ B lam mu h h' C D hf hr)
      X.obj X.property
  let G := (property H Δ lam).lift ((property H Δ mu).ι ⋙ e.inverse) fun X =>
    map_pure H Δ mu lam h' (TranslationRootCosetEquivalence.simple_iso H Δ B mu lam h' h D C hr hf)
      X.obj X.property
  exact
    { functor := F
      inverse := G
      unitIso := NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (e.unitIso.app X.obj))
        (fun f => ObjectProperty.hom_ext (property H Δ lam) (e.unitIso.hom.naturality f.hom))
      counitIso := NatIso.ofComponents (fun Y => ObjectProperty.isoMk _ (e.counitIso.app Y.obj))
        (fun f => ObjectProperty.hom_ext (property H Δ mu) (e.counitIso.hom.naturality f.hom))
      functor_unitIso_comp := fun X => ObjectProperty.hom_ext (property H Δ mu) (e.functor_unitIso_comp X.obj) }

end BGG.TranslationRootCosetBlock