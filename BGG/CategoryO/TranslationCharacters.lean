import BGG.CategoryO.Grothendieck
import BGG.CategoryO.CentralProjectionHom
import BGG.CategoryO.DualityCharacter
import BGG.CategoryO.TranslationWallSurvival

/-! Regular integral character formulas descend to face closures by summing over the weight fibers. -/
noncomputable section

namespace BGG.TranslationCharacters

open CategoryTheory CategoryTheory.Limits Module LieAlgebra.IsKilling BGG.Lie.RootTriangular
open BGG.CategoryO
open TranslationFunctors TranslationVermaFiltration TranslationIntegralEquivalence
open Weight.RationalWeylDistance Verma.FiniteSimpleRationalNorm
open scoped ModuleCat.Algebra Classical

universe u
variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasTrivialRadical K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] (Δ : (rootSystem H).Base)

local notation "U" => UniversalEnvelopingAlgebra K L
local notation "W" => RootPairing.weylGroup (rootSystem H)
set_option maxHeartbeats 3400000

private def ofCharacterObject (M : CharacterObject H Δ) : CategoryO.{u,u,u} K L H (nPos H Δ) :=
  ⟨ModuleCat.of U M, categoryOProperty_of_isInCategoryO H Δ M.isInO⟩

/-- The character of the underlying module, as an element of the character lattice. -/
def objCharacter (X : CategoryO.{u,u,u} K L H (nPos H Δ)) : characterLattice H Δ :=
  (CharacterObject.of X.property).character

private theorem objCharacter_ofCharacterObject (M : CharacterObject H Δ) :
    objCharacter H Δ (ofCharacterObject H Δ M) = M.character := by
  apply Subtype.ext
  exact CategoryODuality.formalCharacter_bundle H M.carrier

/-- Isomorphic objects have identical characters in the lattice. -/
theorem objCharacter_eq_of_iso {X Y : CategoryO.{u,u,u} K L H (nPos H Δ)} (e : X ≅ Y) :
    objCharacter H Δ X = objCharacter H Δ Y := by
  apply Subtype.ext
  exact formalCharacter_eq_of_equiv ((categoryOInclusion K L H (nPos H Δ)).mapIso e).toLinearEquiv

/-- Any exact endofunctor of the actual category induces a linear map on its character lattice. -/
theorem exists_characterMap
    (F : CategoryO.{u,u,u} K L H (nPos H Δ) ⥤ CategoryO.{u,u,u} K L H (nPos H Δ))
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    ∃ φ : characterLattice H Δ →ₗ[ℤ] characterLattice H Δ,
      ∀ X, φ (objCharacter H Δ X) = objCharacter H Δ (F.obj X) := by
  let ψ (M : CharacterObject H Δ) := objCharacter H Δ (F.obj (ofCharacterObject H Δ M))
  have hi (M N : CharacterObject H Δ) (e : M ≃ₗ[U] N) : ψ M = ψ N :=
    objCharacter_eq_of_iso H Δ (F.mapIso (ObjectProperty.isoMk _ e.toModuleIso))
  have hx (M N P : CharacterObject H Δ) (f : M →ₗ[U] N) (g : N →ₗ[U] P)
      (hf : Function.Injective f) (hg : Function.Surjective g) (he : Function.Exact f g) :
      ψ N = ψ M + ψ P := by
    let i : ofCharacterObject H Δ M ⟶ ofCharacterObject H Δ N :=
      ObjectProperty.homMk (ModuleCat.ofHom f)
    let q : ofCharacterObject H Δ N ⟶ ofCharacterObject H Δ P :=
      ObjectProperty.homMk (ModuleCat.ofHom g)
    let J := categoryOInclusion K L H (nPos H Δ)
    let S := ShortComplex.mk i q (by
      apply ObjectProperty.hom_ext
      apply ModuleCat.hom_ext
      ext x
      exact he.apply_apply_eq_zero x)
    have hS : S.ShortExact := by
      apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful J
      exact ModuleCat.shortComplex_shortExact _ he hf hg
    have hT := (hS.map_of_exact F).map_of_exact J
    apply Subtype.ext
    exact (F.obj S.X₂).property.formalCharacter_add_of_exact H Δ
      (F.map i).hom.hom (F.map q).hom.hom
      ((ModuleCat.mono_iff_injective _).mp hT.mono_f)
      ((ModuleCat.epi_iff_surjective _).mp hT.epi_g)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hT.exact)
  obtain ⟨f, hf⟩ := (GrothendieckGroup.existsUnique_lift H Δ ψ hi hx).exists
  refine ⟨f.comp (GrothendieckGroup.fromCharacter H Δ), ?_⟩
  intro X
  change f (GrothendieckGroup.fromCharacter H Δ (CharacterObject.of X.property).character) = _
  rw [GrothendieckGroup.fromCharacter_character_object, hf] <;> rfl

/-- Source projection acts by an actual isomorphism on each object already in the source block. -/
private def projectPureIso (χ : Subalgebra.center K U →ₐ[K] K) (X : CentralCategory H Δ χ) :
    (projection H Δ χ).obj ((centralCategoryToO H Δ χ).obj X) ≅ X := by
  have ht : Center.centralCharacterSpace (M := X.obj) χ = ⊤ :=
    Submodule.eq_top_iff'.mpr (CentralProjectionHom.mem_component H Δ χ X)
  exact ObjectProperty.isoMk _ (LinearEquiv.ofTop _ ht).toModuleIso

/-- An exact functor between blocks acts on the characters of its source objects. -/
theorem exists_block_characterMap (χ ψ : Subalgebra.center K U →ₐ[K] K)
    (F : CentralCategory H Δ χ ⥤ CentralCategory H Δ ψ)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    ∃ φ : characterLattice H Δ →ₗ[ℤ] characterLattice H Δ,
      ∀ X : CentralCategory H Δ χ,
        φ (objCharacter H Δ ((centralCategoryToO H Δ χ).obj X)) =
          objCharacter H Δ ((centralCategoryToO H Δ ψ).obj (F.obj X)) := by
  let P := projection H Δ χ
  let J := centralCategoryToO H Δ χ
  let I := centralCategoryToO H Δ ψ
  letI : P.IsLeftAdjoint := (CentralProjectionHom.projectionLeft H Δ χ).isLeftAdjoint
  letI : P.IsRightAdjoint := (CentralProjectionHom.projectionRight H Δ χ).isRightAdjoint
  letI : I.IsLeftAdjoint := (CentralProjectionHom.projectionRight H Δ ψ).isLeftAdjoint
  letI : I.IsRightAdjoint := (CentralProjectionHom.projectionLeft H Δ ψ).isRightAdjoint
  obtain ⟨φ,hφ⟩ := exists_characterMap H Δ (P ⋙ F ⋙ I)
  exact ⟨φ, fun X => (hφ (J.obj X)).trans (objCharacter_eq_of_iso H Δ
    (I.mapIso (F.mapIso (projectPureIso H Δ χ X))))⟩

/-- Forgetting the block of a Verma recovers its character lattice basis element. -/
theorem objCharacter_blockVerma (χ : Subalgebra.center K U →ₐ[K] K) (ν : H →ₗ[K] K)
    (hχ : Center.centralCharacter H Δ ν = χ) :
    objCharacter H Δ ((centralCategoryToO H Δ χ).obj (blockVerma H Δ χ ν hχ)) =
      vermaCharacterBasis H Δ ν := by
  change objCharacter H Δ (ofCharacterObject H Δ (CharacterObject.verma ν)) = _
  exact (objCharacter_ofCharacterObject H Δ _).trans (CharacterObject.character_verma ν)

/-- Forgetting the block of an orbit simple recovers its character lattice basis element. -/
theorem objCharacter_orbitSimple (lam : H →ₗ[K] K) (w : W) :
    objCharacter H Δ ((centralCategoryToO H Δ (Center.centralCharacter H Δ lam)).obj
      (orbitSimple H Δ lam w)) = simpleCharacterBasis H Δ (Center.dotAction H Δ w.val lam) := by
  change objCharacter H Δ (ofCharacterObject H Δ (CharacterObject.simple _)) = _
  exact (objCharacter_ofCharacterObject H Δ _).trans (CharacterObject.character_simple _)

/-- Vanishing on the Verma characters of a central fiber implies vanishing on its simple characters. -/
theorem apply_simple_eq_zero_of_verma (ν : H →ₗ[K] K)
    (φ : characterLattice H Δ →ₗ[ℤ] characterLattice H Δ)
    (h : ∀ η, Center.centralCharacter H Δ η = Center.centralCharacter H Δ ν →
      φ (vermaCharacterBasis H Δ η) = 0) : φ (simpleCharacterBasis H Δ ν) = 0 := by
  letI := rootWeightOrder Δ
  let S := {η : H →ₗ[K] K | Center.centralCharacter H Δ η = Center.centralCharacter H Δ ν}
  have hS : S.Finite := Center.centralCharacter_fiber_finite H Δ
    (Center.harishChandraInvariantHom_surjective H Δ) ν
  have hν : ν ∈ S := rfl
  apply hS.isWF.induction hν
  intro η hη ih
  obtain ⟨weights,he,hw⟩ := Verma.exists_lower_simple_character_expansion H Δ η
  have hrel : vermaCharacterBasis H Δ η =
      simpleCharacterBasis H Δ η + (weights.map (simpleCharacterBasis H Δ)).sum := by
    apply Subtype.ext
    change (vermaCharacterBasis H Δ η).val = (simpleCharacterBasis H Δ η).val +
      (characterLattice H Δ).subtype (weights.map (simpleCharacterBasis H Δ)).sum
    rw [map_list_sum, List.map_map]
    simpa only [vermaCharacterBasis_val,simpleCharacterBasis_val,Function.comp_def,
      Submodule.subtype_apply] using he
  have hsum : (weights.map (φ ∘ simpleCharacterBasis H Δ)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨ξ,hξ,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hle,hne,hχ⟩ := hw ξ hξ
    exact ih ξ (hχ.trans hη) (lt_of_le_of_ne hle hne)
  have hz := h η hη
  rw [hrel, map_add, map_list_sum, List.map_map, hsum, add_zero] at hz
  exact hz

/-- Translating a regular integral character substitutes the target Verma character at
each source label. A maximal Bruhat label in its fiber gives the target simple. -/
theorem simple_character_eq_sum (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (x : W) (hmax : ∀ v : W, Weight.WeylBruhatLE H Δ x v →
      Center.dotAction H Δ v.val mu = Center.dotAction H Δ x.val mu → v = x)
    [Fintype W] (a : W → ℤ)
    (h : simpleCharacterBasis H Δ (Center.dotAction H Δ x.val lam) =
      ∑ w, a w • vermaCharacterBasis H Δ (Center.dotAction H Δ w.val lam)) :
    simpleCharacterBasis H Δ (Center.dotAction H Δ x.val mu) =
      ∑ w, a w • vermaCharacterBasis H Δ (Center.dotAction H Δ w.val mu) := by
  let hl := Center.integralWeight_of_dominantIntegral H Δ hd
  let χ := Center.centralCharacter H Δ lam
  let ψ := Center.centralCharacter H Δ mu
  let I := centralCategoryToO H Δ ψ
  let hc := Center.integralWeight_sub H Δ hm hl
  let hr := TranslationAdjunction.reverseCompatible H Δ lam mu hc
  let T := translation H Δ lam mu hc
  letI : T.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ lam mu hc hr).isLeftAdjoint
  letI : T.IsRightAdjoint := (TranslationAdjunction.adjunction H Δ mu lam hr hc).isRightAdjoint
  obtain ⟨φ,hBlock⟩ := exists_block_characterMap H Δ χ ψ T
  have hVerma (w : W) : φ (vermaCharacterBasis H Δ (Center.dotAction H Δ w.val lam)) =
      vermaCharacterBasis H Δ (Center.dotAction H Δ w.val mu) := by
    let V := blockVerma H Δ χ (Center.dotAction H Δ w.val lam)
      (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
    obtain ⟨e⟩ := TranslationIntegralFacet.translated_verma H Δ B lam mu hl hm hf w
    have hv := (hBlock V).trans (objCharacter_eq_of_iso H Δ (I.mapIso e))
    simpa only [V,I,χ,ψ,objCharacter_blockVerma] using hv
  obtain ⟨e⟩ := TranslationWallSurvival.survives_of_bruhat_maximal H Δ B lam mu hd hm hf x hmax
  have hs : φ (simpleCharacterBasis H Δ (Center.dotAction H Δ x.val lam)) =
      simpleCharacterBasis H Δ (Center.dotAction H Δ x.val mu) := by
    have hv := (hBlock (orbitSimple H Δ lam x)).trans (objCharacter_eq_of_iso H Δ (I.mapIso e))
    simpa only [I,χ,ψ,objCharacter_orbitSimple] using hv
  have hsum := congrArg φ h
  rwa [hs, map_sum, Finset.sum_congr rfl (fun w _ => by rw [map_zsmul,hVerma])] at hsum

/-- In the target character the Verma coefficient at a weight is the sum of the
regular coefficients over all labels mapping to that weight. -/
theorem simple_coordinate_eq_fiber_sum (B : (rationalPairing H).Base) (lam mu : H →ₗ[K] K)
    (hd : DominantIntegral H Δ lam) (hm : Center.IntegralWeight H Δ mu)
    (hf : InFaceClosure (rationalPairing H) B
      (TranslationIntegralFacet.shifted H Δ lam (Center.integralWeight_of_dominantIntegral H Δ hd))
      (TranslationIntegralFacet.shifted H Δ mu hm))
    (x : W) (hmax : ∀ v : W, Weight.WeylBruhatLE H Δ x v →
      Center.dotAction H Δ v.val mu = Center.dotAction H Δ x.val mu → v = x)
    [Fintype W] (a : W → ℤ)
    (h : simpleCharacterBasis H Δ (Center.dotAction H Δ x.val lam) =
      ∑ w, a w • vermaCharacterBasis H Δ (Center.dotAction H Δ w.val lam))
    (ν : H →ₗ[K] K) :
    (vermaCharacterBasis H Δ).repr (simpleCharacterBasis H Δ (Center.dotAction H Δ x.val mu)) ν =
      ∑ w ∈ Finset.univ with Center.dotAction H Δ w.val mu = ν, a w := by
  rw [simple_character_eq_sum H Δ B lam mu hd hm hf x hmax a h]
  change (vermaCharacterBasis H Δ).coord ν _ = _
  rw [map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_zsmul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  by_cases he : Center.dotAction H Δ w.val mu = ν
  · simp [he]
  · simp [he]

end BGG.TranslationCharacters
