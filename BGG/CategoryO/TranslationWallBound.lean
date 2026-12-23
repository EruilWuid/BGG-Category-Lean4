import BGG.CategoryO.TranslationRootCosetWallMultiplicity

/-! §7.14 exercise. A bound by the two distinct Verma multiplicities and
then twice the multiplicity in the larger Verma, at every simple label. -/
set_option Elab.async false
noncomputable section
namespace BGG.TranslationExercises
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
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open TranslationRootCosetSingleWall TranslationWallPairedMultiplicity
variable (lam mu : H →ₗ[K] K) (h : Center.IntegralWeight H Δ (mu-lam))
  (C : (system H (lam+Center.rho H Δ)).Base) (hf : InFace H Δ lam mu C) (i : C.support)
  (hi : (mu+Center.rho H Δ) ((rootSystem H).coroot i.val.val) = 0)
  (hu : ∀ j : C.support, (mu+Center.rho H Δ) ((rootSystem H).coroot j.val.val) = 0 → j = i)
  (hr : (lam+Center.rho H Δ) ((rootSystem H).coroot i.val.val) ≠ 0)
  (g : rootCosetStabilizer H (lam+Center.rho H Δ)) (hg : upperWalls H Δ lam mu g)
local notation "R" => translation H Δ mu lam (TranslationAdjunction.reverseCompatible H Δ lam mu h)
local notation "Z" => Functor.obj (R) (orbitSimple H Δ mu (label H Δ lam g))
local notation "η" => dot (Subtype.val g) lam
local notation "ζ" => dot (Subtype.val (g*TranslationRootCosetSingleWall.reflection H Δ lam C i)) lam

include hf hi hu hr hg in
theorem reverse_simple_le_sum (ξ : Wt) :
    characterMultiplicity H Δ (Z).property.1 ξ ≤
      characterMultiplicity H Δ (Verma.isInCategoryO H Δ (ζ)) ξ +
      characterMultiplicity H Δ (Verma.isInCategoryO H Δ (η)) ξ := by
  let w := label H Δ lam g
  let ν := dot g.val mu
  let h' := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let : (R).IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ mu lam h' h).isLeftAdjoint
  let A := blockVerma H Δ (χ mu) ν (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w mu))
  let S := orbitSimple H Δ mu w
  let b : A ⟶ S := ObjectProperty.homMk (ModuleCat.ofHom (Verma.maximalSubmodule H Δ ν).mkQ)
  let : Epi b := (centralCategory_epi_iff_surjective H Δ (χ mu) b).mpr
    (Verma.maximalSubmodule H Δ ν).mkQ_surjective
  have hq := (centralCategory_epi_iff_surjective H Δ (χ lam) ((R).map b)).mp inferInstance
  obtain ⟨a,p,ha,hp,hex,_⟩ := reverse_verma_sequence H Δ lam mu (B₀) h C hf i hi hu hr g hg
  have hN := ((R).obj A).property.1
  have hb := multiplicity_le_of_surjective H Δ hN (Z).property.1 _ hq ξ
  have he := multiplicity_add_of_exact H Δ (Verma.isInCategoryO H Δ (ζ)) hN
    (Verma.isInCategoryO H Δ (η)) a p ha hp hex ξ
  exact hb.trans he.le

include h hf hi hu hr hg in
theorem surviving_embeds_partner : Verma.Embeds H Δ (η) (ζ) := by
  have he := reverse_simple_le_sum H Δ lam mu h C hf i hi hu hr g hg (η)
  have ht := TranslationRootCosetSingleWall.surviving_multiplicity_two H Δ lam mu (B₀)
    h C hf i hi hu hr g hg
  change characterMultiplicity H Δ (Z).property.1 (η) = 2 at ht
  rw [ht,Verma.characterMultiplicity_highest] at he
  apply (Verma.embeds_iff_strongLinkage H Δ _ _).mpr
  exact Verma.strongLinkage_of_characterMultiplicity_pos H Δ _ _ (by omega)

include hf hi hu hr hg in
theorem reverse_simple_le_twice (ξ : Wt) :
    characterMultiplicity H Δ (Z).property.1 ξ ≤
      2 * characterMultiplicity H Δ (Verma.isInCategoryO H Δ (ζ)) ξ := by
  obtain ⟨f,hf'⟩ := surviving_embeds_partner H Δ lam mu h C hf i hi hu hr g hg
  have he := characterMultiplicity_le_of_injective H Δ (Verma.isInCategoryO H Δ (η))
    (Verma.isInCategoryO H Δ (ζ)) f hf' ξ
  have hb := reverse_simple_le_sum H Δ lam mu h C hf i hi hu hr g hg ξ
  omega

end BGG.TranslationExercises
