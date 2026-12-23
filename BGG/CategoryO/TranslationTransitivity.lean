import BGG.CategoryO.TranslationNestedFaces
import BGG.CategoryO.TranslationCharacterTest

/-! Exercise §7.8, with actual functors on generalized central blocks.
The proof uses transitivity of facet specialization and equality on a Verma basis. -/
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
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local notation "X" => characterLattice H Δ
local notation "J" => centralCategoryToO H Δ
local notation "ch" => objCharacter H Δ

variable (lam mu nu : H →ₗ[K] K)
  (h : Center.IntegralWeight H Δ (mu-lam)) (k : Center.IntegralWeight H Δ (nu-mu))
local notation "T₁" => translation H Δ lam mu h
local notation "T₂" => translation H Δ mu nu k
local notation "T₃" => translation H Δ lam nu (compatible_trans H Δ lam mu nu h k)

theorem two_step_character (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (D : (system H (mu+ρ)).Base) (hg : InFace H Δ mu nu D)
    (M : CentralCategory H Δ (χ lam)) :
    ch ((J (χ nu)).obj ((T₂).obj ((T₁).obj M))) = ch ((J (χ nu)).obj ((T₃).obj M)) := by
  obtain ⟨F,hF,hw⟩ := translation_character_map H Δ lam mu h C hf
  obtain ⟨G,hG,hu⟩ := translation_character_map H Δ mu nu k D hg
  obtain ⟨L',hL,hv⟩ := translation_character_map H Δ lam nu (compatible_trans H Δ lam mu nu h k)
    C (inFace_trans H Δ lam mu nu k C hf D hg)
  have he : ∀ w : W, (G.comp F - L') (vermaCharacterBasis H Δ (dot w.val lam)) = 0 := by
    intro w
    rw [LinearMap.sub_apply,LinearMap.comp_apply,hw,hu,hv,sub_self]
  have hz := central_character_test H Δ lam (G.comp F - L') he M
  rw [LinearMap.sub_apply,LinearMap.comp_apply,hF,hG,hL,sub_eq_zero] at hz
  exact hz

theorem two_step_multiplicity (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C)
    (D : (system H (mu+ρ)).Base) (hg : InFace H Δ mu nu D)
    (M : CentralCategory H Δ (χ lam)) :
    characterMultiplicity H Δ ((T₂).obj ((T₁).obj M)).property.1 =
      characterMultiplicity H Δ ((T₃).obj M).property.1 :=
  congrArg (simpleCharacterBasis H Δ).repr (two_step_character H Δ lam mu nu h k C hf D hg M)

end BGG.TranslationExercises
