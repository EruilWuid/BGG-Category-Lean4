import BGG.CategoryO.TranslationRootCosetCharacters
import BGG.CategoryO.TranslationRootCosetProjective
import BGG.CategoryO.TranslationWallRoundTrip
import BGG.CategoryO.RegularBlockDimension

/-! Exact functors on a generalized central block agree on characters as
soon as their induced maps agree on the actual Verma modules of that block. -/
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


theorem central_character_test (lam : Wt) (F : (X) →ₗ[ℤ] (X))
    (hF : ∀ w : W, F (vermaCharacterBasis H Δ (dot w.val lam)) = 0)
    (M : CentralCategory H Δ (χ lam)) : F (ch ((J (χ lam)).obj M)) = 0 := by
  let c := ch ((J (χ lam)).obj M)
  let b := simpleCharacterBasis H Δ
  have he : c = ∑ ν ∈ (b.repr c).support, b.repr c ν • b ν := by
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum] using (b.linearCombination_repr c).symm
  change F c = 0
  conv_lhs => rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro ν hν
  have hne : characterMultiplicity H Δ M.property.1 ν ≠ 0 := Finsupp.mem_support_iff.mp hν
  have hpos := lt_of_le_of_ne (characterMultiplicity_nonneg H Δ M.property.1 ν) hne.symm
  have hχ : χ ν = χ lam :=
    RegularBlockDimension.centralCharacter_of_positive_multiplicity H Δ M.property.1 _ M.property.2 ν hpos
  have hs : F (b ν) = 0 := by
    apply apply_simple_eq_zero_of_verma H Δ ν F
    intro η hη
    obtain ⟨w,rfl⟩ := (Center.centralCharacter_eq_iff_weylDotOrbit H Δ η lam).mp (hη.trans hχ)
    exact hF w
  rw [map_zsmul,hs,smul_zero]

theorem translation_character_map (lam mu : Wt) (h : Center.IntegralWeight H Δ (mu-lam))
    (C : (system H (lam+ρ)).Base) (hf : InFace H Δ lam mu C) :
    ∃ F : (X) →ₗ[ℤ] (X),
      (∀ M : CentralCategory H Δ (χ lam),
        F (ch ((J (χ lam)).obj M)) =
          ch ((J (χ mu)).obj ((translation H Δ lam mu h).obj M))) ∧
      ∀ w : W, F (vermaCharacterBasis H Δ (dot w.val lam)) =
        vermaCharacterBasis H Δ (dot w.val mu) := by
  let T := translation H Δ lam mu h
  let hr := TranslationAdjunction.reverseCompatible H Δ lam mu h
  let : T.IsLeftAdjoint := (TranslationAdjunction.adjunction H Δ lam mu h hr).isLeftAdjoint
  let : T.IsRightAdjoint := (TranslationAdjunction.adjunction H Δ mu lam hr h).isRightAdjoint
  obtain ⟨F,hF⟩ := exists_block_characterMap H Δ (χ lam) (χ mu) T
  refine ⟨F,hF,?_⟩
  intro w
  let V := blockVerma H Δ (χ lam) (dot w.val lam)
    (AlgHom.ext (Center.centralCharacter_weyl_dotAction H Δ w lam))
  obtain ⟨e⟩ := TranslationRootCosetVerma.translated_verma H Δ (B₀) lam mu h C hf w
  have he := (hF V).trans (objCharacter_eq_of_iso H Δ ((J (χ mu)).mapIso e))
  simpa only [V,objCharacter_blockVerma] using he

end BGG.TranslationExercises
